import math
import os
import random
import subprocess
import sys

SCRATCH = r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch'
SOLVER = os.path.join(SCRATCH, 'solver.exe')

def make_instance(seed, n, m_edges, tight_intervals=True, high_risk=True, sci_notation=True, tight_factor=1.12):
    rng = random.Random(seed)
    base_perm = list(range(1, n + 1))
    rng.shuffle(base_perm)
    pos_of = [0] * (n + 1)
    for k, a in enumerate(base_perm, 1):
        pos_of[a] = k

    initial = rng.randint(50, 300)
    q = [round(rng.uniform(0.5, 40.0), 4) for _ in range(n + 1)]
    length = [rng.randint(10, 120) for _ in range(n + 1)]
    pin = [rng.randint(1, 25) for _ in range(n + 1)]
    pout = [rng.randint(1, 25) for _ in range(n + 1)]

    gain = [[0.0] * (n + 1) for _ in range(n + 1)]
    risk = [[0.0] * (n + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i == j:
                continue
            gain[i][j] = round(rng.uniform(1.0, 99.5), 4)
            risk[i][j] = round(rng.uniform(0.0, 65.0 if high_risk else 15.0), 4)

    edges = set()
    attempts = 0
    while len(edges) < m_edges and attempts < m_edges * 20:
        attempts += 1
        k1 = rng.randint(1, n - 1)
        k2 = rng.randint(k1 + 1, min(n, k1 + max(2, n // 3)))
        edges.add((base_perm[k1 - 1], base_perm[k2 - 1]))
    edges = sorted(edges)

    left = [1] * (n + 1)
    right = [n] * (n + 1)
    if tight_intervals and n >= 4:
        for a in range(1, n + 1):
            p = pos_of[a]
            slack_l = rng.randint(2, max(2, n // 2))
            slack_r = rng.randint(2, max(2, n // 2))
            left[a] = max(1, p - slack_l)
            right[a] = min(n, p + slack_r)

    # Compute base_perm cost to set a guaranteed-feasible budget
    ctx = initial
    base_cost = 0
    for k in range(1, n + 1):
        a = base_perm[k - 1]
        base_cost += pin[a] * ctx + pout[a] * length[a]
        ctx += length[a]
    budget = max(base_cost, int(base_cost * tight_factor))

    lines = [f'{n} {initial} {budget}']
    for i in range(1, n + 1):
        q_str = f'{q[i]:.4e}' if (sci_notation and i % 3 == 0) else f'{q[i]:.4f}'
        lines.append(f'{q_str} {length[i]} {pin[i]} {pout[i]}')
    for i in range(1, n + 1):
        row = []
        for j in range(1, n + 1):
            if sci_notation and (i + j) % 11 == 0 and gain[i][j] > 0:
                row.append(f'{gain[i][j]:.4e}')
            else:
                row.append(f'{gain[i][j]:.4f}')
        lines.append(' '.join(row))
    for i in range(1, n + 1):
        row = []
        for j in range(1, n + 1):
            if sci_notation and (i * 3 + j) % 13 == 0 and risk[i][j] > 0:
                row.append(f'{risk[i][j]:.4e}')
            else:
                row.append(f'{risk[i][j]:.4f}')
        lines.append(' '.join(row))
    lines.append(str(len(edges)))
    for a, b in edges:
        lines.append(f'{a} {b}')
    for i in range(1, n + 1):
        lines.append(f'{left[i]} {right[i]}')

    inst = {
        'n': n, 'initial': initial, 'budget': budget, 'q': q,
        'length': length, 'pin': pin, 'pout': pout, 'gain': gain, 'risk': risk,
        'edges': edges, 'left': left, 'right': right, 'base_cost': base_cost
    }
    return '\n'.join(lines) + '\n', inst

def score_output(inst, out_text):
    tokens = out_text.strip().split()
    n = inst['n']
    assert len(tokens) == n, f'expected {n} tokens, got {len(tokens)}: {tokens[:10]}'
    order = [0] * (n + 1)
    pos = [0] * (n + 1)
    for k, tok in enumerate(tokens, 1):
        assert tok.isdigit(), f'non-digit token: {tok}'
        a = int(tok)
        assert 1 <= a <= n, f'out of range: {a}'
        assert pos[a] == 0, f'duplicate agent: {a}'
        assert inst['left'][a] <= k <= inst['right'][a], f'interval violated for {a} at {k}: [{inst["left"][a]}, {inst["right"][a]}]'
        order[k] = a
        pos[a] = k
    for a, b in inst['edges']:
        assert pos[a] < pos[b], f'precedence violated: {a}@{pos[a]} >= {b}@{pos[b]}'
    ctx = inst['initial']
    cost = 0
    total_gain = 0.0
    total_risk = 0.0
    qsum = sum(inst['q'][1:])
    for k in range(1, n + 1):
        a = order[k]
        cost += inst['pin'][a] * ctx + inst['pout'][a] * inst['length'][a]
        ctx += inst['length'][a]
        if k < n:
            b = order[k + 1]
            total_gain += inst['gain'][a][b]
            total_risk += inst['risk'][a][b]
    assert cost <= inst['budget'], f'cost {cost} > budget {inst["budget"]}'
    upper = qsum + 100.0 * (n - 1)
    quality = 1.0 if upper == 0 else (qsum + total_gain) / upper
    points = 100.0 * quality * math.exp(-cost / inst['budget']) * math.exp(-0.002 * total_risk)
    return cost, total_gain, total_risk, points

cases = [
    ('case_n1', 1, 1, 0, False, False, False, 1.0),
    ('case_n10_smalldp', 42, 10, 6, True, True, True, 1.08),
    ('case_n40_full', 1337, 40, 22, True, True, True, 1.10),
]

for name, seed, n, m_e, ti, hr, sc, tf in cases:
    text, inst = make_instance(seed, n, m_e, ti, hr, sc, tf)
    proc = subprocess.run([SOLVER], input=text, text=True, capture_output=True, timeout=25)
    assert proc.returncode == 0, f'{name} failed rc={proc.returncode} stderr={proc.stderr}'
    cost, gain, risk, pts = score_output(inst, proc.stdout)
    assert pts > 0.0, f'{name} non-positive score {pts}'
    print(f'{name:18s}: valid=yes cost={cost}/{inst["budget"]} gain={gain:.3f} risk={risk:.3f} points={pts:.6f}')
print('ALL SMOKE TESTS PASSED!')
