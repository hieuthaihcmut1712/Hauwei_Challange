import os
import random
import subprocess
import sys
import time

SCRATCH = r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch'
sys.path.insert(0, SCRATCH)
import smoke_test as st

def make_smith_tight(seed, n, m_e, has_int, sym, bud_mult, max_risk=8.0):
    rng = random.Random(seed)
    base_perm = list(range(1, n + 1))
    rng.shuffle(base_perm)
    initial = rng.randint(100, 500)
    q = [0.0] + [round(rng.uniform(5.0, 50.0), 3) for _ in range(n)]
    length = [0] + [rng.randint(10, 100) for _ in range(n)]
    pin = [0] + [rng.randint(1, 30) for _ in range(n)]
    pout = [0] + [rng.randint(1, 20) for _ in range(n)]
    gain = [[0.0] * (n + 1) for _ in range(n + 1)]
    risk = [[0.0] * (n + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i == j:
                continue
            if sym and j < i:
                gain[i][j] = round(max(0.0, min(100.0, gain[j][i] + rng.uniform(-3, 3))), 3)
                risk[i][j] = round(max(0.0, risk[j][i] + rng.uniform(-0.5, 0.5)), 3)
            else:
                gain[i][j] = round(rng.uniform(0.0, 100.0), 3)
                risk[i][j] = round(rng.uniform(0.0, max_risk), 3)
    if m_e == 0 and not has_int:
        base_perm.sort(key=lambda a: length[a] / pin[a])
    edges = set()
    att = 0
    while len(edges) < m_e and att < m_e * 20:
        att += 1
        k1 = rng.randint(1, n - 1)
        k2 = rng.randint(k1 + 1, min(n, k1 + max(3, n // 4)))
        edges.add((base_perm[k1 - 1], base_perm[k2 - 1]))
    edges = sorted(edges)
    left = [1] * (n + 1)
    right = [n] * (n + 1)
    if has_int:
        for k, a in enumerate(base_perm, 1):
            left[a] = max(1, k - rng.randint(5, max(5, n // 6)))
            right[a] = min(n, k + rng.randint(5, max(5, n // 6)))
    ctx = initial
    bc = 0
    for a in base_perm:
        bc += pin[a] * ctx + pout[a] * length[a]
        ctx += length[a]
    budget = int(bc * bud_mult)
    lines = [f'{n} {initial} {budget}']
    for i in range(1, n + 1):
        lines.append(f'{q[i]:.3f} {length[i]} {pin[i]} {pout[i]}')
    for i in range(1, n + 1):
        lines.append(' '.join(f'{gain[i][j]:.3f}' for j in range(1, n + 1)))
    for i in range(1, n + 1):
        lines.append(' '.join(f'{risk[i][j]:.3f}' for j in range(1, n + 1)))
    lines.append(str(len(edges)))
    for a, b in edges:
        lines.append(f'{a} {b}')
    for i in range(1, n + 1):
        lines.append(f'{left[i]} {right[i]}')
    inst = dict(n=n, initial=initial, budget=budget, q=q, length=length, pin=pin, pout=pout, gain=gain, risk=risk, edges=edges, left=left, right=right)
    return '\n'.join(lines) + '\n', inst

SUITE = [
    ('n16_tight',     101,  16,   6, False, False, 1.05,  8.0),
    ('n200_loose',    102, 200,   0, False, False, 2.50,  8.0),
    ('n200_tight',    103, 200,   0, False, False, 1.03,  8.0),
    ('n200_sym',      104, 200,   0, False, True,  1.15,  8.0),
    ('n500_uncon',    105, 500,   0, False, False, 1.15,  8.0),
    ('n500_tight',    106, 500,   0, False, False, 1.02,  8.0),
    ('n500_dag',      107, 500, 400, False, False, 1.04,  8.0),
    ('n500_dag_int',  108, 500, 200, True,  False, 1.04,  8.0),
    ('n500_sym_tight',109, 500,   0, False, True,  1.03,  8.0),
    ('n100_high_risk',110, 100,  80, True,  False, 1.05, 45.0),
]

if __name__ == '__main__':
    tot8 = 0.0
    tot10 = 0.0
    for idx, (name, sd, n, m, hi, sy, bm, mr) in enumerate(SUITE):
        txt, inst = make_smith_tight(sd, n, m, hi, sy, bm, mr)
        t0 = time.perf_counter()
        p = subprocess.run([st.SOLVER], input=txt, text=True, capture_output=True, timeout=15)
        dt = time.perf_counter() - t0
        assert p.returncode == 0, f'{name} rc={p.returncode}'
        c, g, r, pts = st.score_output(inst, p.stdout)
        if idx < 8:
            tot8 += pts
        tot10 += pts
        avg_g = g / max(1, n - 1)
        avg_r = r / max(1, n - 1)
        cr = c / inst['budget']
        print(f'{name:15s}: dt={dt:4.2f}s valid=yes cost={cr:6.4f} avgG={avg_g:6.2f} avgR={avg_r:5.2f} pts={pts:8.4f}')
    print(f'8-case TOTAL ={tot8:9.4f}')
    print(f'10-case TOTAL={tot10:9.4f}')
