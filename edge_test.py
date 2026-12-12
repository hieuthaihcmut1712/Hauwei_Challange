import math
import os
import random
import re
import subprocess
import sys
import time

SCRATCH = r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch'
SOLVER = os.path.join(SCRATCH, 'solver.exe')
SCORER = os.path.join(SCRATCH, 'official_scorer.exe')
TMP_DIR = os.path.join(SCRATCH, 'tmp_eval')


def format_inst(n, initial, budget, q, length, pin, pout, gain, risk, edges, left, right, sci=False):
    lines = [f'{n} {initial} {budget}']
    for i in range(1, n + 1):
        qs = f'{q[i]:.6e}' if (sci and q[i] > 0 and i % 2 == 0) else (f'{q[i]:.1e}' if sci and q[i] == 0 else f'{q[i]:.6f}')
        lines.append(f'{qs} {length[i]} {pin[i]} {pout[i]}')
    for i in range(1, n + 1):
        row = []
        for j in range(1, n + 1):
            if sci and ((i + j) % 5 == 0):
                row.append(f'{gain[i][j]:.4e}')
            else:
                row.append(f'{gain[i][j]:.6f}')
        lines.append(' '.join(row))
    for i in range(1, n + 1):
        row = []
        for j in range(1, n + 1):
            if sci and ((i * 3 + j) % 7 == 0):
                row.append(f'{risk[i][j]:.4e}')
            else:
                row.append(f'{risk[i][j]:.6f}')
        lines.append(' '.join(row))
    lines.append(str(len(edges)))
    for a, b in edges:
        lines.append(f'{a} {b}')
    for i in range(1, n + 1):
        lines.append(f'{left[i]} {right[i]}')
    return '\n'.join(lines) + '\n'


def compute_cost(perm, initial, length, pin, pout):
    ctx = initial
    cost = 0
    for a in perm:
        cost += pin[a] * ctx + pout[a] * length[a]
        ctx += length[a]
    return cost


def make_smith_order(n, length, pin):
    order = list(range(1, n + 1))
    order.sort(key=lambda a: (length[a] / pin[a] if pin[a] > 0 else float('inf'), a))
    return order


def make_edge_cases():
    cases = []

    # 1. N=1, M=0, budget == exact_cost
    cases.append(('edge_n1', format_inst(
        1, 100, 15 * 100 + 7 * 20,
        [0.0, 12.5], [0, 20], [0, 15], [0, 7],
        [[0.0, 0.0], [0.0, 0.0]], [[0.0, 0.0], [0.0, 0.0]],
        [], [0, 1], [0, 1]
    )))

    # 2. N=2, M=0
    cases.append(('edge_n2_free', format_inst(
        2, 50, 100000,
        [0.0, 10.0, 20.0], [0, 30, 10], [0, 5, 20], [0, 3, 4],
        [[0.0, 0.0, 0.0], [0.0, 0.0, 80.0], [0.0, 10.0, 0.0]],
        [[0.0, 0.0, 0.0], [0.0, 0.0, 2.0], [0.0, 15.0, 0.0]],
        [], [0, 1, 1], [0, 2, 2]
    )))

    # 3. N=2, M=1 (2 -> 1)
    cases.append(('edge_n2_dag', format_inst(
        2, 50, 100000,
        [0.0, 10.0, 20.0], [0, 30, 10], [0, 5, 20], [0, 3, 4],
        [[0.0, 0.0, 0.0], [0.0, 0.0, 99.0], [0.0, 10.0, 0.0]],
        [[0.0, 0.0, 0.0], [0.0, 0.0, 1.0], [0.0, 5.0, 0.0]],
        [(2, 1)], [0, 1, 1], [0, 2, 2]
    )))

    # 4. N=16, all q[i] = 0, S > 0
    rng = random.Random(4004)
    n = 16
    q = [0.0] * (n + 1)
    L = [0] + [rng.randint(10, 80) for _ in range(n)]
    P = [0] + [rng.randint(1, 20) for _ in range(n)]
    Po = [0] + [rng.randint(1, 15) for _ in range(n)]
    S = [[0.0 if i == j else round(rng.uniform(5.0, 95.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    R = [[0.0 if i == j else round(rng.uniform(0.0, 10.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    sm = make_smith_order(n, L, P)
    c_sm = compute_cost(sm, 100, L, P, Po)
    cases.append(('edge_n16_zero_q', format_inst(n, 100, int(c_sm * 1.15), q, L, P, Po, S, R, [], [1]*(n+1), [n]*(n+1))))

    # 5. N=20, all q[i] = 0 and S = 0 -> upper == 0
    n = 20
    q = [0.0] * (n + 1)
    L = [0] + [rng.randint(10, 80) for _ in range(n)]
    P = [0] + [rng.randint(1, 20) for _ in range(n)]
    Po = [0] + [rng.randint(1, 15) for _ in range(n)]
    S0 = [[0.0] * (n + 1) for _ in range(n + 1)]
    R = [[0.0 if i == j else round(rng.uniform(0.0, 15.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    c_sm = compute_cost(make_smith_order(n, L, P), 100, L, P, Po)
    cases.append(('edge_n20_zero_qs', format_inst(n, 100, int(c_sm * 1.2), q, L, P, Po, S0, R, [], [1]*(n+1), [n]*(n+1))))

    # 6. N=50, all S = 0, Q > 0, R > 0
    n = 50
    q = [0.0] + [round(rng.uniform(5.0, 30.0), 3) for _ in range(n)]
    L = [0] + [rng.randint(10, 80) for _ in range(n)]
    P = [0] + [rng.randint(1, 20) for _ in range(n)]
    Po = [0] + [rng.randint(1, 15) for _ in range(n)]
    S0 = [[0.0] * (n + 1) for _ in range(n + 1)]
    R = [[0.0 if i == j else round(rng.uniform(0.0, 20.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    c_sm = compute_cost(make_smith_order(n, L, P), 100, L, P, Po)
    cases.append(('edge_n50_zero_s', format_inst(n, 100, int(c_sm * 1.2), q, L, P, Po, S0, R, [], [1]*(n+1), [n]*(n+1))))

    # 7. N=50, all R = 0
    S = [[0.0 if i == j else round(rng.uniform(0.0, 100.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    R0 = [[0.0] * (n + 1) for _ in range(n + 1)]
    cases.append(('edge_n50_zero_r', format_inst(n, 100, int(c_sm * 1.2), q, L, P, Po, S, R0, [], [1]*(n+1), [n]*(n+1))))

    # 8. N=50, all length[i] = 0, initial = 200
    L0_arr = [0] * (n + 1)
    c_z = compute_cost(list(range(1, n + 1)), 200, L0_arr, P, Po)
    cases.append(('edge_n50_zero_o', format_inst(n, 200, c_z, q, L0_arr, P, Po, S, R, [], [1]*(n+1), [n]*(n+1))))

    # 9. N=50, all pin[i] = 0, pout > 0
    P0_arr = [0] * (n + 1)
    c_p0 = compute_cost(list(range(1, n + 1)), 200, L, P0_arr, Po)
    cases.append(('edge_n50_zero_pin', format_inst(n, 200, c_p0, q, L, P0_arr, Po, S, R, [], [1]*(n+1), [n]*(n+1))))

    # 10. N=500, M=499 full chain DAG, budget == exact_cost
    n = 500
    perm = list(range(1, n + 1))
    rng.shuffle(perm)
    q = [0.0] + [round(rng.uniform(1.0, 40.0), 3) for _ in range(n)]
    L = [0] + [rng.randint(10, 100) for _ in range(n)]
    P = [0] + [rng.randint(1, 25) for _ in range(n)]
    Po = [0] + [rng.randint(1, 20) for _ in range(n)]
    S = [[0.0 if i == j else round(rng.uniform(0.0, 100.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    R = [[0.0 if i == j else round(rng.uniform(0.0, 10.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    edges = [(perm[k], perm[k + 1]) for k in range(n - 1)]
    c_ch = compute_cost(perm, 150, L, P, Po)
    cases.append(('edge_n500_chain', format_inst(n, 150, c_ch, q, L, P, Po, S, R, edges, [1]*(n+1), [n]*(n+1))))

    # 11. N=200, M=0, every left[i]==right[i]==pos[i], budget == exact_cost
    n = 200
    perm = list(range(1, n + 1))
    rng.shuffle(perm)
    left = [1] * (n + 1)
    right = [n] * (n + 1)
    for pos, a in enumerate(perm, 1):
        left[a] = right[a] = pos
    c_ex = compute_cost(perm, 120, L, P, Po)
    cases.append(('edge_n200_exact_int', format_inst(
        n, 120, c_ex, q[:n+1], L[:n+1], P[:n+1], Po[:n+1],
        [row[:n+1] for row in S[:n+1]], [row[:n+1] for row in R[:n+1]],
        [], left, right
    )))

    # 12. N=100, M=0, distinct length/pin ratios, budget == exact Smith_min_cost
    n = 100
    ratios = list(range(1, n + 1))
    rng.shuffle(ratios)
    P12 = [0] + [10] * n
    L12 = [0] + [r * 3 for r in ratios]
    sm12 = make_smith_order(n, L12, P12)
    c_sm12 = compute_cost(sm12, 100, L12, P12, Po[:n+1])
    cases.append(('edge_n100_exact_smith', format_inst(
        n, 100, c_sm12, q[:n+1], L12, P12, Po[:n+1],
        [row[:n+1] for row in S[:n+1]], [row[:n+1] for row in R[:n+1]],
        [], [1]*(n+1), [n]*(n+1)
    )))

    # 13. N=200, M=300, budget == cost(base_perm) (near-Smith)
    n = 200
    sm13 = make_smith_order(n, L[:n+1], P[:n+1])
    for _ in range(25):
        idx = rng.randint(0, n - 2)
        sm13[idx], sm13[idx + 1] = sm13[idx + 1], sm13[idx]
    edges13 = set()
    while len(edges13) < 300:
        a = rng.randint(0, n - 2)
        b = rng.randint(a + 1, n - 1)
        edges13.add((sm13[a], sm13[b]))
    c_13 = compute_cost(sm13, 150, L, P, Po)
    cases.append(('edge_n200_dag_exact_b', format_inst(
        n, 150, c_13, q[:n+1], L[:n+1], P[:n+1], Po[:n+1],
        [row[:n+1] for row in S[:n+1]], [row[:n+1] for row in R[:n+1]],
        sorted(edges13), [1]*(n+1), [n]*(n+1)
    )))

    # 14. N=16, M=0, no intervals, budget = int(1.002 * C_smith)
    n = 16
    L14 = [0] + [rng.randint(20, 100) for _ in range(n)]
    P14 = [0] + [rng.randint(1, 30) for _ in range(n)]
    Po14 = [0] + [rng.randint(1, 15) for _ in range(n)]
    S14 = [[0.0 if i == j else round(rng.uniform(0.0, 100.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    R14 = [[0.0 if i == j else round(rng.uniform(0.0, 10.0), 3) for j in range(n + 1)] for i in range(n + 1)]
    c_sm14 = compute_cost(make_smith_order(n, L14, P14), 100, L14, P14, Po14)
    cases.append(('edge_n16_m0_ultratight', format_inst(
        n, 100, int(c_sm14 * 1.002), q[:n+1], L14, P14, Po14, S14, R14, [], [1]*(n+1), [n]*(n+1)
    )))

    # 15. N=50, heavy scientific notation
    n = 50
    sm15 = make_smith_order(n, L[:n+1], P[:n+1])
    c_sm15 = compute_cost(sm15, 100, L, P, Po)
    cases.append(('edge_n50_sci', format_inst(
        n, 100, int(c_sm15 * 1.1), q[:n+1], L[:n+1], P[:n+1], Po[:n+1],
        [row[:n+1] for row in S[:n+1]], [row[:n+1] for row in R[:n+1]],
        [], [1]*(n+1), [n]*(n+1), sci=True
    )))

    return cases


def main():
    os.makedirs(TMP_DIR, exist_ok=True)
    cases = make_edge_cases()
    max_dt = 0.0
    for name, txt in cases:
        in_p = os.path.join(TMP_DIR, f'{name}.in')
        out_p = os.path.join(TMP_DIR, f'{name}.out')
        with open(in_p, 'w') as f:
            f.write(txt)
        t0 = time.perf_counter()
        pr = subprocess.run([SOLVER], input=txt, text=True, capture_output=True, timeout=15)
        dt = time.perf_counter() - t0
        max_dt = max(max_dt, dt)
        assert pr.returncode == 0, f'{name} solver rc={pr.returncode} err={pr.stderr}'
        assert dt < 4.95, f'{name} exceeded time limit: dt={dt:.3f}s'
        with open(out_p, 'w') as f:
            f.write(pr.stdout)
        sc = subprocess.run([SCORER, in_p, out_p], text=True, capture_output=True, timeout=10)
        assert sc.returncode == 0, f'{name} INVALID by official_scorer:\n{sc.stdout}\n{sc.stderr}'
        m_pts = re.search(r'points:\s*([0-9.]+)', sc.stdout)
        m_cost = re.search(r'cost:\s*(\d+\s*/\s*\d+)', sc.stdout)
        pts = float(m_pts.group(1))
        print(f'{name:25s}: dt={dt:5.3f}s valid=yes cost={m_cost.group(1):18s} pts={pts:10.6f}')
    print(f'ALL {len(cases)}/{len(cases)} EDGE CASES PASSED! max_dt={max_dt:.3f}s')


if __name__ == '__main__':
    main()
