import argparse
import concurrent.futures
import json
import math
import os
import random
import re
import subprocess
import sys
import time
import numpy as np

SCRATCH = r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch'
DEFAULT_SOLVER = os.path.join(SCRATCH, 'solver.exe')
SCORER = os.path.join(SCRATCH, 'official_scorer.exe')
UPPER_BIN = os.path.join(SCRATCH, 'upper_bound.exe')
BENCH_DIR = os.path.join(SCRATCH, 'bench100')
TMP_DIR = os.path.join(SCRATCH, 'tmp_eval')
META_PATH = os.path.join(BENCH_DIR, 'meta.json')

FAMILIES = [
    'F01_small16',
    'F02_uncon_loose',
    'F03_uncon_tight',
    'F04_clustered_sym',
    'F05_dag_sparse',
    'F06_dag_dense',
    'F07_int_tight',
    'F08_dag_int',
    'F09_high_risk',
    'F10_heavy_cost',
]


def smith_order(n, length, pin):
    ord_list = list(range(1, n + 1))
    ord_list.sort(key=lambda a: (length[a] / pin[a] if pin[a] > 0 else float('inf'), a))
    return ord_list


def compute_cost(perm, initial, length, pin, pout):
    ctx = initial
    cost = 0
    for a in perm:
        cost += pin[a] * ctx + pout[a] * length[a]
        ctx += length[a]
    return cost


def format_instance(n, initial, budget, q, length, pin, pout, gain, risk, edges, left, right):
    lines = [f'{n} {initial} {budget}']
    for i in range(1, n + 1):
        lines.append(f'{q[i]:.3f} {length[i]} {pin[i]} {pout[i]}')
    for i in range(1, n + 1):
        lines.append(' '.join(f'{gain[i, j]:.3f}' for j in range(1, n + 1)))
    for i in range(1, n + 1):
        lines.append(' '.join(f'{risk[i, j]:.3f}' for j in range(1, n + 1)))
    lines.append(str(len(edges)))
    for a, b in edges:
        lines.append(f'{a} {b}')
    for i in range(1, n + 1):
        lines.append(f'{left[i]} {right[i]}')
    return '\n'.join(lines) + '\n'


def gen_one(case_id):
    fam_idx = case_id // 10
    sub_idx = case_id % 10
    fam = FAMILIES[fam_idx]
    seed = 1000 + case_id
    rng = random.Random(seed)
    npr = np.random.default_rng(seed)

    # Choose N
    if fam == 'F01_small16':
        n = [12, 13, 14, 15, 16, 16, 14, 15, 16, 16][sub_idx]
    elif fam == 'F05_dag_sparse':
        n = [300, 400, 500, 350, 450, 500, 320, 420, 480, 500][sub_idx]
    elif fam == 'F09_high_risk':
        n = [150, 300, 500, 200, 350, 500, 180, 320, 450, 500][sub_idx]
    else:
        n = [250, 350, 500, 280, 380, 500, 300, 420, 480, 500][sub_idx]

    initial = rng.randint(80, 450)
    q = [0.0] + [round(rng.uniform(5.0, 45.0), 3) for _ in range(n)]

    if fam == 'F10_heavy_cost':
        length = [0]
        pin = [0]
        pout = [0]
        for _ in range(n):
            if rng.random() < 0.25:
                length.append(rng.randint(180, 400))
                pin.append(rng.randint(40, 120))
            else:
                length.append(rng.randint(5, 45))
                pin.append(rng.randint(1, 15))
            pout.append(rng.randint(1, 35))
    else:
        length = [0] + [rng.randint(10, 100) for _ in range(n)]
        pin = [0] + [rng.randint(1, 30) for _ in range(n)]
        pout = [0] + [rng.randint(1, 20) for _ in range(n)]

    # Matrices (1-indexed rows/cols 1..n in (n+1, n+1))
    gain = np.zeros((n + 1, n + 1), dtype=np.float64)
    risk = np.zeros((n + 1, n + 1), dtype=np.float64)

    if fam == 'F04_clustered_sym':
        dims = 2 if sub_idx % 2 == 0 else 4
        n_cl = rng.randint(4, 8)
        centers = npr.uniform(-1.0, 1.0, size=(n_cl, dims))
        pts = np.zeros((n + 1, dims))
        for i in range(1, n + 1):
            c = centers[rng.randrange(n_cl)]
            pts[i] = c + npr.normal(0.0, 0.28, size=dims)
        diff = pts[1:n+1, None, :] - pts[None, 1:n+1, :]
        dist = np.sqrt(np.sum(diff * diff, axis=2))
        mx_d = max(1e-6, float(np.max(dist)))
        base_g = np.clip(98.0 * (1.0 - dist / mx_d), 0.0, 100.0)
        near_s = (sub_idx < 6)
        if near_s:
            asym = npr.normal(0.0, 2.0, size=(n, n))
            gain[1:, 1:] = np.clip(base_g + 0.5 * (asym + asym.T) + npr.normal(0.0, 1.2, size=(n, n)), 0.0, 100.0)
            base_r = np.clip(10.0 * (dist / mx_d) + npr.uniform(0.0, 2.5, size=(n, n)), 0.0, 25.0)
            risk[1:, 1:] = 0.5 * (base_r + base_r.T) + npr.uniform(-0.3, 0.3, size=(n, n))
            risk[1:, 1:] = np.clip(risk[1:, 1:], 0.0, 30.0)
        else:
            bias = npr.uniform(-18.0, 18.0, size=(n, n))
            gain[1:, 1:] = np.clip(base_g + bias, 0.0, 100.0)
            risk[1:, 1:] = np.clip(14.0 * (dist / mx_d) + npr.uniform(0.0, 5.0, size=(n, n)), 0.0, 30.0)
    elif fam == 'F09_high_risk':
        gain[1:, 1:] = np.round(npr.uniform(0.0, 100.0, size=(n, n)), 3)
        high_r = npr.uniform(12.0, 60.0, size=(n, n))
        low_r = npr.uniform(0.0, 3.0, size=(n, n))
        mask = npr.random(size=(n, n)) < 0.12
        risk[1:, 1:] = np.round(np.where(mask, low_r, high_r), 3)
    else:
        max_r = 9.0
        gain[1:, 1:] = np.round(npr.uniform(0.0, 100.0, size=(n, n)), 3)
        risk[1:, 1:] = np.round(npr.uniform(0.0, max_r, size=(n, n)), 3)

    gain[1:, 1:] = np.round(gain[1:, 1:], 3)
    risk[1:, 1:] = np.round(risk[1:, 1:], 3)
    np.fill_diagonal(gain, 0.0)
    np.fill_diagonal(risk, 0.0)

    # Plant base permutation (Smith order + controlled local perturbations for constrained families)
    base_perm = smith_order(n, length, pin)
    edges = []
    left = [1] * (n + 1)
    right = [n] * (n + 1)

    has_m = False
    has_int = False
    if fam == 'F01_small16':
        has_m = (sub_idx >= 5)
        has_int = (sub_idx >= 7)
    elif fam in ('F05_dag_sparse', 'F06_dag_dense', 'F08_dag_int'):
        has_m = True
    elif fam == 'F09_high_risk':
        has_m = (sub_idx >= 5)
    elif fam == 'F10_heavy_cost':
        has_m = (sub_idx >= 6)

    if fam in ('F07_int_tight', 'F08_dag_int') or (fam == 'F01_small16' and sub_idx >= 7):
        has_int = True

    # Perturb base_perm modestly when DAG or intervals exist so constraints fight Smith's rule mildly
    if has_m or has_int:
        n_swaps = max(2, n // 12)
        for _ in range(n_swaps):
            i = rng.randint(0, n - 2)
            j = min(n - 1, i + rng.randint(1, max(2, n // 15)))
            base_perm[i], base_perm[j] = base_perm[j], base_perm[i]

    if has_m:
        edge_set = set()
        if fam == 'F06_dag_dense':
            n_layers = rng.randint(8, 20)
            layer_of = [0] * n
            for k in range(n):
                layer_of[k] = min(n_layers - 1, (k * n_layers) // n)
            target_m = int(n * rng.uniform(2.0, 3.5))
            att = 0
            while len(edge_set) < target_m and att < target_m * 25:
                att += 1
                k1 = rng.randint(0, n - 2)
                k2 = rng.randint(k1 + 1, min(n - 1, k1 + max(4, n // 4)))
                if layer_of[k1] < layer_of[k2]:
                    edge_set.add((base_perm[k1], base_perm[k2]))
        else:
            mult_m = rng.uniform(0.5, 1.2) if fam != 'F01_small16' else rng.uniform(0.4, 0.8)
            target_m = max(2, int(n * mult_m))
            att = 0
            while len(edge_set) < target_m and att < target_m * 25:
                att += 1
                k1 = rng.randint(0, n - 2)
                k2 = rng.randint(k1 + 1, min(n - 1, k1 + max(3, n // 4)))
                edge_set.add((base_perm[k1], base_perm[k2]))
        edges = sorted(edge_set)

    if has_int:
        for k, a in enumerate(base_perm, 1):
            if fam == 'F01_small16':
                hw = rng.randint(2, max(3, n // 3))
            elif fam == 'F07_int_tight':
                hw = rng.randint(6, max(8, min(35, n // 8)))
            else:
                hw = rng.randint(10, max(12, n // 6))
            left[a] = max(1, k - rng.randint(2, hw))
            right[a] = min(n, k + rng.randint(2, hw))

    c_base = compute_cost(base_perm, initial, length, pin, pout)

    if fam == 'F01_small16':
        bud_mult = rng.uniform(1.005, 1.10)
    elif fam == 'F02_uncon_loose':
        bud_mult = rng.uniform(1.6, 3.0)
    elif fam == 'F03_uncon_tight':
        bud_mult = rng.uniform(1.005, 1.035)
    elif fam == 'F04_clustered_sym':
        bud_mult = rng.uniform(1.03, 1.40)
    elif fam in ('F05_dag_sparse', 'F06_dag_dense', 'F07_int_tight'):
        bud_mult = rng.uniform(1.02, 1.15)
    elif fam == 'F08_dag_int':
        bud_mult = rng.uniform(1.02, 1.12)
    elif fam == 'F09_high_risk':
        bud_mult = rng.uniform(1.03, 1.50)
    elif fam == 'F10_heavy_cost':
        bud_mult = rng.uniform(1.003, 1.025)
    else:
        bud_mult = 1.15

    budget = max(c_base, int(c_base * bud_mult))
    txt = format_instance(n, initial, budget, q, length, pin, pout, gain, risk, edges, left, right)

    fname = f'{case_id:02d}_{fam}_s{seed}.in'
    fpath = os.path.join(BENCH_DIR, fname)
    with open(fpath, 'w') as f:
        f.write(txt)

    return {
        'id': case_id,
        'name': f'{case_id:02d}_{fam}',
        'family': fam,
        'seed': seed,
        'N': n,
        'M': len(edges),
        'has_int': has_int,
        'budget': budget,
        'path': fpath,
    }


def compute_ub(meta):
    p = subprocess.run([UPPER_BIN], stdin=open(meta['path'], 'r'), text=True, capture_output=True, timeout=30)
    assert p.returncode == 0, f'upper_bound failed on {meta["name"]}: {p.stderr}'
    parts = p.stdout.strip().split()
    meta['C_smith'] = int(parts[0])
    meta['UB_pts'] = float(parts[1])
    meta['G_ap_avg'] = float(parts[2])
    meta['R_ap_avg'] = float(parts[3])
    return meta


def generate_suite(workers):
    os.makedirs(BENCH_DIR, exist_ok=True)
    os.makedirs(TMP_DIR, exist_ok=True)
    t0 = time.perf_counter()
    print('Generating 100 benchmark instances across 10 families...')
    metas = []
    for cid in range(100):
        metas.append(gen_one(cid))
    print(f'Generated 100 files in {time.perf_counter() - t0:.2f}s. Computing provable relaxation UBs...')
    t1 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        metas = list(ex.map(compute_ub, metas))
    metas.sort(key=lambda m: m['id'])
    with open(META_PATH, 'w') as f:
        json.dump({'cases': metas}, f, indent=2)
    print(f'Computed 100 UBs in {time.perf_counter() - t1:.2f}s. Saved {META_PATH}.')
    for fam in FAMILIES:
        sub = [m for m in metas if m['family'] == fam]
        avg_ub = sum(m['UB_pts'] for m in sub) / len(sub)
        avg_g = sum(m['G_ap_avg'] for m in sub) / len(sub)
        avg_r = sum(m['R_ap_avg'] for m in sub) / len(sub)
        avg_cr = sum(m['C_smith'] / m['budget'] for m in sub) / len(sub)
        print(f'  {fam:18s}: n={len(sub)} avg_UB={avg_ub:7.3f} Csm/B={avg_cr:.4f} Gap_avg={avg_g:6.2f} Rap_avg={avg_r:5.2f}')


def eval_one(args):
    solver_bin, meta = args
    in_path = meta['path']
    out_path = os.path.join(TMP_DIR, f'bench_out_{meta["id"]:02d}.txt')
    t0 = time.perf_counter()
    with open(in_path, 'r') as fin:
        pr = subprocess.run([solver_bin], stdin=fin, text=True, capture_output=True, timeout=20)
    dt = time.perf_counter() - t0
    if pr.returncode != 0:
        raise RuntimeError(f'Solver failed on {meta["name"]} rc={pr.returncode} err={pr.stderr}')
    with open(out_path, 'w') as fout:
        fout.write(pr.stdout)
    sc = subprocess.run([SCORER, in_path, out_path], text=True, capture_output=True, timeout=15)
    valid = 'valid: yes' in sc.stdout
    if sc.returncode != 0 or not valid:
        raise RuntimeError(f'INVALID output on {meta["name"]}:\n{sc.stdout}\n{sc.stderr}')
    m_cost = re.search(r'cost:\s*(\d+)\s*/\s*(\d+)', sc.stdout)
    m_gain = re.search(r'gain:\s*([0-9.-]+)', sc.stdout)
    m_risk = re.search(r'risk:\s*([0-9.-]+)', sc.stdout)
    m_pts = re.search(r'points:\s*([0-9.]+)', sc.stdout)
    cost = int(m_cost.group(1))
    gain = float(m_gain.group(1))
    risk = float(m_risk.group(1))
    pts = float(m_pts.group(1))
    ub = meta['UB_pts']
    if pts > ub + 1e-4:
        print(f'WARNING UB VIOLATION on {meta["name"]}: pts={pts:.6f} > UB={ub:.6f}', file=sys.stderr)
    return {
        'id': meta['id'],
        'name': meta['name'],
        'family': meta['family'],
        'N': meta['N'],
        'M': meta['M'],
        'has_int': meta['has_int'],
        'budget': meta['budget'],
        'cost': cost,
        'gain': gain,
        'risk': risk,
        'pts': pts,
        'ub': ub,
        'gap': ub - pts,
        'pct_ub': (100.0 * pts / ub) if ub > 0 else 100.0,
        'dt': dt,
    }


def run_bench(solver_bin, suite, workers, save_path, compare_path):
    os.makedirs(TMP_DIR, exist_ok=True)
    with open(META_PATH, 'r') as f:
        metas = json.load(f)['cases']
    if suite == 'fast':
        metas = [m for m in metas if (m['id'] % 10) < 3]
    t0 = time.perf_counter()
    tasks = [(solver_bin, m) for m in metas]
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        results = list(ex.map(eval_one, tasks))
    wall = time.perf_counter() - t0
    results.sort(key=lambda r: r['id'])

    comp_map = None
    if compare_path and os.path.exists(compare_path):
        with open(compare_path, 'r') as f:
            cd = json.load(f)
        comp_map = {r['id']: r for r in cd['results']}

    print(f'\n=== BENCHMARK ({suite}, {len(results)} tests, workers={workers}, wall={wall:.1f}s) ===')
    if comp_map:
        print(f'{"Family":18s} | {"Base":>7s} | {"New":>7s} | {"Delta":>7s} | {"UB":>7s} | {"%UB":>6s} | {"Gap":>6s} | {"MaxDt":>5s} | {"Worst":>7s}')
        print('-' * 95)
    else:
        print(f'{"Family":18s} | {"AvgPts":>7s} | {"AvgUB":>7s} | {"%UB":>6s} | {"AvgGap":>6s} | {"MaxDt":>5s} | {"Worst":>7s}')
        print('-' * 75)

    for fam in FAMILIES:
        sub = [r for r in results if r['family'] == fam]
        if not sub:
            continue
        avg_p = sum(r['pts'] for r in sub) / len(sub)
        avg_u = sum(r['ub'] for r in sub) / len(sub)
        pct_u = 100.0 * avg_p / avg_u if avg_u > 0 else 100.0
        avg_g = avg_u - avg_p
        max_dt = max(r['dt'] for r in sub)
        worst = min(r['pts'] for r in sub)
        if comp_map:
            bsub = [comp_map[r['id']] for r in sub if r['id'] in comp_map]
            avg_b = sum(r['pts'] for r in bsub) / len(bsub) if bsub else 0.0
            d = avg_p - avg_b
            print(f'{fam:18s} | {avg_b:7.3f} | {avg_p:7.3f} | {d:+7.3f} | {avg_u:7.3f} | {pct_u:5.1f}% | {avg_g:6.2f} | {max_dt:5.2f} | {worst:7.3f}')
        else:
            print(f'{fam:18s} | {avg_p:7.3f} | {avg_u:7.3f} | {pct_u:5.1f}% | {avg_g:6.2f} | {max_dt:5.2f} | {worst:7.3f}')

    tot_p = sum(r['pts'] for r in results)
    mean_p = tot_p / len(results)
    mean_u = sum(r['ub'] for r in results) / len(results)
    pct_all = 100.0 * mean_p / mean_u if mean_u > 0 else 100.0
    max_dt_all = max(r['dt'] for r in results)
    worst_all = min(results, key=lambda r: r['pts'])

    print('-' * (95 if comp_map else 75))
    if comp_map:
        tot_b = sum(comp_map[r['id']]['pts'] for r in results if r['id'] in comp_map)
        mean_b = tot_b / len(results)
        wins = sum(1 for r in results if r['id'] in comp_map and r['pts'] > comp_map[r['id']]['pts'] + 1e-4)
        losses = sum(1 for r in results if r['id'] in comp_map and r['pts'] < comp_map[r['id']]['pts'] - 1e-4)
        ties = len(results) - wins - losses
        print(f'TOTAL: {tot_p:.3f} (base {tot_b:.3f}, diff {tot_p - tot_b:+.3f}) | MEAN: {mean_p:.3f} ({mean_p - mean_b:+.3f}) | %UB: {pct_all:.2f}% | W/T/L={wins}/{ties}/{losses} | max_dt={max_dt_all:.2f}s | valid={len(results)}/{len(results)}')
        diffs = sorted([(r['pts'] - comp_map[r['id']]['pts'], r) for r in results if r['id'] in comp_map], key=lambda x: x[0])
        print('Top regressions:', ', '.join(f'{r["name"]}({r["id"]}):{d:+.3f}' for d, r in diffs[:5]))
        print('Top improvers:  ', ', '.join(f'{r["name"]}({r["id"]}):{d:+.3f}' for d, r in diffs[-5:][::-1]))
    else:
        print(f'TOTAL: {tot_p:.3f} | MEAN: {mean_p:.3f} | AvgUB: {mean_u:.3f} | %UB: {pct_all:.2f}% | max_dt={max_dt_all:.2f}s | worst={worst_all["name"]}#{worst_all["id"]}={worst_all["pts"]:.3f} | valid={len(results)}/{len(results)}')

    if save_path:
        payload = {
            'solver': solver_bin,
            'suite': suite,
            'total_pts': tot_p,
            'mean_pts': mean_p,
            'mean_ub': mean_u,
            'pct_ub': pct_all,
            'max_dt': max_dt_all,
            'results': results,
        }
        with open(save_path, 'w') as f:
            json.dump(payload, f, indent=2)
        print(f'Saved results to {save_path}')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--generate', action='store_true')
    ap.add_argument('--solver', default=DEFAULT_SOLVER)
    ap.add_argument('--suite', choices=['full', 'fast'], default='full')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--save', default='')
    ap.add_argument('--compare', default='')
    args = ap.parse_args()
    if args.generate:
        generate_suite(args.workers)
    else:
        run_bench(args.solver, args.suite, args.workers, args.save, args.compare)


if __name__ == '__main__':
    main()
