import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import time

SCRATCH = r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch'
PROF_CPP = os.path.join(SCRATCH, 'prof_solver.cpp')
PROF_EXE = os.path.join(SCRATCH, 'prof_solver.exe')
META_PATH = os.path.join(SCRATCH, 'bench100', 'meta.json')

PHASE_NAMES = [
    'init_greedy', 'init_flow', 'init_dag_patch', 'init_gpatch', 'init_repair_fb',
    'init_ls_wp', 'init_alt_ep', 'sa_main', 'deep_pol1', 'sa_f5', 'sa_ils2',
    'deep_pol2', 'ils_loop', 'final_polish'
]

MOD_NAMES = [
    'win_dp', 'win_patch_pass', 'dag_batch_patch', 'global_patch',
    'ruin_recreate', 'cross_prefix', 'cross_regret'
]


def resolve_scratch(p):
    return p if os.path.isabs(p) else os.path.join(SCRATCH, p)


def must_replace(src, old, new, label):
    cnt = src.count(old)
    assert cnt == 1, f'Expected 1 occurrence of [{label}], got {cnt}'
    return src.replace(old, new)


def must_sub(src, pat, repl, label):
    new_src, cnt = re.subn(pat, repl, src)
    assert cnt == 1, f'Expected 1 occurrence of [{label}], got {cnt}'
    return new_src


def build_prof_cpp(src_path):
    with open(src_path, 'r', encoding='utf-8') as f:
        src = f.read()

    n_ph = len(PHASE_NAMES)
    n_md = len(MOD_NAMES)

    prof_header = f'''struct ProfData {{
  double ph_t[{n_ph}] = {{0}}, ph_g[{n_ph}] = {{0}};
  double sa_t = 0.0;
  uint64_t sa_it = 0, sa_tr[7] = {{0}}, sa_ac[7] = {{0}}, sa_st[7] = {{0}}, sa_gb[7] = {{0}};
  double sa_gain[7] = {{0}};
  uint64_t sa_dec_tr[10] = {{0}}, sa_dec_ac[10] = {{0}}, sa_dec_gb[10] = {{0}};
  double sa_dec_gain[10] = {{0}};
  double ls_t[8] = {{0}}, ls_st_g[8] = {{0}}, ls_gb_g[8] = {{0}};
  uint64_t ls_mv[8] = {{0}};
  int ls_step = 0;
  uint64_t m_calls[{n_md}] = {{0}}, m_st_imp[{n_md}] = {{0}}, m_gb_imp[{n_md}] = {{0}};
  double m_t[{n_md}] = {{0}}, m_st_g[{n_md}] = {{0}}, m_gb_g[{n_md}] = {{0}};
  int used_f5 = 0;
  double wall_tot = 0.0;
}} PROF;
static double p_now() {{ return chrono::duration<double>(chrono::steady_clock::now() - start_tp).count(); }}
static double cur_bts() {{ return b_ok ? b_ts : 0.0; }}
static void prof_dump() {{
  PROF.wall_tot = p_now();
  fprintf(stderr, "PROF_JSON:{{\\"N\\":%d,\\"M\\":%d,\\"has_int\\":%d,\\"wall\\":%.6f,\\"b_ts\\":%.6f,\\"used_f5\\":%d,\\"sa_t\\":%.6f,\\"sa_it\\":%llu,",
          N, M, (int)has_int, PROF.wall_tot, cur_bts(), PROF.used_f5, PROF.sa_t, (unsigned long long)PROF.sa_it);
  fprintf(stderr, "\\"ph_t\\":["); for (int i = 0; i < {n_ph}; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.ph_t[i]);
  fprintf(stderr, "],\\"ph_g\\":["); for (int i = 0; i < {n_ph}; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.ph_g[i]);
  fprintf(stderr, "],\\"sa_tr\\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_tr[i]);
  fprintf(stderr, "],\\"sa_ac\\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_ac[i]);
  fprintf(stderr, "],\\"sa_st\\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_st[i]);
  fprintf(stderr, "],\\"sa_gb\\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_gb[i]);
  fprintf(stderr, "],\\"sa_gain\\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.sa_gain[i]);
  fprintf(stderr, "],\\"sa_dec_tr\\":["); for (int i = 0; i < 10; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_dec_tr[i]);
  fprintf(stderr, "],\\"sa_dec_ac\\":["); for (int i = 0; i < 10; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_dec_ac[i]);
  fprintf(stderr, "],\\"sa_dec_gb\\":["); for (int i = 0; i < 10; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_dec_gb[i]);
  fprintf(stderr, "],\\"sa_dec_gain\\":["); for (int i = 0; i < 10; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.sa_dec_gain[i]);
  fprintf(stderr, "],\\"ls_t\\":["); for (int i = 1; i <= 7; ++i) fprintf(stderr, "%s%.6f", i > 1 ? "," : "", PROF.ls_t[i]);
  fprintf(stderr, "],\\"ls_mv\\":["); for (int i = 1; i <= 7; ++i) fprintf(stderr, "%s%llu", i > 1 ? "," : "", (unsigned long long)PROF.ls_mv[i]);
  fprintf(stderr, "],\\"ls_st_g\\":["); for (int i = 1; i <= 7; ++i) fprintf(stderr, "%s%.6f", i > 1 ? "," : "", PROF.ls_st_g[i]);
  fprintf(stderr, "],\\"ls_gb_g\\":["); for (int i = 1; i <= 7; ++i) fprintf(stderr, "%s%.6f", i > 1 ? "," : "", PROF.ls_gb_g[i]);
  fprintf(stderr, "],\\"m_calls\\":["); for (int i = 0; i < {n_md}; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.m_calls[i]);
  fprintf(stderr, "],\\"m_t\\":["); for (int i = 0; i < {n_md}; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.m_t[i]);
  fprintf(stderr, "],\\"m_st_imp\\":["); for (int i = 0; i < {n_md}; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.m_st_imp[i]);
  fprintf(stderr, "],\\"m_gb_imp\\":["); for (int i = 0; i < {n_md}; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.m_gb_imp[i]);
  fprintf(stderr, "],\\"m_st_g\\":["); for (int i = 0; i < {n_md}; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.m_st_g[i]);
  fprintf(stderr, "],\\"m_gb_g\\":["); for (int i = 0; i < {n_md}; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.m_gb_g[i]);
  fprintf(stderr, "]}}\\n");
}}
struct ScopedMod {{
  int idx_; double t0_, s0_, b0_; State* st_; const State* cst_;
  ScopedMod(int idx, State* st = nullptr) : idx_(idx), t0_(p_now()), s0_(st ? st->ts() : 0.0), b0_(cur_bts()), st_(st), cst_(st) {{
    PROF.m_calls[idx_]++;
  }}
  ScopedMod(int idx, const State& out, bool dummy) : idx_(idx), t0_(p_now()), s0_(0.0), b0_(cur_bts()), st_(nullptr), cst_(&out) {{
    (void)dummy; PROF.m_calls[idx_]++;
  }}
  ~ScopedMod() {{
    PROF.m_t[idx_] += p_now() - t0_;
    double nb = cur_bts();
    if (nb > b0_ + 1e-13) {{ PROF.m_gb_imp[idx_]++; PROF.m_gb_g[idx_] += nb - b0_; }}
    if (st_) {{ double ns = st_->ts(); if (ns > s0_ + 1e-13) {{ PROF.m_st_imp[idx_]++; PROF.m_st_g[idx_] += ns - s0_; }} }}
  }}
}};

void preprocess() {{'''
    src = must_replace(src, 'void preprocess() {', prof_header, 'prof_header')

    # Instrument modules:
    src = must_replace(src,
        'bool win_dp(State& st, const vector<int>& sl, db& gam_ref, bool cost_only = false) {\n  int K = (int)sl.size();',
        'bool win_dp(State& st, const vector<int>& sl, db& gam_ref, bool cost_only = false) {\n  ScopedMod _pm(0, &st);\n  int K = (int)sl.size();',
        'win_dp')
    src = must_replace(src,
        'void win_patch_pass(State& st, db tl) {\n  if (st.C > B || N < 14) return;',
        'void win_patch_pass(State& st, db tl) {\n  ScopedMod _pm(1, &st);\n  if (st.C > B || N < 14) return;',
        'win_patch_pass')
    src = must_replace(src,
        'bool dag_batch_patch(int rY, db estG, int* out_pi, db gam, int sel_mode) {\n  if (M == 0 || N < 4 || rY < 3) return false;',
        'bool dag_batch_patch(int rY, db estG, int* out_pi, db gam, int sel_mode) {\n  ScopedMod _pm(2, nullptr);\n  if (M == 0 || N < 4 || rY < 3) return false;',
        'dag_batch_patch')
    src = must_replace(src,
        'bool global_patch(int rY, db estG, int* out_pi, int first_sz = 0, db gam = 0.0) {\n  if (M > 0 || N < 4 || rY < 3) return false;',
        'bool global_patch(int rY, db estG, int* out_pi, int first_sz = 0, db gam = 0.0) {\n  ScopedMod _pm(3, nullptr);\n  if (M > 0 || N < 4 || rY < 3) return false;',
        'global_patch')
    src = must_replace(src,
        'bool ruin_recreate(State& st, db gam_ins, db tl) {\n  if (N < 12) return false;',
        'bool ruin_recreate(State& st, db gam_ins, db tl) {\n  ScopedMod _pm(4, &st);\n  if (N < 12) return false;',
        'ruin_recreate')
    src = must_replace(src,
        'bool cross_prefix(const int* p1, const int* p2, State& out) {\n  if (N < 4) return false;',
        'bool cross_prefix(const int* p1, const int* p2, State& out) {\n  ScopedMod _pm(5, out, true);\n  if (N < 4) return false;',
        'cross_prefix')
    src = must_replace(src,
        'bool cross_regret(const int* p1, const int* p2, State& out, db tl) {\n  if (N < 12) return false;',
        'bool cross_regret(const int* p1, const int* p2, State& out, db tl) {\n  ScopedMod _pm(6, out, true);\n  if (N < 12) return false;',
        'cross_regret')

    # Instrument local_search steps 1..7
    src = must_replace(src,
        '  auto refresh = [&]() { cur_ls = st.ls(); totG = (db)(zG + st.G); invG = (totG > 0.0) ? (1.0 / totG) : 0.0; sub_st(st); };',
        '  auto refresh = [&]() { double pb = cur_bts(); cur_ls = st.ls(); totG = (db)(zG + st.G); invG = (totG > 0.0) ? (1.0 / totG) : 0.0; sub_st(st); PROF.ls_mv[PROF.ls_step]++; double nb = cur_bts(); if (nb > pb + 1e-13) PROF.ls_gb_g[PROF.ls_step] += (nb - pb); };',
        'ls_refresh')

    ls_markers = [
        (1, '    // 1. Best-improvement 1-node relocate'),
        (2, '    // 2. Symmetric candidate Or-opt/3-opt + revB/revA + non-adjacent block swap'),
        (3, '    // 3. 2-node swap'),
        (4, '    // 4. 2-opt segment reversal'),
        (5, '    // 5. Bounded small block relocate'),
        (6, '    // 6. Candidate-guided 4-opt Double-Bridge when stalled'),
        (7, '    // 7. Variable-depth Ejection Chain (depth-2 compound relocate) when stalled'),
    ]
    for s_id, marker in ls_markers:
        prefix = (
            '    double _ls_t0 = 0, _ls_s0 = 0;\n'
            if s_id == 1 else
            f'    PROF.ls_t[{s_id - 1}] += p_now() - _ls_t0; PROF.ls_st_g[{s_id - 1}] += st.ts() - _ls_s0;\n'
        )
        repl = f'{prefix}    PROF.ls_step = {s_id}; _ls_t0 = p_now(); _ls_s0 = st.ts();\n{marker}'
        src = must_replace(src, marker, repl, f'ls_step_{s_id}')
    src = must_replace(src,
        '    if (!imp) break;\n  }\n}',
        '    PROF.ls_t[7] += p_now() - _ls_t0; PROF.ls_st_g[7] += st.ts() - _ls_s0;\n    if (!imp) break;\n  }\n}',
        'ls_step_7_end')

    # Instrument sa_run (with 10-decile tracking)
    src = must_replace(src,
        '  auto ack = [&](int op, int ac) { upd_g(); rec(); ok_c[op] += (ac == 2 ? 3 : 1); };',
        '  int _dec = 0;\n  auto ack = [&](int op, int ac) { double pb = cur_bts(); upd_g(); rec(); ok_c[op] += (ac == 2 ? 3 : 1); PROF.sa_ac[op]++; PROF.sa_dec_ac[_dec]++; if (ac == 2) PROF.sa_st[op]++; double nb = cur_bts(); if (nb > pb + 1e-13) { PROF.sa_gb[op]++; PROF.sa_gain[op] += (nb - pb); PROF.sa_dec_gb[_dec]++; PROF.sa_dec_gain[_dec] += (nb - pb); } };',
        'sa_ack')
    src = must_replace(src,
        '  for (uint64_t it = 0;; ++it) {',
        '  double _sa_t0 = p_now();\n  for (uint64_t it = 0;; ++it) {',
        'sa_loop_start')
    src = must_replace(src,
        '      db p = (now - t0) / dur; t_m = T0 * exp(log_r * p); invT = 1.0 / t_m;',
        '      db p = (now - t0) / dur; _dec = min(9, max(0, (int)(p * 10.0))); t_m = T0 * exp(log_r * p); invT = 1.0 / t_m;',
        'sa_decile_upd')
    src = must_replace(src,
        '    tr_c[op]++; ll dg, de, dc;',
        '    tr_c[op]++; PROF.sa_it++; PROF.sa_tr[op]++; PROF.sa_dec_tr[_dec]++; ll dg, de, dc;',
        'sa_op_count')
    src = must_replace(src,
        '  if (st.C <= B) sub_st(st);\n}\n\nvoid kick(',
        '  PROF.sa_t += p_now() - _sa_t0;\n  if (st.C <= B) sub_st(st);\n}\n\nvoid kick(',
        'sa_loop_end')

    # Instrument main phases + early exits
    src = must_replace(src,
        '  if (N == 1) { printf("1\\n"); return 0; }',
        '  if (N == 1) { printf("1\\n"); prof_dump(); return 0; }',
        'ret_n1')
    src = must_replace(src,
        '      for (int k = 0; k < N; ++k) printf("%d%c", b_pi[k] + 1, (k + 1 == N) ? \'\\n\' : \' \');\n      return 0;',
        '      for (int k = 0; k < N; ++k) printf("%d%c", b_pi[k] + 1, (k + 1 == N) ? \'\\n\' : \' \');\n      prof_dump();\n      return 0;',
        'ret_small')

    src = must_replace(src,
        '  for (auto& cfg : cfgs) {',
        '  double _pt = 0, _pg = 0;\n  _pt = p_now(); _pg = cur_bts();\n  for (auto& cfg : cfgs) {',
        'ph0_start')
    src = must_replace(src,
        '  if (M > 0 && N >= 4 && elapsed() < 0.48) {',
        '  PROF.ph_t[0] += p_now() - _pt; PROF.ph_g[0] += cur_bts() - _pg;\n  _pt = p_now(); _pg = cur_bts();\n  if (M > 0 && N >= 4 && elapsed() < 0.48) {',
        'ph1_flow')
    src = must_replace(src,
        '  bool patch_won = false;\n  if (M > 0 && N >= 6) {',
        '  PROF.ph_t[1] += p_now() - _pt; PROF.ph_g[1] += cur_bts() - _pg;\n  bool patch_won = false;\n  _pt = p_now(); _pg = cur_bts();\n  if (M > 0 && N >= 6) {',
        'ph2_dag_start')
    src = must_replace(src,
        '    if (b_ok && b_ls > pb + 1e-12) patch_won = true;\n  }\n  if (M == 0 && N >= 4) {',
        '    if (b_ok && b_ls > pb + 1e-12) patch_won = true;\n  }\n  PROF.ph_t[2] += p_now() - _pt; PROF.ph_g[2] += cur_bts() - _pg;\n  _pt = p_now(); _pg = cur_bts();\n  if (M == 0 && N >= 4) {',
        'ph3_gpatch_start')
    src = must_replace(src,
        '  if (!b_ok) {\n    for (int r = 0; r < 24',
        '  PROF.ph_t[3] += p_now() - _pt; PROF.ph_g[3] += cur_bts() - _pg;\n  _pt = p_now(); _pg = cur_bts();\n  if (!b_ok) {\n    for (int r = 0; r < 24',
        'ph4_repair_start')
    src = must_replace(src,
        '  if (b_ok) {\n    sort(inits.begin()',
        '  PROF.ph_t[4] += p_now() - _pt; PROF.ph_g[4] += cur_bts() - _pg;\n  if (b_ok) {\n    sort(inits.begin()',
        'ph4_repair_end')
    src = must_replace(src,
        '    State cur; cur.init(b_pi);\n    local_search(cur, min(elapsed() + 0.24, TL - 0.5), 5);',
        '    State cur; cur.init(b_pi); _pt = p_now(); _pg = cur_bts();\n    local_search(cur, min(elapsed() + 0.24, TL - 0.5), 5);',
        'ph5_ls_wp_start')
    src = must_replace(src,
        '    for (int i = 0; i < (int)inits.size() && (int)ep.size() < 4 && elapsed() < 1.15; ++i) {',
        '    PROF.ph_t[5] += p_now() - _pt; PROF.ph_g[5] += cur_bts() - _pg;\n    _pt = p_now(); _pg = cur_bts();\n    for (int i = 0; i < (int)inits.size() && (int)ep.size() < 4 && elapsed() < 1.15; ++i) {',
        'ph6_alt_ep_start')
    src = must_replace(src,
        '    if (b_C > 0.94 * B) learned_gam = max(learned_gam, 3.0);',
        '    PROF.ph_t[6] += p_now() - _pt; PROF.ph_g[6] += cur_bts() - _pg; PROF.used_f5 = use_f5 ? 1 : 0;\n    if (b_C > 0.94 * B) learned_gam = max(learned_gam, 3.0);',
        'ph6_alt_ep_end')
    src = must_sub(src,
        r'(      cur\.init\(b_pi\); sa_run\(cur, d1, tA1, [^,]+, max\(6\.0, learned_gam\)\); proc\(cur, 0\.10\);)',
        r'      _pt = p_now(); _pg = cur_bts();\n\1 PROF.ph_t[7] += p_now() - _pt; PROF.ph_g[7] += cur_bts() - _pg;',
        'ph7_sa_main')
    src = must_replace(src,
        '    deep_pol(0.14, 0.07, true);',
        '    _pt = p_now(); _pg = cur_bts(); deep_pol(0.14, 0.07, true); PROF.ph_t[8] += p_now() - _pt; PROF.ph_g[8] += cur_bts() - _pg;',
        'ph8_dp1')
    src = must_replace(src,
        '      if (use_f5) {\n        db d2 = min(rem2 * 0.45, 0.45);',
        '      if (use_f5) {\n        _pt = p_now(); _pg = cur_bts();\n        db d2 = min(rem2 * 0.45, 0.45);',
        'ph9_f5_start')
    src = must_sub(src,
        r'(        if \(elapsed\(\) < TL - 0\.25 && (?:cross_regret|path_relink)\(b_pi, f5\.pi, ch, TL - 0\.20\)\) ep_add\(ch\);)\n      \} else \{',
        r'\1\n        PROF.ph_t[9] += p_now() - _pt; PROF.ph_g[9] += cur_bts() - _pg;\n      } else {\n        _pt = p_now(); _pg = cur_bts();',
        'ph10_ils2_start')
    src = must_sub(src,
        r'(        sa_run\(cur, d2, tA2, [^,]+, max\(6\.0, learned_gam\)\); proc\(cur, 0\.08\);)\n      \}',
        r'\1\n        PROF.ph_t[10] += p_now() - _pt; PROF.ph_g[10] += cur_bts() - _pg;\n      }',
        'ph10_ils2_end')
    src = must_sub(src,
        r'(        deep_pol\(0\.11, 0\.05, (?:false|true)\);)',
        r'        _pt = p_now(); _pg = cur_bts();\n\1 PROF.ph_t[11] += p_now() - _pt; PROF.ph_g[11] += cur_bts() - _pg;',
        'ph11_dp2')
    src = must_replace(src,
        '    int iter = 0;\n    while (elapsed() < TL - 0.16) {',
        '    _pt = p_now(); _pg = cur_bts();\n    int iter = 0;\n    while (elapsed() < TL - 0.16) {',
        'ph12_ils_start')
    src = must_replace(src,
        '    cur.init(b_pi);\n    local_search(cur, 4.44, 8);',
        '    PROF.ph_t[12] += p_now() - _pt; PROF.ph_g[12] += cur_bts() - _pg;\n    _pt = p_now(); _pg = cur_bts();\n    cur.init(b_pi);\n    local_search(cur, 4.44, 8);',
        'ph13_final_start')
    src = must_replace(src,
        '    local_search(cur, 4.56, 5);\n  }',
        '    local_search(cur, 4.56, 5);\n    PROF.ph_t[13] += p_now() - _pt; PROF.ph_g[13] += cur_bts() - _pg;\n  }',
        'ph13_final_end')
    src = must_replace(src,
        '  else for (int k = 0; k < N; ++k) printf("%d%c", topo_ord[k] + 1, (k + 1 == N) ? \'\\n\' : \' \');\n  return 0;',
        '  else for (int k = 0; k < N; ++k) printf("%d%c", topo_ord[k] + 1, (k + 1 == N) ? \'\\n\' : \' \');\n  prof_dump();\n  return 0;',
        'ret_end')

    with open(PROF_CPP, 'w', encoding='utf-8') as f:
        f.write(src)
    print(f'Wrote instrumented profiler source {PROF_CPP} from {src_path} ({len(src)} chars)')


def run_one(meta):
    with open(meta['path'], 'r') as fin:
        pr = subprocess.run([PROF_EXE], stdin=fin, text=True, capture_output=True, timeout=20)
    assert pr.returncode == 0, f'prof_solver failed on {meta["name"]}: {pr.stderr}'
    m = re.search(r'PROF_JSON:(\{.*\})', pr.stderr)
    assert m, f'Missing PROF_JSON on {meta["name"]}: {pr.stderr}'
    d = json.loads(m.group(1))
    d['id'] = meta['id']
    d['name'] = meta['name']
    d['family'] = meta['family']
    return d


def count_module_lines(src_path):
    with open(src_path, 'r', encoding='utf-8') as f:
        lines = f.readlines()
    sigs = [
        ('solve_small_dp', 'void solve_small_dp()'),
        ('win_dp', 'bool win_dp('),
        ('cycle_patch', 'bool cycle_patch('),
        ('global_patch', 'bool global_patch('),
        ('dag_batch_patch', 'bool dag_batch_patch('),
        ('win_patch+pass', 'bool win_patch('),
        ('flow_init', 'bool flow_init('),
        ('feas_sa_init', 'bool feas_sa_init('),
        ('repair_cost', 'void repair_cost('),
        ('local_search', 'void local_search('),
        ('dp_pass', 'void dp_pass('),
        ('sa_run', 'void sa_run('),
        ('regret_ins+ruin', 'bool regret_ins('),
        ('cross_prefix', 'bool cross_prefix('),
        ('cross_regret', 'bool cross_regret('),
    ]
    pos_list = []
    for name, sig in sigs:
        for idx, ln in enumerate(lines, 1):
            if sig in ln:
                pos_list.append((idx, name))
                break
    pos_list.sort()
    spans = {}
    for i, (ln, name) in enumerate(pos_list):
        end_ln = pos_list[i + 1][0] - 1 if i + 1 < len(pos_list) else len(lines)
        spans[name] = end_ln - ln + 1
    return spans


def summarize(workers, src_path, out_path):
    with open(META_PATH, 'r') as f:
        metas = [m for m in json.load(f)['cases'] if (m['id'] % 10) < 3]
    t0 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        rows = list(ex.map(run_one, metas))
    wall = time.perf_counter() - t0
    rows.sort(key=lambda r: r['id'])
    with open(out_path, 'w') as f:
        json.dump({'wall': wall, 'rows': rows}, f, indent=2)
    n = len(rows)
    print(f'\n=== PROFILER SUMMARY ({n} tests, wall={wall:.1f}s) ===')
    print(f'Saved telemetry to {out_path}')

    print('\n--- Phase Timing & Global-Best Pts Gain (avg per test) ---')
    print(f'{"Phase":16s} | {"AvgSec":>7s} | {"TotPtsGain":>10s} | {"Pts/Sec":>8s}')
    for i, nm in enumerate(PHASE_NAMES):
        avg_t = sum(r['ph_t'][i] for r in rows) / n
        tot_g = sum(r['ph_g'][i] for r in rows)
        tot_t = sum(r['ph_t'][i] for r in rows)
        rate = tot_g / max(1e-6, tot_t)
        print(f'{nm:16s} | {avg_t:7.4f} | {tot_g:10.4f} | {rate:8.3f}')

    f5_cnt = sum(r['used_f5'] for r in rows)
    print(f'use_f5 triggered: {f5_cnt}/{n} tests')

    print('\n--- SA Throughput & Operator Stats ---')
    fams = []
    for r in rows:
        if r['family'] not in fams:
            fams.append(r['family'])
    for fam in fams:
        sub = [r for r in rows if r['family'] == fam and r['sa_t'] > 0]
        if not sub:
            continue
        mips = sum(r['sa_it'] for r in sub) / max(1e-6, sum(r['sa_t'] for r in sub)) / 1e6
        avgN = sum(r['N'] for r in sub) / len(sub)
        print(f'  {fam:18s} (avgN={avgN:5.1f}): {mips:6.3f} M iters/sec')
    all_sa = [r for r in rows if r['sa_t'] > 0]
    tot_mips = sum(r['sa_it'] for r in all_sa) / max(1e-6, sum(r['sa_t'] for r in all_sa)) / 1e6
    print(f'  OVERALL SA throughput: {tot_mips:6.3f} M iters/sec')

    print(f'{"op":>3s} | {"Trials":>10s} | {"Accepts":>9s} | {"Acc%":>6s} | {"Strict%":>7s} | {"GB_Hits":>7s} | {"TotGBGain":>10s}')
    for op in range(7):
        tr = sum(r['sa_tr'][op] for r in rows)
        ac = sum(r['sa_ac'][op] for r in rows)
        st = sum(r['sa_st'][op] for r in rows)
        gb = sum(r['sa_gb'][op] for r in rows)
        gg = sum(r['sa_gain'][op] for r in rows)
        ap = 100.0 * ac / max(1, tr)
        sp = 100.0 * st / max(1, tr)
        print(f'{op:3d} | {tr:10d} | {ac:9d} | {ap:5.2f}% | {sp:6.2f}% | {gb:7d} | {gg:10.4f}')

    print('\n--- SA 10-Decile Progress Curve ---')
    print(f'{"Dec":>3s} | {"Trials":>10s} | {"Accepts":>9s} | {"Acc%":>6s} | {"GB_Hits":>7s} | {"TotGBGain":>10s}')
    for d in range(10):
        tr = sum(r['sa_dec_tr'][d] for r in rows)
        ac = sum(r['sa_dec_ac'][d] for r in rows)
        gb = sum(r['sa_dec_gb'][d] for r in rows)
        gg = sum(r['sa_dec_gain'][d] for r in rows)
        ap = 100.0 * ac / max(1, tr)
        print(f'{d:3d} | {tr:10d} | {ac:9d} | {ap:5.2f}% | {gb:7d} | {gg:10.4f}')

    print('\n--- Per-Family SA 10-Decile Acc% & Gain ---')
    for fam in fams:
        rs = [r for r in rows if r['family'] == fam]
        accs = [100.0 * sum(r['sa_dec_ac'][d] for r in rs) / max(1, sum(r['sa_dec_tr'][d] for r in rs)) for d in range(10)]
        gns = [sum(r['sa_dec_gain'][d] for r in rs) for d in range(10)]
        print(f'{fam:18s} Acc%: ' + ' '.join(f'{a:4.1f}' for a in accs))
        print(f'{"":18s} Gain: ' + ' '.join(f'{g:4.2f}' for g in gns))

    print('\n--- Local Search Steps 1..7 ---')
    print(f'{"Step":4s} | {"TotSec":>7s} | {"ImpMoves":>9s} | {"StGain":>10s} | {"GBGain":>10s}')
    for s in range(7):
        tt = sum(r['ls_t'][s] for r in rows)
        mv = sum(r['ls_mv'][s] for r in rows)
        sg = sum(r['ls_st_g'][s] for r in rows)
        gg = sum(r['ls_gb_g'][s] for r in rows)
        print(f'{s+1:4d} | {tt:7.3f} | {mv:9d} | {sg:10.4f} | {gg:10.4f}')

    print('\n--- High-Level Module Calls & ROI ---')
    print(f'{"Module":16s} | {"Calls":>6s} | {"TotSec":>7s} | {"StImp":>5s} | {"GBImp":>5s} | {"StGain":>9s} | {"GBGain":>9s}')
    for i, nm in enumerate(MOD_NAMES):
        c = sum(r['m_calls'][i] for r in rows)
        tt = sum(r['m_t'][i] for r in rows)
        si = sum(r['m_st_imp'][i] for r in rows)
        gi = sum(r['m_gb_imp'][i] for r in rows)
        sg = sum(r['m_st_g'][i] for r in rows)
        gg = sum(r['m_gb_g'][i] for r in rows)
        print(f'{nm:16s} | {c:6d} | {tt:7.3f} | {si:5d} | {gi:5d} | {sg:9.4f} | {gg:9.4f}')

    spans = count_module_lines(src_path)
    print(f'\n--- {os.path.basename(src_path)} Approximate Line Spans ---')
    for k, v in sorted(spans.items(), key=lambda kv: -kv[1]):
        print(f'  {k:20s}: {v:4d} lines')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--build-only', action='store_true')
    ap.add_argument('--run', action='store_true')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--src', default='clean_ref.cpp')
    ap.add_argument('--out', default='profile_p2_30.json')
    args = ap.parse_args()
    src_path = resolve_scratch(args.src)
    out_path = resolve_scratch(args.out)
    if args.build_only:
        build_prof_cpp(src_path)
    elif args.run:
        summarize(args.workers, src_path, out_path)
    else:
        print('Use --build-only then compile prof_solver.cpp, then --run')


if __name__ == '__main__':
    main()
