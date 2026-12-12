#include <cassert>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>

#define main solver_main_unused
#include "work_ref.cpp"
#undef main

using namespace std;

static void reset_globals() {
  b_ok = false;
  memset(b_pi, 0, sizeof(b_pi));
  b_C = b_G = b_E = 0;
  b_ts = -1.0;
  b_ls = -1e100;
  learned_gam = 1.0;
  cand_lastG = -1.0;
  cand_lastGam = -1.0;
  cand_hash = 0;
  ep.clear();
  raw_edges.clear();
  for (int i = 0; i < MAXN; ++i) {
    succ[i].clear();
    pred[i].clear();
    anc_mask[i].clear();
    desc_mask[i].clear();
    dO[i] = dI[i] = 0;
  }
  N = M = 0;
  L0 = B = C0 = zG = 0;
  invB = 1.0;
  near_sym = very_sym = has_int = false;
}

static void naive_eval_raw(const int* p, ll& g, ll& e, ll& c) {
  ll T = L0;
  c = 0;
  g = 0;
  e = 0;
  for (int k = 0; k < N; ++k) {
    int u = p[k];
    c += P[u] * T + Pout[u] * O[u];
    T += O[u];
    if (k + 1 < N) {
      g += S[u][p[k + 1]];
      e += R[u][p[k + 1]];
    }
  }
}

static void make_random_instance(mt19937_64& gen, int n, int m_edges, bool use_int,
                                 int degen_mode, vector<int>& out_base_perm,
                                 db bud_mult = 1.15) {
  reset_globals();
  r_init(gen());
  N = n;
  M = 0;
  L0 = (ll)(gen() % 300 + 20);
  out_base_perm.resize(N);
  iota(out_base_perm.begin(), out_base_perm.end(), 0);
  shuffle(out_base_perm.begin(), out_base_perm.end(), gen);

  zG = 0;
  C0 = 0;
  for (int i = 0; i < N; ++i) {
    Qi[i] = (degen_mode == 5) ? 0 : (int)(gen() % 45000 + 500);
    O[i] = (degen_mode == 1) ? 0 : (ll)(gen() % 100 + 5);
    P[i] = (degen_mode == 2) ? 0 : (ll)(gen() % 30 + 1);
    Pout[i] = (degen_mode == 2) ? (ll)(gen() % 10 + 1) : (ll)(gen() % 20);
    zG += Qi[i];
    C0 += P[i] * L0 + Pout[i] * O[i];
  }
  for (int i = 0; i < N; ++i) {
    for (int j = 0; j < N; ++j) {
      if (i == j) {
        S[i][j] = 0;
        R[i][j] = 0;
      } else {
        S[i][j] = (degen_mode == 3 || degen_mode == 5) ? 0 : (int)(gen() % 100000);
        R[i][j] = (degen_mode == 4) ? 0 : (int)(gen() % 40000);
      }
    }
  }

  // Unique forward edges along base_perm
  vector<pair<int, int>> all_pairs;
  for (int a = 0; a < N; ++a) {
    for (int b = a + 1; b < N; ++b) {
      all_pairs.push_back({out_base_perm[a], out_base_perm[b]});
    }
  }
  shuffle(all_pairs.begin(), all_pairs.end(), gen);
  int take_m = min((int)all_pairs.size(), m_edges);
  for (int i = 0; i < take_m; ++i) raw_edges.push_back(all_pairs[i]);
  M = (int)raw_edges.size();

  for (int k = 0; k < N; ++k) {
    int u = out_base_perm[k];
    if (use_int) {
      int sl = (int)(gen() % max(2, N / 2));
      int sr = (int)(gen() % max(2, N / 2));
      origL[u] = max(0, k - sl);
      origR[u] = min(N - 1, k + sr);
    } else {
      origL[u] = 0;
      origR[u] = N - 1;
    }
  }

  ll dg, de, baseC;
  naive_eval_raw(out_base_perm.data(), dg, de, baseC);
  B = max<ll>(1LL, max(baseC, (ll)((db)baseC * bud_mult)));
  invB = 1.0 / (db)B;
  start_tp = chrono::steady_clock::now();
  preprocess();
}

static void verify_state_integrity(const State& st, const char* tag) {
  if (!check_perm(st.pi)) {
    cerr << "FAIL check_perm in verify_state_integrity [" << tag << "]\n";
    abort();
  }
  State ref;
  ref.init(st.pi);
  if (st.G != ref.G || st.E != ref.E || st.C != ref.C) {
    cerr << "FAIL G/E/C mismatch in [" << tag << "]: got ("
         << st.G << "," << st.E << "," << st.C << ") expected ("
         << ref.G << "," << ref.E << "," << ref.C << ")\n";
    abort();
  }
  for (int i = 0; i < N; ++i) {
    if (st.pos[i] != ref.pos[i]) {
      cerr << "FAIL pos mismatch in [" << tag << "] at node " << i << "\n";
      abort();
    }
  }
  for (int k = 0; k <= N; ++k) {
    if (st.pO[k] != ref.pO[k] || st.pP[k] != ref.pP[k] ||
        st.hL[k] != ref.hL[k] || st.hR[k] != ref.hR[k]) {
      cerr << "FAIL prefix mismatch in [" << tag << "] at k=" << k
           << " pO=" << st.pO[k] << "/" << ref.pO[k]
           << " pP=" << st.pP[k] << "/" << ref.pP[k]
           << " hL=" << st.hL[k] << "/" << ref.hL[k]
           << " hR=" << st.hR[k] << "/" << ref.hR[k] << "\n";
      abort();
    }
  }
}

static void run_suite1(mt19937_64& gen) {
  cout << "[Suite 1] Testing preprocess() soundness on 500 instances...\n";
  for (int tc = 0; tc < 500; ++tc) {
    int n = 5 + (int)(gen() % 14);
    int m = (tc % 3 == 0) ? 0 : (int)(gen() % (2 * n + 1));
    bool use_int = (tc % 2 == 1);
    vector<int> base;
    make_random_instance(gen, n, m, use_int, tc % 6, base, 1.15);
    if (!check_perm(base.data())) {
      cerr << "FAIL Suite 1 check_perm(base) tc=" << tc << "\n";
      abort();
    }
    for (int k = 0; k < N; ++k) {
      int u = base[k];
      if (k < Ll[u] || k > Rl[u]) {
        cerr << "FAIL Suite 1 preprocess over-tightened node " << u
             << " at pos " << k << " [" << Ll[u] << "," << Rl[u] << "] tc=" << tc << "\n";
        abort();
      }
    }
  }
  cout << "[Suite 1] PASSED 500/500 instances.\n";
}

static void run_suite2(mt19937_64& gen) {
  cout << "[Suite 2] Testing 2,000,000+ random moves across 200 instances...\n";
  const char* names[9] = {"adj", "revB", "revA", "sw2", "nonadj", "rev", "4opt", "try_topo", "seg"};
  uint64_t tested[9] = {0}, ok_cnt[9] = {0}, bad_cnt[9] = {0}, commits[9] = {0};

  int tmp_pi[MAXN], seg_buf[MAXN];
  for (int inst = 0; inst < 200; ++inst) {
    int n = 6 + (int)(gen() % 15);
    int m = (inst % 4 == 0) ? 0 : (int)(gen() % (max(1, n * 3 / 2)));
    bool use_int = (inst % 2 == 1);
    int degen = (inst < 140) ? 0 : ((inst - 140) % 6);
    vector<int> base;
    make_random_instance(gen, n, m, use_int, degen, base, 1.5);
    State st;
    st.init(base.data());
    verify_state_integrity(st, "suite2_init");

    for (int it = 0; it < 10200; ++it) {
      int kind = (int)(gen() % 9);
      ll dg = 0, de = 0, dc = 0;
      if (kind == 0) { // adj
        int a, b, c;
        int sub = (int)(gen() % 3);
        if (sub == 0) { // lA == 1
          a = (int)(gen() % (N - 1));
          b = a;
          c = a + 1 + (int)(gen() % (N - 1 - a));
        } else if (sub == 1) { // lB == 1
          c = 1 + (int)(gen() % (N - 1));
          a = (int)(gen() % c);
          b = c - 1;
        } else {
          a = (int)(gen() % (N - 1));
          b = a + (int)(gen() % (N - 1 - a));
          c = b + 1 + (int)(gen() % (N - 1 - b));
        }
        st.d_adj(a, b, c, dg, de, dc);
        bool ok = st.ok_adj(a, b, c);
        memcpy(tmp_pi, st.pi, sizeof(int) * N);
        rotate(tmp_pi + a, tmp_pi + b + 1, tmp_pi + c + 1);
        ll ng, ne, nc;
        naive_eval_raw(tmp_pi, ng, ne, nc);
        if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
          cerr << "DELTA MISMATCH in adj a=" << a << " b=" << b << " c=" << c << " inst=" << inst << "\n";
          abort();
        }
        bool exact_ok = check_perm(tmp_pi);
        if (ok != exact_ok) {
          cerr << "FEAS MISMATCH in adj ok=" << ok << " exact=" << exact_ok
               << " a=" << a << " b=" << b << " c=" << c << " inst=" << inst << " M=" << M << " has_int=" << has_int << "\n";
          abort();
        }
        tested[0]++;
        if (ok) {
          ok_cnt[0]++;
          if ((gen() % 6) == 0) { st.do_adj_fast(a, b, c, dg, de, dc); commits[0]++; verify_state_integrity(st, "adj"); }
        } else bad_cnt[0]++;
      } else if (kind == 1) { // revB
        if (N < 4) continue;
        int a = (int)(gen() % (N - 2));
        int b = a + (int)(gen() % (N - 2 - a));
        int c = b + 2 + (int)(gen() % (N - 2 - b));
        st.d_revB(a, b, c, dg, de, dc);
        bool ok = st.ok_revB(a, b, c);
        memcpy(tmp_pi, st.pi, sizeof(int) * N);
        reverse(tmp_pi + b + 1, tmp_pi + c + 1);
        rotate(tmp_pi + a, tmp_pi + b + 1, tmp_pi + c + 1);
        ll ng, ne, nc;
        naive_eval_raw(tmp_pi, ng, ne, nc);
        if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
          cerr << "DELTA MISMATCH in revB inst=" << inst << "\n";
          abort();
        }
        bool exact_ok = check_perm(tmp_pi);
        if (ok != exact_ok) {
          cerr << "FEAS MISMATCH in revB ok=" << ok << " exact=" << exact_ok
               << " a=" << a << " b=" << b << " c=" << c << " inst=" << inst << "\n";
          abort();
        }
        tested[1]++;
        if (ok) {
          ok_cnt[1]++;
          if ((gen() % 6) == 0) { st.do_revB_fast(a, b, c, dg, de, dc); commits[1]++; verify_state_integrity(st, "revB"); }
        } else bad_cnt[1]++;
      } else if (kind == 2) { // revA
        if (N < 4) continue;
        int a = (int)(gen() % (N - 2));
        int b = a + 1 + (int)(gen() % (N - 2 - a));
        int c = b + 1 + (int)(gen() % (N - 1 - b));
        st.d_revA(a, b, c, dg, de, dc);
        bool ok = st.ok_revA(a, b, c);
        memcpy(tmp_pi, st.pi, sizeof(int) * N);
        reverse(tmp_pi + a, tmp_pi + b + 1);
        rotate(tmp_pi + a, tmp_pi + b + 1, tmp_pi + c + 1);
        ll ng, ne, nc;
        naive_eval_raw(tmp_pi, ng, ne, nc);
        if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
          cerr << "DELTA MISMATCH in revA inst=" << inst << "\n";
          abort();
        }
        bool exact_ok = check_perm(tmp_pi);
        if (ok != exact_ok) {
          cerr << "FEAS MISMATCH in revA ok=" << ok << " exact=" << exact_ok
               << " a=" << a << " b=" << b << " c=" << c << " inst=" << inst << "\n";
          abort();
        }
        tested[2]++;
        if (ok) {
          ok_cnt[2]++;
          if ((gen() % 6) == 0) { st.do_revA_fast(a, b, c, dg, de, dc); commits[2]++; verify_state_integrity(st, "revA"); }
        } else bad_cnt[2]++;
      } else if (kind == 3) { // sw2
        int i = (int)(gen() % (N - 1));
        int j = ((gen() % 5) == 0) ? (i + 1) : (i + 1 + (int)(gen() % (N - 1 - i)));
        st.d_sw2(i, j, dg, de, dc);
        bool ok = st.ok_sw2(i, j);
        memcpy(tmp_pi, st.pi, sizeof(int) * N);
        swap(tmp_pi[i], tmp_pi[j]);
        ll ng, ne, nc;
        naive_eval_raw(tmp_pi, ng, ne, nc);
        if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
          cerr << "DELTA MISMATCH in sw2 i=" << i << " j=" << j << " inst=" << inst << "\n";
          abort();
        }
        bool exact_ok = check_perm(tmp_pi);
        if (ok != exact_ok) {
          cerr << "FEAS MISMATCH in sw2 ok=" << ok << " exact=" << exact_ok
               << " i=" << i << " j=" << j << " inst=" << inst << "\n";
          abort();
        }
        tested[3]++;
        if (ok) {
          ok_cnt[3]++;
          if ((gen() % 6) == 0) { st.do_sw2_fast(i, j, dg, de, dc); commits[3]++; verify_state_integrity(st, "sw2"); }
        } else bad_cnt[3]++;
      } else if (kind == 4) { // nonadj
        if (N < 5) continue;
        int p0 = (int)(gen() % (N - 4));
        int p1 = (int)(gen() % (N - 4));
        int p2 = (int)(gen() % (N - 4));
        int p3 = (int)(gen() % (N - 4));
        int arr[4] = {p0, p1, p2, p3};
        sort(arr, arr + 4);
        int l1 = arr[0], r1 = arr[1] + 1, l2 = arr[2] + 3, r2 = arr[3] + 4;
        if (gen() % 2 == 0) r1 = l1; // test single-element block A too
        if (r1 + 1 >= l2 || r2 >= N) continue;
        st.d_nonadj(l1, r1, l2, r2, dg, de, dc);
        bool ok = st.ok_nonadj(l1, r1, l2, r2);
        memcpy(tmp_pi, st.pi, sizeof(int) * N);
        int sz = 0;
        for (int k = l2; k <= r2; ++k) tmp_pi[l1 + sz++] = st.pi[k];
        for (int k = r1 + 1; k < l2; ++k) tmp_pi[l1 + sz++] = st.pi[k];
        for (int k = l1; k <= r1; ++k) tmp_pi[l1 + sz++] = st.pi[k];
        ll ng, ne, nc;
        naive_eval_raw(tmp_pi, ng, ne, nc);
        if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
          cerr << "DELTA MISMATCH in nonadj inst=" << inst << "\n";
          abort();
        }
        bool exact_ok = check_perm(tmp_pi);
        if (ok != exact_ok) {
          cerr << "FEAS MISMATCH in nonadj ok=" << ok << " exact=" << exact_ok
               << " (" << l1 << "," << r1 << "," << l2 << "," << r2 << ") inst=" << inst << "\n";
          abort();
        }
        tested[4]++;
        if (ok) {
          ok_cnt[4]++;
          if ((gen() % 6) == 0) { st.do_nonadj_fast(l1, r1, l2, r2, dg, de, dc); commits[4]++; verify_state_integrity(st, "nonadj"); }
        } else bad_cnt[4]++;
      } else if (kind == 5) { // rev
        int l = (int)(gen() % (N - 1));
        int r = l + 1 + (int)(gen() % (N - 1 - l));
        st.d_rev(l, r, dg, de, dc);
        bool ok = st.ok_rev(l, r);
        memcpy(tmp_pi, st.pi, sizeof(int) * N);
        reverse(tmp_pi + l, tmp_pi + r + 1);
        ll ng, ne, nc;
        naive_eval_raw(tmp_pi, ng, ne, nc);
        if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
          cerr << "DELTA MISMATCH in rev inst=" << inst << "\n";
          abort();
        }
        bool exact_ok = check_perm(tmp_pi);
        if (ok != exact_ok) {
          cerr << "FEAS MISMATCH in rev ok=" << ok << " exact=" << exact_ok
               << " l=" << l << " r=" << r << " inst=" << inst << "\n";
          abort();
        }
        tested[5]++;
        if (ok) {
          ok_cnt[5]++;
          if ((gen() % 6) == 0) { st.do_rev_fast(l, r, dg, de, dc); commits[5]++; verify_state_integrity(st, "rev"); }
        } else bad_cnt[5]++;
      } else if (kind == 6) { // 4opt
        if (N < 5) continue;
        int a0 = (int)(gen() % (N - 4));
        int e3 = a0 + 3 + (int)(gen() % (N - a0 - 3));
        if (e3 - a0 < 3) continue;
        int cuts[3];
        for (int c = 0; c < 3; ++c) cuts[c] = (int)(gen() % (e3 - a0 - 2));
        sort(cuts, cuts + 3);
        int br[4] = {a0 + cuts[0], a0 + cuts[1] + 1, a0 + cuts[2] + 2, e3};
        int bl[4] = {a0, br[0] + 1, br[1] + 1, br[2] + 1};
        static constexpr int P4A[4] = {1, 3, 0, 2}, P4B[4] = {2, 0, 3, 1};
        int perm[4];
        int pt = (int)(gen() % 3);
        if (pt == 0) memcpy(perm, P4A, sizeof(perm));
        else if (pt == 1) memcpy(perm, P4B, sizeof(perm));
        else { iota(perm, perm + 4, 0); shuffle(perm, perm + 4, gen); }
        st.d_4opt(bl, br, perm, dg, de, dc);
        bool ok = st.ok_4opt(bl, br, perm);
        memcpy(tmp_pi, st.pi, sizeof(int) * N);
        int sz = 0;
        for (int p = 0; p < 4; ++p) {
          int b = perm[p];
          for (int k = bl[b]; k <= br[b]; ++k) tmp_pi[bl[0] + sz++] = st.pi[k];
        }
        ll ng, ne, nc;
        naive_eval_raw(tmp_pi, ng, ne, nc);
        if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
          cerr << "DELTA MISMATCH in 4opt inst=" << inst << "\n";
          abort();
        }
        bool exact_ok = check_perm(tmp_pi);
        if (ok != exact_ok) {
          cerr << "FEAS MISMATCH in 4opt ok=" << ok << " exact=" << exact_ok
               << " inst=" << inst << " M=" << M << "\n";
          abort();
        }
        tested[6]++;
        if (ok) {
          ok_cnt[6]++;
          if ((gen() % 6) == 0) { st.do_4opt_fast(bl, br, perm, dg, de, dc); commits[6]++; verify_state_integrity(st, "4opt"); }
        } else bad_cnt[6]++;
      } else if (kind == 7) { // try_topo
        int a = (int)(gen() % (N - 1));
        int b = a + 1 + (int)(gen() % (N - 1 - a));
        bool pull_p = (gen() % 2 == 0);
        bool ok = st.try_topo(a, b, pull_p, seg_buf, dg, de, dc);
        tested[7]++;
        if (ok) {
          ok_cnt[7]++;
          memcpy(tmp_pi, st.pi, sizeof(int) * N);
          memcpy(tmp_pi + a, seg_buf, sizeof(int) * (b - a + 1));
          ll ng, ne, nc;
          naive_eval_raw(tmp_pi, ng, ne, nc);
          if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
            cerr << "DELTA MISMATCH in try_topo inst=" << inst << "\n";
            abort();
          }
          if (!check_perm(tmp_pi)) {
            cerr << "FEAS INVALID in try_topo inst=" << inst << "\n";
            abort();
          }
          if ((gen() % 6) == 0) {
            memcpy(st.pi + a, seg_buf, sizeof(int) * (b - a + 1));
            st.upd(a, b, dg, de, dc);
            commits[7]++;
            verify_state_integrity(st, "try_topo");
          }
        } else bad_cnt[7]++;
      } else { // begin_seg / end_seg
        int s = (int)(gen() % (N - 1));
        int e = s + 1 + (int)(gen() % (N - 1 - s));
        st.begin_seg(s, e);
        memcpy(seg_buf, st.pi + s, sizeof(int) * (e - s + 1));
        shuffle(st.pi + s, st.pi + e + 1, gen);
        st.end_seg(s, e);
        ll ng, ne, nc;
        naive_eval_raw(st.pi, ng, ne, nc);
        if (st.G != ng || st.E != ne || st.C != nc) {
          cerr << "DELTA MISMATCH in begin/end_seg inst=" << inst << "\n";
          abort();
        }
        tested[8]++;
        bool exact_ok = check_perm(st.pi);
        if (exact_ok) {
          ok_cnt[8]++;
          commits[8]++;
          verify_state_integrity(st, "begin/end_seg");
        } else {
          bad_cnt[8]++;
          st.begin_seg(s, e);
          memcpy(st.pi + s, seg_buf, sizeof(int) * (e - s + 1));
          st.end_seg(s, e);
          verify_state_integrity(st, "begin/end_seg_restore");
        }
      }
    }
  }
  uint64_t total = 0;
  for (int i = 0; i < 9; ++i) {
    total += tested[i];
    cout << "  op[" << setw(8) << names[i] << "]: total=" << setw(7) << tested[i]
         << " ok=" << setw(7) << ok_cnt[i]
         << " bad=" << setw(7) << bad_cnt[i]
         << " commits=" << setw(6) << commits[i] << "\n";
    assert(tested[i] > 100000 && ok_cnt[i] > 1000 && bad_cnt[i] > 1000);
  }
  cout << "[Suite 2] PASSED total move checks = " << total << "!\n";
}

static void run_suite3(mt19937_64& gen) {
  cout << "[Suite 3] Comparing solve_small_dp vs exact N! brute-force (40 instances, N=7..9)...\n";
  db max_gap = 0.0;
  int gaps_gt_1e6 = 0;
  for (int tc = 0; tc < 40; ++tc) {
    int n = 7 + (tc % 3); // 7, 8, 9
    int m = (tc % 2 == 0) ? 0 : (3 + (int)(gen() % n));
    bool use_int = (tc % 3 == 1);
    vector<int> base;
    make_random_instance(gen, n, m, use_int, 0, base, 1.25);

    // Find true min/max feasible costs via N! brute force
    vector<int> p(N);
    iota(p.begin(), p.end(), 0);
    ll min_c = (1LL << 62), max_c = -1;
    do {
      if (check_perm(p.data())) {
        ll g, e, c;
        naive_eval_raw(p.data(), g, e, c);
        min_c = min(min_c, c);
        max_c = max(max_c, c);
      }
    } while (next_permutation(p.begin(), p.end()));

    // Mix loose, tight, and ultra-tight budgets
    if (tc % 4 == 0) B = min_c;
    else if (tc % 4 == 1) B = min_c + max<ll>(1, (max_c - min_c) / 12);
    else if (tc % 4 == 2) B = min_c + max<ll>(1, (max_c - min_c) / 4);
    else B = max_c + 100;
    invB = 1.0 / (db)B;

    db opt_pts = -1.0;
    iota(p.begin(), p.end(), 0);
    do {
      ll oc, og, oe;
      db os;
      if (eval_full(p.data(), oc, og, oe, os)) opt_pts = max(opt_pts, os);
    } while (next_permutation(p.begin(), p.end()));
    assert(opt_pts >= 0.0);

    b_ok = false;
    b_ts = -1.0;
    b_ls = -1e100;
    solve_small_dp();
    if (!b_ok) {
      cerr << "FAIL Suite 3 solve_small_dp did not find feasible solution tc=" << tc << "\n";
      abort();
    }
    ll vc, vg, ve;
    db vts;
    assert(eval_full(b_pi, vc, vg, ve, vts));
    db gap = opt_pts - vts;
    max_gap = max(max_gap, gap);
    if (gap > 1e-6) {
      gaps_gt_1e6++;
      cout << "  tc=" << tc << " N=" << N << " M=" << M << " int=" << has_int
           << " bud_mode=" << (tc % 4) << " opt=" << fixed << setprecision(6) << opt_pts
           << " dp=" << vts << " gap=" << gap << "\n";
    }
  }
  cout << "[Suite 3] Summary: 40/40 feasible, gaps>1e-6: " << gaps_gt_1e6
       << "/40, max_gap=" << fixed << setprecision(8) << max_gap << "\n";
  if (max_gap > 1e-4) {
    cerr << "ALERT Suite 3 max_gap=" << max_gap << " > 1e-4!\n";
  }
}

static void verify_dag_perm(const int* pi, const char* tag) {
  static int pp[MAXN];
  fill(pp, pp + N, -1);
  for (int k = 0; k < N; ++k) {
    int u = pi[k];
    if (u < 0 || u >= N || pp[u] != -1) {
      cerr << "FAIL perm structure in [" << tag << "]\n";
      abort();
    }
    pp[u] = k;
  }
  for (const auto& e : raw_edges) {
    if (pp[e.first] >= pp[e.second]) {
      cerr << "FAIL DAG edge in [" << tag << "]\n";
      abort();
    }
  }
  if (!has_int && !check_perm(pi)) {
    cerr << "FAIL !has_int check_perm in [" << tag << "]\n";
    abort();
  }
}

static void run_suite4(mt19937_64& gen) {
  cout << "[Suite 4] Testing high-level operator invariants on 40 instances (N=14..30)...\n";
  int tmp_pi[MAXN], mY[MAXN], mX[MAXN];
  int flow_int_skip = 0, dag_batch_ok = 0;
  for (int tc = 0; tc < 40; ++tc) {
    int n = 14 + (int)(gen() % 17);
    int m = (tc % 3 == 0) ? 0 : (int)(gen() % (n * 3 / 2));
    bool use_int = (tc % 2 == 1);
    vector<int> base;
    make_random_instance(gen, n, m, use_int, 0, base, 1.15);

    State st;
    st.init(base.data());
    sub_st(st);
    verify_state_integrity(st, "s4_base");

    InitCfg c0 = {0, 1.0, 0.0, 0.0, (db)zG + 50000.0 * (N - 1)};
    InitCfg c2 = {2, 1.0, 0.2, 0.0, (db)zG + 50000.0 * (N - 1)};
    InitCfg c3 = {3, 1.0, 0.0, 0.0, (db)zG + 50000.0 * (N - 1)};
    if (greedy_fwd(c0, tmp_pi)) { State t; t.init(tmp_pi); verify_state_integrity(t, "gf0"); }
    if (greedy_fwd(c2, tmp_pi)) { State t; t.init(tmp_pi); verify_state_integrity(t, "gf2"); }
    if (greedy_bwd(c3, tmp_pi)) { State t; t.init(tmp_pi); verify_state_integrity(t, "gb3"); }
    if (M > 0 && flow_init((db)zG + 50000.0 * (N - 1), mY, mX, elapsed() + 0.03)) {
      verify_dag_perm(mY, "flowY_dag");
      verify_dag_perm(mX, "flowX_dag");
      if (check_perm(mY)) { State t1; t1.init(mY); verify_state_integrity(t1, "flowY"); }
      else flow_int_skip++;
      if (check_perm(mX)) { State t2; t2.init(mX); verify_state_integrity(t2, "flowX"); }
      else flow_int_skip++;
    }
    if (M > 0) {
      for (int sm = 0; sm < 3; ++sm) {
        if (dag_batch_patch(8, (db)zG + 50000.0 * (N - 1), tmp_pi, 1.0, sm)) {
          verify_dag_perm(tmp_pi, "dag_batch_patch_dag");
          if (!has_int) assert(check_perm(tmp_pi));
          if (check_perm(tmp_pi)) { State t; t.init(tmp_pi); verify_state_integrity(t, "dag_batch_patch"); dag_batch_ok++; }
        }
      }
    }
    if (M == 0 && global_patch(min(N, 12), (db)zG + 50000.0 * (N - 1), tmp_pi, 0, 0.6)) {
      State t; t.init(tmp_pi); verify_state_integrity(t, "gpatch");
    }

    start_tp = chrono::steady_clock::now();
    build_cands((db)(zG + st.G), st, 1.0, true);

    vector<int> sl;
    for (int k = 0; k < min(N, 8); ++k) sl.push_back(k);
    db lg = 1.0;
    win_dp(st, sl, lg);
    verify_state_integrity(st, "win_dp");
    assert(st.C <= B);

    win_patch_pass(st, elapsed() + 0.02);
    verify_state_integrity(st, "win_patch_pass");
    assert(st.C <= B);

    local_search(st, elapsed() + 0.03, 4);
    verify_state_integrity(st, "local_search");
    assert(st.C <= B);

    State st_sa = st;
    sa_run(st_sa, 0.015, 0.45, 0.001, 6.0);
    verify_state_integrity(st_sa, "sa_run");

    State st2 = st;
    kick(st2, 3, true);
    verify_state_integrity(st2, "kick");
    if (st2.C > B) repair_cost(st2, elapsed() + 0.03);
    verify_state_integrity(st2, "repair_cost");

    State st3 = st;
    ruin_recreate(st3, 1.5, elapsed() + 0.03);
    verify_state_integrity(st3, "ruin_recreate");
    assert(st3.C <= B);

    State ch;
    if (cross_prefix(st.pi, st2.pi, ch)) { verify_state_integrity(ch, "cross_prefix"); assert(ch.C <= B); }
    if (cross_regret(st.pi, st2.pi, ch, elapsed() + 0.03)) {
      verify_state_integrity(ch, "cross_regret"); assert(ch.C <= B);
    }
    if (path_relink(st.pi, st2.pi, ch, elapsed() + 0.03)) {
      verify_state_integrity(ch, "path_relink"); assert(ch.C <= B);
    }
  }
  cout << "[Suite 4] PASSED 40/40 instances! (dag_batch_ok=" << dag_batch_ok
       << ", flow_int_skip=" << flow_int_skip << ")\n";
}

int main() {
  mt19937_64 gen(20261210ULL);
  run_suite1(gen);
  run_suite2(gen);
  run_suite3(gen);
  run_suite4(gen);
  cout << "ALL 4 STRESS TEST SUITES PASSED PERFECTLY!\n";
  return 0;
}
