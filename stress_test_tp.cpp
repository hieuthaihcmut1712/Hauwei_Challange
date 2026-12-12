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
  b_ok = false; b_ts = -1.0; b_ls = -1e100;
  learned_gam = 1.0; cand_lastG = -1.0; cand_lastGam = -1.0; cand_hash = 0;
  ep.clear(); raw_edges.clear();
  for (int i = 0; i < MAXN; ++i) {
    succ[i].clear(); pred[i].clear(); anc_mask[i].clear(); desc_mask[i].clear();
  }
}

static void naive_eval(const int* p, ll& g, ll& e, ll& c) {
  ll T = L0; c = 0; g = 0; e = 0;
  for (int k = 0; k < N; ++k) {
    int u = p[k]; c += P[u] * T + Pout[u] * O[u]; T += O[u];
    if (k + 1 < N) { g += S[u][p[k + 1]]; e += R[u][p[k + 1]]; }
  }
}

static void verify_st(const State& st) {
  assert(check_perm(st.pi));
  State ref; ref.init(st.pi);
  assert(st.G == ref.G && st.E == ref.E && st.C == ref.C);
  for (int i = 0; i < N; ++i) assert(st.pos[i] == ref.pos[i]);
  for (int k = 0; k <= N; ++k) {
    assert(st.pO[k] == ref.pO[k] && st.pP[k] == ref.pP[k] &&
           st.hL[k] == ref.hL[k] && st.hR[k] == ref.hR[k]);
  }
}

int main() {
  mt19937_64 gen(987654321ULL);
  uint64_t tested = 0, ok_cnt = 0, bad_cnt = 0, commits = 0;
  int seg[MAXN], tmp_pi[MAXN];
  for (int inst = 0; inst < 200; ++inst) {
    reset_globals();
    r_init(gen());
    N = 6 + (int)(gen() % 25);
    L0 = (ll)(gen() % 300 + 20);
    vector<int> base(N); iota(base.begin(), base.end(), 0);
    shuffle(base.begin(), base.end(), gen);
    zG = 0; C0 = 0;
    for (int i = 0; i < N; ++i) {
      Qi[i] = (int)(gen() % 45000 + 500);
      O[i] = (gen() % 20 == 0) ? 0 : (ll)(gen() % 100 + 5);
      P[i] = (gen() % 20 == 0) ? 0 : (ll)(gen() % 30 + 1);
      Pout[i] = (ll)(gen() % 20);
      zG += Qi[i]; C0 += P[i] * L0 + Pout[i] * O[i];
    }
    for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) {
      S[i][j] = (i == j) ? 0 : (int)(gen() % 100000);
      R[i][j] = (i == j) ? 0 : (int)(gen() % 40000);
    }
    int m = (inst < 30) ? 0 : (int)(gen() % (2 * N));
    vector<pair<int, int>> pairs;
    for (int a = 0; a < N; ++a) for (int b = a + 1; b < N; ++b) pairs.push_back({base[a], base[b]});
    shuffle(pairs.begin(), pairs.end(), gen);
    M = min((int)pairs.size(), m);
    for (int i = 0; i < M; ++i) raw_edges.push_back(pairs[i]);
    bool use_int = (inst % 2 == 1);
    for (int k = 0; k < N; ++k) {
      int u = base[k];
      if (use_int) {
        origL[u] = max(0, k - (int)(gen() % max(2, N / 2)));
        origR[u] = min(N - 1, k + (int)(gen() % max(2, N / 2)));
      } else { origL[u] = 0; origR[u] = N - 1; }
    }
    B = 1000000000000LL; invB = 1.0 / (db)B;
    start_tp = chrono::steady_clock::now();
    preprocess();
    State st; st.init(base.data()); verify_st(st);
    for (int it = 0; it < 1600; ++it) {
      int aP = (int)(gen() % N), bP = (int)(gen() % N);
      ll dg = 0, de = 0, dc = 0;
      bool ok = st.try_topo_pair(aP, bP, seg, dg, de, dc);
      tested++;
      if (ok) {
        ok_cnt++;
        int lo = min(aP, bP), hi = max(aP, bP), len = hi - lo + 1;
        memcpy(tmp_pi, st.pi, sizeof(int) * N);
        memcpy(tmp_pi + lo, seg, sizeof(int) * len);
        if (!check_perm(tmp_pi)) {
          cerr << "FAIL check_perm try_topo_pair inst=" << inst << " aP=" << aP << " bP=" << bP << "\n";
          return 1;
        }
        ll ng, ne, nc; naive_eval(tmp_pi, ng, ne, nc);
        if (st.G + dg != ng || st.E + de != ne || st.C + dc != nc) {
          cerr << "DELTA MISMATCH try_topo_pair inst=" << inst << " dg=" << dg << "/" << (ng - st.G)
               << " dc=" << dc << "/" << (nc - st.C) << "\n";
          return 1;
        }
        if ((gen() % 5) == 0) {
          memcpy(st.pi + lo, seg, sizeof(int) * len);
          st.upd(lo, hi, dg, de, dc);
          commits++;
          verify_st(st);
        }
      } else bad_cnt++;
    }
  }
  cout << "stress_test_tp PASSED: tested=" << tested << " ok=" << ok_cnt
       << " bad=" << bad_cnt << " commits=" << commits << "\n";
  assert(ok_cnt > 10000 && bad_cnt > 10000);
  return 0;
}
