#pragma GCC optimize("O3,unroll-loops")
#ifdef _WIN32
#define NOMINMAX
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <ctime>
#endif

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <utility>
#include <vector>

using namespace std;
using ll = long long;
using db = double;

struct FastScanner {
  static constexpr size_t BUF_SZ = 1 << 20;
  char buf[BUF_SZ];
  size_t ix_ = 0, sz_ = 0;
  int nch_() {
    if (ix_ >= sz_) {
      sz_ = fread(buf, 1, BUF_SZ, stdin);
      ix_ = 0;
      if (!sz_) return EOF;
    }
    return (unsigned char)buf[ix_++];
  }
  ll read_ll() {
    int c = nch_();
    while (c <= ' ') { if (c == EOF) return 0; c = nch_(); }
    bool neg = (c == '-');
    if (neg) c = nch_();
    ll v = 0;
    while (c >= '0' && c <= '9') { v = v * 10 + (c - '0'); c = nch_(); }
    return neg ? -v : v;
  }
  int read_sc3() {
    int c = nch_();
    while (c <= ' ') { if (c == EOF) return 0; c = nch_(); }
    bool neg = (c == '-');
    if (neg || c == '+') c = nch_();
    db v = 0.0;
    while (c >= '0' && c <= '9') { v = v * 10.0 + (c - '0'); c = nch_(); }
    if (c == '.') {
      c = nch_(); db p10 = 0.1;
      while (c >= '0' && c <= '9') { v += (c - '0') * p10; p10 *= 0.1; c = nch_(); }
    }
    if (c == 'e' || c == 'E') {
      c = nch_(); bool en = (c == '-'); if (en || c == '+') c = nch_();
      int ex = 0; while (c >= '0' && c <= '9') { ex = ex * 10 + (c - '0'); c = nch_(); }
      v *= pow(10.0, en ? -ex : ex);
    }
    if (neg) v = -v;
    return (int)llround(v * 1000.0);
  }
};

uint64_t rng_s[4];
void r_init(uint64_t sd) {
  for (int i = 0; i < 4; ++i) {
    sd += 0x9e3779b97f4a7c15ULL; uint64_t z = sd;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    rng_s[i] = z ^ (z >> 31);
  }
}
inline uint64_t r_nx() {
  const uint64_t r = rng_s[0] + rng_s[3], t = rng_s[1] << 17;
  rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1]; rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
  rng_s[2] ^= t; rng_s[3] = (rng_s[3] << 45) | (rng_s[3] >> 19);
  return r;
}
inline int r_ni(int b) { return b <= 1 ? 0 : (int)(((uint64_t)(uint32_t)r_nx() * (uint32_t)b) >> 32); }
inline int r_nr(int lo, int hi) { return hi <= lo ? lo : lo + r_ni(hi - lo + 1); }
inline db r_nd() { return (db)(r_nx() >> 11) * (1.0 / 9007199254740992.0); }

struct BitSet512 {
  uint64_t w_[8] = {0, 0, 0, 0, 0, 0, 0, 0};
  void clear() { memset(w_, 0, sizeof(w_)); }
  void set(int i) { w_[i >> 6] |= (1ULL << (i & 63)); }
  bool test(int i) const { return (w_[i >> 6] >> (i & 63)) & 1ULL; }
  void merge_or(const BitSet512& o) { for (int i = 0; i < 8; ++i) w_[i] |= o.w_[i]; }
  bool intersects(const BitSet512& o) const {
    for (int i = 0; i < 8; ++i) if (w_[i] & o.w_[i]) return true;
    return false;
  }
  template <typename F>
  void for_each_bit(F&& fn) const {
    for (int b = 0; b < 8; ++b) {
      uint64_t x = w_[b];
      while (x) { fn((b << 6) | __builtin_ctzll(x)); x &= x - 1; }
    }
  }
};

constexpr int MAXN = 505;
constexpr int CAND = 32;

int N, M;
ll L0, B, C0, zG;
db invB;
int Qi[MAXN];
ll O[MAXN], P[MAXN], Pout[MAXN];
int S[MAXN][MAXN];
int R[MAXN][MAXN];
struct EdgeSR { int s, r; };
EdgeSR ESR[MAXN][MAXN];
int origL[MAXN], origR[MAXN], Ll[MAXN], Rl[MAXN];
vector<pair<int, int>> raw_edges;
vector<int> succ[MAXN], pred[MAXN];
int succ_off[MAXN + 1], pred_off[MAXN + 1];
vector<int> succ_adj, pred_adj;
BitSet512 anc_mask[MAXN], desc_mask[MAXN];
int topo_ord[MAXN], sm_ord[MAXN], sm_rk[MAXN];
ll prefO_sm[MAXN], prefP_sm[MAXN];

int cO[MAXN][CAND], dO[MAXN], cI[MAXN][CAND], dI[MAXN];
db cand_lastG = -1.0, cand_lastGam = -1.0;
uint64_t cand_hash = 0;

bool near_sym = false, very_sym = false, has_int = false;
db learned_gam = 1.0;

chrono::steady_clock::time_point start_tp;

db cpu_time() {
#ifdef _WIN32
  FILETIME fc, fe, fk, fu;
  if (GetProcessTimes(GetCurrentProcess(), &fc, &fe, &fk, &fu)) {
    uint64_t k = ((uint64_t)fk.dwHighDateTime << 32) | fk.dwLowDateTime;
    uint64_t u = ((uint64_t)fu.dwHighDateTime << 32) | fu.dwLowDateTime;
    return (db)(k + u) * 1e-7;
  }
  return chrono::duration<db>(chrono::steady_clock::now() - start_tp).count();
#else
  struct timespec ts;
  if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts) == 0)
    return (db)ts.tv_sec + (db)ts.tv_nsec * 1e-9;
  return chrono::duration<db>(chrono::steady_clock::now() - start_tp).count();
#endif
}

db elapsed() {
  db w = chrono::duration<db>(chrono::steady_clock::now() - start_tp).count();
  return max(cpu_time(), w * 0.85);
}

db log_score(ll G, ll E, ll C) {
  ll qg = zG + G;
  return (qg > 0 ? log((db)qg) : -40.0) - (db)C * invB - 2e-6 * (db)E;
}

db true_score(ll G, ll E, ll C) {
  db U = (db)zG * 1e-3 + 100.0 * (N - 1);
  db qf = (U > 0.0) ? ((db)(zG + G) * 1e-3 / U) : 1.0;
  return 100.0 * qf * exp(-(db)C * invB - 2e-6 * (db)E);
}

inline db edge_obj(int u, int v, db invG) {
  const EdgeSR& e = ESR[u][v];
  return (db)e.s * invG - 2e-6 * (db)e.r;
}

ll sm_dev(int u, int rk) {
  int i = sm_rk[u];
  if (rk > i) return (prefO_sm[rk + 1] - prefO_sm[i + 1]) * P[u] - O[u] * (prefP_sm[rk + 1] - prefP_sm[i + 1]);
  if (rk < i) return O[u] * (prefP_sm[i] - prefP_sm[rk]) - (prefO_sm[i] - prefO_sm[rk]) * P[u];
  return 0;
}

bool check_perm(const int* pi, int* out_pos = nullptr) {
  static int pp[MAXN];
  fill(pp, pp + N, -1);
  for (int k = 0; k < N; ++k) {
    int u = pi[k];
    if (u < 0 || u >= N || pp[u] != -1) return false;
    pp[u] = k;
    if (k < origL[u] || k > origR[u]) return false;
  }
  for (const auto& e : raw_edges) if (pp[e.first] >= pp[e.second]) return false;
  if (out_pos) memcpy(out_pos, pp, sizeof(int) * N);
  return true;
}

bool eval_full(const int* pi, ll& oC, ll& oG, ll& oE, db& oS) {
  if (!check_perm(pi)) return false;
  ll T = L0, c = 0;
  for (int k = 0; k < N; ++k) { int u = pi[k]; c += P[u] * T + Pout[u] * O[u]; T += O[u]; }
  if (c > B) return false;
  ll g = 0, e = 0;
  for (int k = 0; k + 1 < N; ++k) { g += S[pi[k]][pi[k + 1]]; e += R[pi[k]][pi[k + 1]]; }
  oC = c; oG = g; oE = e; oS = true_score(g, e, c);
  return true;
}

inline void ed_d(int a, int b, int c, int d, ll& g, ll& e) {
  const EdgeSR& e1 = ESR[a][b], &e2 = ESR[c][d];
  g += (ll)e1.s - e2.s;
  e += (ll)e1.r - e2.r;
}

struct State {
  int pi[MAXN], pos[MAXN];
  ll C = 0, G = 0, E = 0, bG_ = 0, bE_ = 0, bC_ = 0, pO[MAXN], pP[MAXN];
  int hL[MAXN], hR[MAXN];

  db ls() const { return log_score(G, E, C); }
  db ts() const { return true_score(G, E, C); }

  void seg_ge(int s, int e, ll& g, ll& er) const {
    g = er = 0;
    for (int k = max(0, s - 1); k < min(N - 1, e + 1); ++k) {
      const EdgeSR& ed = ESR[pi[k]][pi[k + 1]];
      g += ed.s; er += ed.r;
    }
  }

  void init(const int* p) {
    memcpy(pi, p, sizeof(int) * N);
    pO[0] = pP[0] = 0; G = E = bG_ = bE_ = bC_ = 0; C = C0;
    if (!has_int) { memset(hL, 0, sizeof(int) * (N + 1)); memset(hR, 0, sizeof(int) * (N + 1)); }
    else hL[0] = hR[0] = 0;
    end_seg(0, N - 1);
  }

  void begin_seg(int s, int e) {
    seg_ge(s, e, bG_, bE_); bC_ = 0;
    for (int k = s; k <= e; ++k) bC_ += P[pi[k]] * pO[k];
  }
  void end_seg(int s, int e) {
    ll nG, nE, nC = 0;
    int oL = (has_int && e + 1 < N) ? hL[e + 1] : 0, oR = (has_int && e + 1 < N) ? hR[e + 1] : 0;
    for (int k = s; k <= e; ++k) {
      int u = pi[k]; pos[u] = k; ll po = pO[k]; nC += P[u] * po;
      pO[k + 1] = po + O[u]; pP[k + 1] = pP[k] + P[u];
      if (has_int) { hL[k + 1] = hL[k] + (Ll[u] == k); hR[k + 1] = hR[k] + (Rl[u] == k); }
    }
    if (has_int && e + 1 < N) {
      int dL = hL[e + 1] - oL, dR = hR[e + 1] - oR;
      if (dL || dR) for (int k = e + 2; k <= N; ++k) { hL[k] += dL; hR[k] += dR; }
    }
    seg_ge(s, e, nG, nE);
    G += nG - bG_; E += nE - bE_; C += nC - bC_;
  }

  void upd(int s, int e, ll dG, ll dE, ll dC) {
    G += dG; E += dE; C += dC;
    if (!has_int) {
      for (int k = s; k <= e; ++k) {
        int u = pi[k]; pos[u] = k;
        pO[k + 1] = pO[k] + O[u]; pP[k + 1] = pP[k] + P[u];
      }
    } else {
      int oL = hL[e + 1], oR = hR[e + 1];
      for (int k = s; k <= e; ++k) {
        int u = pi[k]; pos[u] = k;
        pO[k + 1] = pO[k] + O[u]; pP[k + 1] = pP[k] + P[u];
        hL[k + 1] = hL[k] + (Ll[u] == k);
        hR[k + 1] = hR[k] + (Rl[u] == k);
      }
      int dHL = hL[e + 1] - oL, dHR = hR[e + 1] - oR;
      if (dHL || dHR) for (int k = e + 2; k <= N; ++k) { hL[k] += dHL; hR[k] += dHR; }
    }
  }

  ll sO_(int l, int r) const { return pO[r + 1] - pO[l]; }
  ll sP_(int l, int r) const { return pP[r + 1] - pP[l]; }

  void seg_rev_stats(int l, int r, ll& dg, ll& de, ll& sO, ll& sP, ll& sumOP, ll& vF) const {
    dg = de = sO = sP = sumOP = vF = 0;
    for (int k = l; k < r; ++k) {
      int u = pi[k], v = pi[k + 1];
      ed_d(v, u, u, v, dg, de);
      vF += P[u] * sO; sO += O[u]; sP += P[u]; sumOP += O[u] * P[u];
    }
    int u = pi[r];
    vF += P[u] * sO; sO += O[u]; sP += P[u]; sumOP += O[u] * P[u];
  }

  // 1. Adjacent block swap: A=[a..b], B=[b+1..c] -> B A
  void d_adj(int a, int b, int c, ll& dG, ll& dE, ll& dC) const {
    int a0 = pi[a], a1 = pi[b], b0 = pi[b + 1], b1 = pi[c];
    ll dg = 0, de = 0; ed_d(b1, a0, a1, b0, dg, de);
    if (a > 0) { int uL = pi[a - 1]; ed_d(uL, b0, uL, a0, dg, de); }
    if (c + 1 < N) { int uR = pi[c + 1]; ed_d(a1, uR, b1, uR, dg, de); }
    dG = dg; dE = de;
    dC = sO_(b + 1, c) * sP_(a, b) - sO_(a, b) * sP_(b + 1, c);
  }
  bool ok_adj(int a, int b, int c) const {
    int lA = b - a + 1, lB = c - b;
    if (lA == 1) { if (c > Rl[pi[a]] || hL[c + 1] != hL[a + 1]) return false; }
    else if (lB == 1) { if (a < Ll[pi[c]] || hR[b + 1] != hR[a]) return false; }
    else {
      if (a + lB > Rl[pi[a]] || b + lB > Rl[pi[b]] || b + 1 - lA < Ll[pi[b + 1]] || c - lA < Ll[pi[c]]) return false;
      for (int k = a + 1; k < b; ++k) if (k + lB > Rl[pi[k]]) return false;
      for (int k = b + 2; k < c; ++k) if (k - lA < Ll[pi[k]]) return false;
    }
    if (M == 0) return true;
    // Only crossing edges from A=[a..b] to B=[b+1..c] are violated
    if (lA <= lB) {
      for (int k = a; k <= b; ++k) {
        int uk = pi[k];
        for (int ei = succ_off[uk], ee = succ_off[uk + 1]; ei < ee; ++ei) {
          int pv = pos[succ_adj[ei]];
          if (pv > b && pv <= c) return false;
        }
      }
    } else {
      for (int k = b + 1; k <= c; ++k) {
        int uk = pi[k];
        for (int ei = pred_off[uk], ee = pred_off[uk + 1]; ei < ee; ++ei) {
          int pw = pos[pred_adj[ei]];
          if (pw >= a && pw <= b) return false;
        }
      }
    }
    return true;
  }
  void do_adj_fast(int a, int b, int c, ll dg, ll de, ll dc) {
    int lA = b - a + 1, lB = c - b;
    if (lA == 1) { int u = pi[a]; memmove(pi + a, pi + a + 1, sizeof(int) * lB); pi[c] = u; }
    else if (lB == 1) { int u = pi[c]; memmove(pi + a + 1, pi + a, sizeof(int) * lA); pi[a] = u; }
    else {
      static int rb[MAXN];
      if (lA <= lB) {
        memcpy(rb, pi + a, sizeof(int) * lA);
        memmove(pi + a, pi + b + 1, sizeof(int) * lB);
        memcpy(pi + a + lB, rb, sizeof(int) * lA);
      } else {
        memcpy(rb, pi + b + 1, sizeof(int) * lB);
        memmove(pi + a + lB, pi + a, sizeof(int) * lA);
        memcpy(pi + a, rb, sizeof(int) * lB);
      }
    }
    upd(a, c, dg, de, dc);
  }

  // 2. rev(B) A
  void d_revB(int a, int b, int c, ll& dG, ll& dE, ll& dC) const {
    int a0 = pi[a], a1 = pi[b], b0 = pi[b + 1], b1 = pi[c];
    ll dg, de, OB, PB, sumOP, vB;
    seg_rev_stats(b + 1, c, dg, de, OB, PB, sumOP, vB);
    ed_d(b0, a0, a1, b0, dg, de);
    if (a > 0) { int uL = pi[a - 1]; ed_d(uL, b1, uL, a0, dg, de); }
    if (c + 1 < N) { int uR = pi[c + 1]; ed_d(a1, uR, b1, uR, dg, de); }
    dG = dg; dE = de;
    ll OA = sO_(a, b), PA = sP_(a, b);
    dC = (OB * PB - sumOP - 2 * vB) + OB * PA - OA * PB;
  }
  bool ok_revB(int a, int b, int c) const {
    int lB = c - b;
    for (int k = a; k <= b; ++k) if (k + lB > Rl[pi[k]]) return false;
    for (int k = b + 1; k <= c; ++k) { int np = a + (c - k), u = pi[k]; if (np < Ll[u] || np > Rl[u]) return false; }
    if (M == 0) return true;
    for (int k = a; k <= b; ++k) { int uk = pi[k]; for (int ei = succ_off[uk], ee = succ_off[uk + 1]; ei < ee; ++ei) { int pv = pos[succ_adj[ei]]; if (pv > b && pv <= c) return false; } }
    for (int k = b + 1; k <= c; ++k) { int uk = pi[k]; for (int ei = succ_off[uk], ee = succ_off[uk + 1]; ei < ee; ++ei) if (pos[succ_adj[ei]] <= c) return false; }
    return true;
  }
  void do_revB_fast(int a, int b, int c, ll dg, ll de, ll dc) {
    reverse(pi + b + 1, pi + c + 1); rotate(pi + a, pi + b + 1, pi + c + 1); upd(a, c, dg, de, dc);
  }

  // 3. B rev(A)
  void d_revA(int a, int b, int c, ll& dG, ll& dE, ll& dC) const {
    int a0 = pi[a], a1 = pi[b], b0 = pi[b + 1], b1 = pi[c];
    ll dg, de, OA, PA, sumOP, vA;
    seg_rev_stats(a, b, dg, de, OA, PA, sumOP, vA);
    ed_d(b1, a1, a1, b0, dg, de);
    if (a > 0) { int uL = pi[a - 1]; ed_d(uL, b0, uL, a0, dg, de); }
    if (c + 1 < N) { int uR = pi[c + 1]; ed_d(a0, uR, b1, uR, dg, de); }
    dG = dg; dE = de;
    ll OB = sO_(b + 1, c), PB = sP_(b + 1, c);
    dC = (OA * PA - sumOP - 2 * vA) + OB * PA - OA * PB;
  }
  bool ok_revA(int a, int b, int c) const {
    int lA = b - a + 1;
    for (int k = b + 1; k <= c; ++k) if (k - lA < Ll[pi[k]]) return false;
    for (int k = a; k <= b; ++k) { int np = c - (k - a), u = pi[k]; if (np < Ll[u] || np > Rl[u]) return false; }
    if (M == 0) return true;
    for (int k = a; k <= b; ++k) { int uk = pi[k]; for (int ei = succ_off[uk], ee = succ_off[uk + 1]; ei < ee; ++ei) if (pos[succ_adj[ei]] <= c) return false; }
    return true;
  }
  void do_revA_fast(int a, int b, int c, ll dg, ll de, ll dc) {
    reverse(pi + a, pi + b + 1); rotate(pi + a, pi + b + 1, pi + c + 1); upd(a, c, dg, de, dc);
  }

  // 4. 2-node swap (i < j)
  void d_sw2(int i, int j, ll& dG, ll& dE, ll& dC) const {
    if (j == i + 1) { d_adj(i, i, j, dG, dE, dC); return; }
    int a = pi[i], b = pi[j]; ll dg = 0, de = 0;
    ed_d(b, pi[i + 1], a, pi[i + 1], dg, de);
    ed_d(pi[j - 1], a, pi[j - 1], b, dg, de);
    if (i > 0) ed_d(pi[i - 1], b, pi[i - 1], a, dg, de);
    if (j + 1 < N) ed_d(a, pi[j + 1], b, pi[j + 1], dg, de);
    dG = dg; dE = de;
    ll OM = sO_(i + 1, j - 1), PM = sP_(i + 1, j - 1);
    dC = (O[b] - O[a]) * PM + OM * (P[a] - P[b]) + O[b] * P[a] - O[a] * P[b];
  }
  bool ok_sw2(int i, int j) const {
    int a = pi[i], b = pi[j];
    if (j < Ll[a] || j > Rl[a] || i < Ll[b] || i > Rl[b]) return false;
    if (M == 0) return true;
    for (int ei = succ_off[a], ee = succ_off[a + 1]; ei < ee; ++ei) if (pos[succ_adj[ei]] <= j) return false;
    for (int ei = pred_off[b], ee = pred_off[b + 1]; ei < ee; ++ei) if (pos[pred_adj[ei]] >= i) return false;
    return true;
  }
  void do_sw2_fast(int i, int j, ll dg, ll de, ll dc) { swap(pi[i], pi[j]); upd(i, j, dg, de, dc); }

  // 5. Non-adjacent block swap: A=[l1..r1], M=[r1+1..l2-1], B=[l2..r2] -> B M A
  void d_nonadj(int l1, int r1, int l2, int r2, ll& dG, ll& dE, ll& dC) const {
    int a0 = pi[l1], a1 = pi[r1], b0 = pi[l2], b1 = pi[r2], m0 = pi[r1 + 1], m1 = pi[l2 - 1];
    ll dg = 0, de = 0; ed_d(b1, m0, a1, m0, dg, de); ed_d(m1, a0, m1, b0, dg, de);
    if (l1 > 0) { int uL = pi[l1 - 1]; ed_d(uL, b0, uL, a0, dg, de); }
    if (r2 + 1 < N) { int uR = pi[r2 + 1]; ed_d(a1, uR, b1, uR, dg, de); }
    dG = dg; dE = de;
    ll OA = sO_(l1, r1), PA = sP_(l1, r1), OM = sO_(r1 + 1, l2 - 1), PM = sP_(r1 + 1, l2 - 1), OB = sO_(l2, r2), PB = sP_(l2, r2);
    dC = (OB - OA) * PM + OM * (PA - PB) + OB * PA - OA * PB;
  }
  bool ok_nonadj(int l1, int r1, int l2, int r2) const {
    int sA = r2 - r1, sB = l2 - l1, sM = (r2 - l2) - (r1 - l1);
    for (int k = l1; k <= r1; ++k) if (k + sA > Rl[pi[k]]) return false;
    for (int k = l2; k <= r2; ++k) if (k - sB < Ll[pi[k]]) return false;
    if (sM > 0) { for (int k = r1 + 1; k < l2; ++k) if (k + sM > Rl[pi[k]]) return false; }
    else if (sM < 0) { for (int k = r1 + 1; k < l2; ++k) if (k + sM < Ll[pi[k]]) return false; }
    if (M == 0) return true;
    // Allow internal edges inside A=[l1..r1] and inside B=[l2..r2]
    for (int k = l1; k <= r1; ++k) { int uk = pi[k]; for (int ei = succ_off[uk], ee = succ_off[uk + 1]; ei < ee; ++ei) { int pv = pos[succ_adj[ei]]; if (pv > r1 && pv <= r2) return false; } }
    for (int k = l2; k <= r2; ++k) { int uk = pi[k]; for (int ei = pred_off[uk], ee = pred_off[uk + 1]; ei < ee; ++ei) { int pw = pos[pred_adj[ei]]; if (pw >= l1 && pw < l2) return false; } }
    return true;
  }
  void do_nonadj_fast(int l1, int r1, int l2, int r2, ll dg, ll de, ll dc) {
    static int tmp[MAXN]; int sz = 0;
    for (int k = l2; k <= r2; ++k) tmp[sz++] = pi[k];
    for (int k = r1 + 1; k < l2; ++k) tmp[sz++] = pi[k];
    for (int k = l1; k <= r1; ++k) tmp[sz++] = pi[k];
    memcpy(pi + l1, tmp, sizeof(int) * sz); upd(l1, r2, dg, de, dc);
  }

  // 6. 2-opt segment reversal
  void d_rev(int l, int r, ll& dG, ll& dE, ll& dC) const {
    ll dg, de, sO, sP, sumOP, vF;
    seg_rev_stats(l, r, dg, de, sO, sP, sumOP, vF);
    if (l > 0) ed_d(pi[l - 1], pi[r], pi[l - 1], pi[l], dg, de);
    if (r + 1 < N) ed_d(pi[l], pi[r + 1], pi[r], pi[r + 1], dg, de);
    dG = dg; dE = de; dC = sO * sP - sumOP - 2 * vF;
  }
  bool ok_rev(int l, int r) const {
    if (r < Ll[pi[l]] || r > Rl[pi[l]] || l < Ll[pi[r]] || l > Rl[pi[r]]) return false;
    for (int k = l + 1; k < r; ++k) { int np = l + r - k, u = pi[k]; if (np < Ll[u] || np > Rl[u]) return false; }
    if (M == 0) return true;
    for (int k = l; k <= r; ++k) { int uk = pi[k]; for (int ei = succ_off[uk], ee = succ_off[uk + 1]; ei < ee; ++ei) if (pos[succ_adj[ei]] <= r) return false; }
    return true;
  }
  void do_rev_fast(int l, int r, ll dg, ll de, ll dc) { reverse(pi + l, pi + r + 1); upd(l, r, dg, de, dc); }

  // 7. 4-opt Double-Bridge on 4 contiguous blocks
  void d_4opt(const int bl[4], const int br[4], const int perm[4], ll& dG, ll& dE, ll& dC) const {
    ll Ob[4], Pb[4];
    for (int i = 0; i < 4; ++i) { Ob[i] = sO_(bl[i], br[i]); Pb[i] = sP_(bl[i], br[i]); }
    int posp[4]; for (int k = 0; k < 4; ++k) posp[perm[k]] = k;
    ll dc = 0;
    for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) if (posp[i] > posp[j]) dc += Pb[i] * Ob[j] - Ob[i] * Pb[j];
    ll dg = 0, de = 0;
    int l0 = bl[0], r3 = br[3];
    if (l0 > 0) { int uL = pi[l0 - 1]; ed_d(uL, pi[bl[perm[0]]], uL, pi[bl[0]], dg, de); }
    for (int i = 0; i < 3; ++i) ed_d(pi[br[perm[i]]], pi[bl[perm[i + 1]]], pi[br[i]], pi[bl[i + 1]], dg, de);
    if (r3 + 1 < N) { int uR = pi[r3 + 1]; ed_d(pi[br[perm[3]]], uR, pi[br[3]], uR, dg, de); }
    dG = dg; dE = de; dC = dc;
  }
  bool ok_4opt(const int bl[4], const int br[4], const int perm[4]) const {
    int cur = bl[0];
    for (int p = 0; p < 4; ++p) {
      int b = perm[p], sh = cur - bl[b];
      if (sh) for (int k = bl[b]; k <= br[b]; ++k) { int np = k + sh, u = pi[k]; if (np < Ll[u] || np > Rl[u]) return false; }
      cur += br[b] - bl[b] + 1;
    }
    if (M == 0) return true;
    int posp[4]; for (int k = 0; k < 4; ++k) posp[perm[k]] = k;
    for (int i = 0; i < 4; ++i) {
      bool inv = false;
      for (int j = i + 1; j < 4; ++j) if (posp[i] > posp[j]) { inv = true; break; }
      if (!inv) continue;
      for (int k = bl[i]; k <= br[i]; ++k) {
        int uk = pi[k];
        for (int ei = succ_off[uk], ee = succ_off[uk + 1]; ei < ee; ++ei) {
          int pv = pos[succ_adj[ei]];
          if (pv <= br[3] && pv > br[i]) {
            int j = i + 1; while (j < 4 && pv > br[j]) ++j;
            if (j < 4 && posp[i] > posp[j]) return false;
          }
        }
      }
    }
    return true;
  }
  void do_4opt_fast(const int bl[4], const int br[4], const int perm[4], ll dg, ll de, ll dc) {
    static int tmp[MAXN]; int sz = 0;
    for (int p = 0; p < 4; ++p) { int b = perm[p]; for (int k = bl[b]; k <= br[b]; ++k) tmp[sz++] = pi[k]; }
    memcpy(pi + bl[0], tmp, sizeof(int) * sz); upd(bl[0], br[3], dg, de, dc);
  }

  // 8. M > 0 topological split
  bool try_topo(int a, int b, bool pull_p, int* seg, ll& dG, ll& dE, ll& dC) const {
    static int sB[MAXN], tB[MAXN]; int sC = 0, tC = 0; ll dc = 0;
    if (pull_p) {
      int piv = pi[b]; const BitSet512& mk = anc_mask[piv]; ll mO = 0, mP = 0;
      for (int k = a; k <= b; ++k) {
        int u = pi[k];
        if (u == piv || mk.test(u)) { sB[sC++] = u; dc += O[u] * mP - P[u] * mO; }
        else { tB[tC++] = u; mO += O[u]; mP += P[u]; }
      }
      if (!tC) return false;
      int sz = 0;
      for (int i = 0; i < sC; ++i) { if (a + sz < Ll[sB[i]]) return false; seg[sz++] = sB[i]; }
      for (int i = 0; i < tC; ++i) { if (a + sz > Rl[tB[i]]) return false; seg[sz++] = tB[i]; }
    } else {
      int piv = pi[a]; const BitSet512& mk = desc_mask[piv]; ll mO = 0, mP = 0;
      for (int k = a; k <= b; ++k) {
        int u = pi[k];
        if (u == piv || mk.test(u)) { sB[sC++] = u; mO += O[u]; mP += P[u]; }
        else { tB[tC++] = u; dc += O[u] * mP - P[u] * mO; }
      }
      if (!tC) return false;
      int sz = 0;
      for (int i = 0; i < tC; ++i) { if (a + sz < Ll[tB[i]]) return false; seg[sz++] = tB[i]; }
      for (int i = 0; i < sC; ++i) { if (a + sz > Rl[sB[i]]) return false; seg[sz++] = sB[i]; }
    }
    int len = b - a + 1;
    ll dg = 0, de = 0;
    for (int i = 0; i + 1 < len; ++i) ed_d(seg[i], seg[i + 1], pi[a + i], pi[a + i + 1], dg, de);
    if (a > 0) ed_d(pi[a - 1], seg[0], pi[a - 1], pi[a], dg, de);
    if (b + 1 < N) ed_d(seg[len - 1], pi[b + 1], pi[b], pi[b + 1], dg, de);
    dG = dg; dE = de; dC = dc;
    return true;
  }
};

bool b_ok = false;
int b_pi[MAXN];
ll b_C = 0, b_G = 0, b_E = 0;
db b_ts = -1.0, b_ls = -1e100;

bool sub_perm(const int* perm) {
  ll vc, vg, ve; db vts;
  if (!eval_full(perm, vc, vg, ve, vts)) return false;
  db vls = log_score(vg, ve, vc);
  if (!b_ok || vts > b_ts + 1e-13 || (fabs(vts - b_ts) <= 1e-13 && vls > b_ls + 1e-12)) {
    b_ok = true; memcpy(b_pi, perm, sizeof(int) * N);
    b_C = vc; b_G = vg; b_E = ve; b_ts = vts; b_ls = vls;
    return true;
  }
  return false;
}
bool sub_st(const State& st) {
  if (st.C > B) return false;
  db ls = st.ls();
  if (b_ok && ls < b_ls - 1e-11) return false;
  db ts = st.ts();
  if (!b_ok || ts > b_ts + 1e-13 || (fabs(ts - b_ts) <= 1e-13 && ls > b_ls + 1e-12)) return sub_perm(st.pi);
  return false;
}

struct ProfData {
  double ph_t[14] = {0}, ph_g[14] = {0};
  double sa_t = 0.0;
  uint64_t sa_it = 0, sa_tr[7] = {0}, sa_ac[7] = {0}, sa_st[7] = {0}, sa_gb[7] = {0};
  double sa_gain[7] = {0};
  uint64_t sa_dec_tr[10] = {0}, sa_dec_ac[10] = {0}, sa_dec_gb[10] = {0};
  double sa_dec_gain[10] = {0};
  double ls_t[8] = {0}, ls_st_g[8] = {0}, ls_gb_g[8] = {0};
  uint64_t ls_mv[8] = {0};
  int ls_step = 0;
  uint64_t m_calls[7] = {0}, m_st_imp[7] = {0}, m_gb_imp[7] = {0};
  double m_t[7] = {0}, m_st_g[7] = {0}, m_gb_g[7] = {0};
  int used_f5 = 0;
  double wall_tot = 0.0;
} PROF;
static double p_now() { return chrono::duration<double>(chrono::steady_clock::now() - start_tp).count(); }
static double cur_bts() { return b_ok ? b_ts : 0.0; }
static void prof_dump() {
  PROF.wall_tot = p_now();
  fprintf(stderr, "PROF_JSON:{\"N\":%d,\"M\":%d,\"has_int\":%d,\"wall\":%.6f,\"b_ts\":%.6f,\"used_f5\":%d,\"sa_t\":%.6f,\"sa_it\":%llu,",
          N, M, (int)has_int, PROF.wall_tot, cur_bts(), PROF.used_f5, PROF.sa_t, (unsigned long long)PROF.sa_it);
  fprintf(stderr, "\"ph_t\":["); for (int i = 0; i < 14; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.ph_t[i]);
  fprintf(stderr, "],\"ph_g\":["); for (int i = 0; i < 14; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.ph_g[i]);
  fprintf(stderr, "],\"sa_tr\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_tr[i]);
  fprintf(stderr, "],\"sa_ac\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_ac[i]);
  fprintf(stderr, "],\"sa_st\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_st[i]);
  fprintf(stderr, "],\"sa_gb\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_gb[i]);
  fprintf(stderr, "],\"sa_gain\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.sa_gain[i]);
  fprintf(stderr, "],\"sa_dec_tr\":["); for (int i = 0; i < 10; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_dec_tr[i]);
  fprintf(stderr, "],\"sa_dec_ac\":["); for (int i = 0; i < 10; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_dec_ac[i]);
  fprintf(stderr, "],\"sa_dec_gb\":["); for (int i = 0; i < 10; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.sa_dec_gb[i]);
  fprintf(stderr, "],\"sa_dec_gain\":["); for (int i = 0; i < 10; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.sa_dec_gain[i]);
  fprintf(stderr, "],\"ls_t\":["); for (int i = 1; i <= 7; ++i) fprintf(stderr, "%s%.6f", i > 1 ? "," : "", PROF.ls_t[i]);
  fprintf(stderr, "],\"ls_mv\":["); for (int i = 1; i <= 7; ++i) fprintf(stderr, "%s%llu", i > 1 ? "," : "", (unsigned long long)PROF.ls_mv[i]);
  fprintf(stderr, "],\"ls_st_g\":["); for (int i = 1; i <= 7; ++i) fprintf(stderr, "%s%.6f", i > 1 ? "," : "", PROF.ls_st_g[i]);
  fprintf(stderr, "],\"ls_gb_g\":["); for (int i = 1; i <= 7; ++i) fprintf(stderr, "%s%.6f", i > 1 ? "," : "", PROF.ls_gb_g[i]);
  fprintf(stderr, "],\"m_calls\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.m_calls[i]);
  fprintf(stderr, "],\"m_t\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.m_t[i]);
  fprintf(stderr, "],\"m_st_imp\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.m_st_imp[i]);
  fprintf(stderr, "],\"m_gb_imp\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%llu", i ? "," : "", (unsigned long long)PROF.m_gb_imp[i]);
  fprintf(stderr, "],\"m_st_g\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.m_st_g[i]);
  fprintf(stderr, "],\"m_gb_g\":["); for (int i = 0; i < 7; ++i) fprintf(stderr, "%s%.6f", i ? "," : "", PROF.m_gb_g[i]);
  fprintf(stderr, "]}\n");
}
struct ScopedMod {
  int idx_; double t0_, s0_, b0_; State* st_; const State* cst_;
  ScopedMod(int idx, State* st = nullptr) : idx_(idx), t0_(p_now()), s0_(st ? st->ts() : 0.0), b0_(cur_bts()), st_(st), cst_(st) {
    PROF.m_calls[idx_]++;
  }
  ScopedMod(int idx, const State& out, bool dummy) : idx_(idx), t0_(p_now()), s0_(0.0), b0_(cur_bts()), st_(nullptr), cst_(&out) {
    (void)dummy; PROF.m_calls[idx_]++;
  }
  ~ScopedMod() {
    PROF.m_t[idx_] += p_now() - t0_;
    double nb = cur_bts();
    if (nb > b0_ + 1e-13) { PROF.m_gb_imp[idx_]++; PROF.m_gb_g[idx_] += nb - b0_; }
    if (st_) { double ns = st_->ts(); if (ns > s0_ + 1e-13) { PROF.m_st_imp[idx_]++; PROF.m_st_g[idx_] += ns - s0_; } }
  }
};

void preprocess() {
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) ESR[i][j] = {S[i][j], R[i][j]};
  iota(sm_ord, sm_ord + N, 0);
  sort(sm_ord, sm_ord + N, [](int a, int b) {
    ll l = O[a] * P[b], r = O[b] * P[a];
    return l != r ? l < r : a < b;
  });
  prefO_sm[0] = prefP_sm[0] = 0;
  for (int k = 0; k < N; ++k) {
    int u = sm_ord[k]; sm_rk[u] = k;
    prefO_sm[k + 1] = prefO_sm[k] + O[u];
    prefP_sm[k + 1] = prefP_sm[k] + P[u];
  }
  vector<int> indeg(N, 0), q; vector<vector<int>> adj(N);
  for (const auto& e : raw_edges) { adj[e.first].push_back(e.second); indeg[e.second]++; }
  q.reserve(N);
  for (int i = 0; i < N; ++i) if (!indeg[i]) q.push_back(i);
  for (int h = 0; h < (int)q.size(); ++h) for (int v : adj[q[h]]) if (--indeg[v] == 0) q.push_back(v);
  for (int i = 0; i < N; ++i) { topo_ord[i] = q[i]; anc_mask[i].clear(); desc_mask[i].clear(); }
  for (int i = 0; i < N; ++i) { int u = topo_ord[i]; for (int v : adj[u]) { anc_mask[v].set(u); anc_mask[v].merge_or(anc_mask[u]); } }
  for (int i = N - 1; i >= 0; --i) { int u = topo_ord[i]; for (int v : adj[u]) { desc_mask[u].set(v); desc_mask[u].merge_or(desc_mask[v]); } }
  for (int u = 0; u < N; ++u) { succ[u].clear(); pred[u].clear(); }
  for (int u = 0; u < N; ++u) {
    for (int v : adj[u]) {
      bool red = false;
      for (int w : adj[u]) if (w != v && desc_mask[w].test(v)) { red = true; break; }
      if (!red) { succ[u].push_back(v); pred[v].push_back(u); }
    }
  }
  succ_adj.clear(); pred_adj.clear();
  for (int u = 0; u < N; ++u) {
    succ_off[u] = (int)succ_adj.size();
    for (int v : succ[u]) succ_adj.push_back(v);
    pred_off[u] = (int)pred_adj.size();
    for (int w : pred[u]) pred_adj.push_back(w);
  }
  succ_off[N] = (int)succ_adj.size();
  pred_off[N] = (int)pred_adj.size();
  for (int i = 0; i < N; ++i) { Ll[i] = origL[i]; Rl[i] = origR[i]; }
  static int cnt[MAXN];
  for (int it = 0; it < 28; ++it) {
    bool ch = false;
    for (int idx = 0; idx < N; ++idx) { int u = topo_ord[idx]; for (int v : succ[u]) if (Ll[v] < Ll[u] + 1) { Ll[v] = Ll[u] + 1; ch = true; } }
    for (int idx = N - 1; idx >= 0; --idx) { int u = topo_ord[idx]; for (int v : succ[u]) if (Rl[u] > Rl[v] - 1) { Rl[u] = Rl[v] - 1; ch = true; } }
    if (M > 0) {
      for (int i = 0; i < N; ++i) {
        memset(cnt, 0, sizeof(int) * N);
        anc_mask[i].for_each_bit([&](int u) { cnt[Ll[u]]++; });
        int acc = 0;
        for (int x = N - 1; x >= 0; --x) { acc += cnt[x]; if (acc > 0 && x + acc > Ll[i]) { Ll[i] = x + acc; ch = true; } }
        memset(cnt, 0, sizeof(int) * N);
        desc_mask[i].for_each_bit([&](int v) { cnt[Rl[v]]++; });
        acc = 0;
        for (int y = 0; y < N; ++y) { acc += cnt[y]; if (acc > 0 && y - acc < Rl[i]) { Rl[i] = y - acc; ch = true; } }
      }
    }
    for (int a = 0; a < N; ++a) {
      memset(cnt + a, 0, sizeof(int) * (N - a));
      for (int j = 0; j < N; ++j) if (Ll[j] >= a) cnt[Rl[j]]++;
      int acc = 0;
      for (int b = a; b < N; ++b) {
        acc += cnt[b];
        if (acc == b - a + 1 && b - a + 1 < N) {
          for (int k = 0; k < N; ++k) if (Ll[k] < a || Rl[k] > b) {
            if (Ll[k] >= a && Ll[k] <= b) { Ll[k] = b + 1; ch = true; }
            if (Rl[k] >= a && Rl[k] <= b) { Rl[k] = a - 1; ch = true; }
          }
        }
      }
    }
    if (!ch) break;
  }
  for (int i = 0; i < N; ++i) {
    if (Ll[i] > Rl[i] || Ll[i] < 0 || Rl[i] >= N) {
      for (int j = 0; j < N; ++j) { Ll[j] = origL[j]; Rl[j] = origR[j]; }
      break;
    }
  }
  has_int = false;
  for (int i = 0; i < N; ++i) if (Ll[i] > 0 || Rl[i] < N - 1) { has_int = true; break; }
  near_sym = very_sym = false;
  if (M == 0 && N >= 4) {
    ll sD = 0, rD = 0, pr = 0;
    for (int i = 0; i < N; ++i) for (int j = i + 1; j < N; ++j) {
      sD += llabs((ll)S[i][j] - S[j][i]); rD += llabs((ll)R[i][j] - R[j][i]); pr++;
    }
    if (pr > 0 && sD <= pr * 12000LL) near_sym = true;
    if (pr > 0 && sD <= pr * 5000LL && rD <= pr * 80LL) very_sym = true;
  }
}

void build_cands(db totG, const State& st, db gam = 0.5, bool force = false) {
  if (totG < 1.0) totG = 1.0;
  uint64_t h = 0;
  for (int k = 0; k < N; k += max(1, N / 24)) h = h * 1315423911ULL + (uint64_t)(st.pi[k] + 1) * (uint64_t)(k + 1);
  if (!force && cand_lastG > 0.0 && fabs(totG - cand_lastG) / cand_lastG < 0.05 &&
      fabs(gam - cand_lastGam) / (1.0 + cand_lastGam) < 0.20 && h == cand_hash) return;
  cand_lastG = totG; cand_lastGam = gam; cand_hash = h;

  db invG = 1.0 / totG;
  static pair<db, int> tA[MAXN], tB[MAXN];
  static int mk[MAXN], mk_id = 0;
  auto fill_dir = [&](bool outg, int x, int* out_a, int& out_n) {
    int m = 0;
    for (int y = 0; y < N; ++y) {
      int u = outg ? x : y, v = outg ? y : x;
      if (u == v || Ll[u] + 1 > Rl[v] || Ll[v] > Rl[u] + 1 || anc_mask[u].test(v)) continue;
      if (M > 0 && desc_mask[u].intersects(anc_mask[v])) continue;
      db wP = edge_obj(u, v, invG), wC;
      int pu = st.pos[u], pv = st.pos[v];
      ll exC = 0;
      if (pu + 1 != pv) {
        if (pu < pv) {
          ll bO = st.pO[pv] - st.pO[pu + 1], bP = st.pP[pv] - st.pP[pu + 1];
          exC = max(0LL, min(P[u] * bO - O[u] * bP, O[v] * bP - P[v] * bO));
        } else {
          ll aO = st.pO[pu] - st.pO[pv], aP = st.pP[pu] - st.pP[pv];
          ll sO = st.pO[pu + 1] - st.pO[pv + 1], sP = st.pP[pu + 1] - st.pP[pv + 1];
          exC = max(0LL, min(O[u] * aP - P[u] * aO, P[v] * sO - O[v] * sP));
        }
      }
      ll penC = exC;
      if (M == 0 && !has_int) {
        int ru = sm_rk[u], rv = sm_rk[v], hm = (ru + rv) >> 1;
        penC += min(sm_dev(u, rv), min(sm_dev(v, ru), sm_dev(u, hm) + sm_dev(v, hm)));
      }
      wC = wP - gam * (db)penC * ((M == 0 && !has_int) ? 0.5 : 1.0) * invB;
      tA[m] = {wP, y}; tB[m] = {wC, y}; m++;
    }
    int k1 = min(m, 24), k2 = min(m, CAND);
    auto cmp = [](const auto& a, const auto& b) { return a.first > b.first; };
    if (m > k1) nth_element(tB, tB + k1, tB + m, cmp);
    sort(tB, tB + k1, cmp);
    if (m > k2) nth_element(tA, tA + k2, tA + m, cmp);
    sort(tA, tA + k2, cmp);
    ++mk_id; int sz = 0;
    for (int i = 0; i < k1; ++i) { int y = tB[i].second; mk[y] = mk_id; out_a[sz++] = y; }
    for (int i = 0; i < k2 && sz < k2; ++i) { int y = tA[i].second; if (mk[y] != mk_id) { mk[y] = mk_id; out_a[sz++] = y; } }
    out_n = sz;
  };
  for (int u = 0; u < N; ++u) fill_dir(true, u, cO[u], dO[u]);
  for (int v = 0; v < N; ++v) fill_dir(false, v, cI[v], dI[v]);
}

void solve_small_dp() {
  int tM = 1 << N;
  vector<int> aM(N, 0);
  for (int i = 0; i < N; ++i) anc_mask[i].for_each_bit([&](int u) { aM[i] |= (1 << u); });
  vector<ll> sumO(tM, 0), sumP(tM, 0), sum_gdO(tM, 0), int_sm(tM, 0);
  for (int m = 1; m < tM; ++m) {
    int b = __builtin_ctz(m), sub = m ^ (1 << b);
    sumO[m] = sumO[sub] + O[b]; sumP[m] = sumP[sub] + P[b]; sum_gdO[m] = sum_gdO[sub] + Pout[b] * O[b];
    int fs = b;
    for (int k = 0; k < N; ++k) if ((m >> sm_ord[k]) & 1) { fs = sm_ord[k]; break; }
    int s2 = m ^ (1 << fs);
    int_sm[m] = int_sm[s2] + O[fs] * sumP[s2];
  }
  vector<vector<int>> by_pc(N + 1);
  for (int m = 0; m < tM; ++m) by_pc[__builtin_popcount(m)].push_back(m);
  vector<db> dp((size_t)tM * N);
  vector<int8_t> prv((size_t)tM * N);

  auto run_lin = [&](db lam, db gam, int* outP, ll& oC, ll& oG, ll& oE) -> bool {
    const db NINF = -1e100;
    fill(dp.begin(), dp.end(), NINF);
    for (int v = 0; v < N; ++v) if (Ll[v] <= 0 && 0 <= Rl[v] && aM[v] == 0) {
      dp[(size_t)(1 << v) * N + v] = -gam * (db)(P[v] * L0 + Pout[v] * O[v]) * invB;
      prv[(size_t)(1 << v) * N + v] = -1;
    }
    for (int k = 1; k < N; ++k) {
      for (int m : by_pc[k]) {
        ll mB = L0 + sumO[m];
        int avail[16], nA = 0, tr = (tM - 1) ^ m;
        while (tr) { int v = __builtin_ctz(tr); tr &= tr - 1; if (Ll[v] <= k && k <= Rl[v] && (aM[v] & m) == aM[v]) avail[nA++] = v; }
        if (!nA) continue;
        db cC[16];
        for (int i = 0; i < nA; ++i) { int v = avail[i]; cC[i] = -gam * (db)(P[v] * mB + Pout[v] * O[v]) * invB; }
        int mi = m;
        while (mi) {
          int u = __builtin_ctz(mi); mi &= mi - 1;
          db base = dp[(size_t)m * N + u];
          if (base <= NINF * 0.5) continue;
          for (int i = 0; i < nA; ++i) {
            int v = avail[i];
            db nv = base + lam * (db)S[u][v] - 2e-6 * (db)R[u][v] + cC[i];
            size_t ni = (size_t)(m | (1 << v)) * N + v;
            if (nv > dp[ni]) { dp[ni] = nv; prv[ni] = (int8_t)u; }
          }
        }
      }
    }
    int full = tM - 1, bL = -1; db bV = NINF * 0.5;
    for (int v = 0; v < N; ++v) if (dp[(size_t)full * N + v] > bV) { bV = dp[(size_t)full * N + v]; bL = v; }
    if (bL == -1) return false;
    int cm = full, cur = bL;
    for (int k = N - 1; k >= 0; --k) { outP[k] = cur; int pv = prv[(size_t)cm * N + cur]; cm ^= (1 << cur); cur = pv; }
    ll T = L0, c = 0, g = 0, e = 0;
    for (int k = 0; k < N; ++k) {
      int u = outP[k]; c += P[u] * T + Pout[u] * O[u]; T += O[u];
      if (k + 1 < N) { g += S[u][outP[k + 1]]; e += R[u][outP[k + 1]]; }
    }
    oC = c; oG = g; oE = e;
    if (c <= B) sub_perm(outP);
    return true;
  };

  int tmpP[20]; ll c = 0, g = 0, e = 0;
  run_lin(0.0, 1e6, tmpP, c, g, e);
  db lam = b_ok ? 1.0 / max(1.0, (db)(zG + b_G)) : 1.0 / max(1.0, (db)zG + 60000.0 * (N - 1));
  bool tight = false;
  for (int it = 0; it < 6; ++it) {
    if (run_lin(lam, 1.0, tmpP, c, g, e)) {
      if (c > B) {
        tight = true;
        if (b_ok) lam = 1.0 / max(1.0, (db)(zG + b_G));
        break;
      }
      db nl = 1.0 / max(1.0, (db)(zG + g));
      if (fabs(nl - lam) < lam * 1e-4) break;
      lam = nl;
    }
  }
  if (!tight) {
    for (db m : {0.92, 1.08}) run_lin(lam * m, 1.0, tmpP, c, g, e);
    return;
  }

  db lo = 1.0, hi = 1.0;
  for (int st = 0; st < 32; ++st) { hi *= 2.0; if (run_lin(lam, hi, tmpP, c, g, e) && c <= B) break; }
  for (int it = 0; it < 20; ++it) {
    db mid = sqrt(lo * hi);
    if (run_lin(lam, mid, tmpP, c, g, e)) { if (c <= B) hi = mid; else lo = mid; }
  }
  if (b_ok) {
    lam = 1.0 / max(1.0, (db)(zG + b_G));
    db lo2 = max(1.0, hi * 0.25), hi2 = hi * 4.0;
    for (int st = 0; st < 12; ++st) { if (run_lin(lam, hi2, tmpP, c, g, e) && c <= B) break; hi2 *= 2.0; }
    for (int it = 0; it < 16; ++it) {
      db mid = sqrt(lo2 * hi2);
      if (run_lin(lam, mid, tmpP, c, g, e)) { if (c <= B) hi2 = mid; else lo2 = mid; }
    }
    hi = hi2; lo = lo2;
  }
  learned_gam = max(1.0, hi);
  for (db m : {0.6, 0.8, 1.0, 1.25, 1.6}) {
    run_lin(lam * m, hi, tmpP, c, g, e);
    run_lin(lam * m, sqrt(lo * hi), tmpP, c, g, e);
  }

  // Pareto-Label DP to eliminate duality gap on concave budget frontier
  struct PLabel { ll c_; db v_; int8_t pn_, pl_; };
  const int K_PAR = (N <= 13) ? 14 : (N == 14 ? 8 : (N == 15 ? 6 : 5));
  vector<PLabel> labels((size_t)tM * N * K_PAR);
  vector<uint8_t> cnt((size_t)tM * N, 0);
  auto ins_lbl = [&](size_t slot, ll nc, db nv, int8_t pn, int8_t pl) {
    uint8_t& sz = cnt[slot];
    PLabel* arr = &labels[slot * K_PAR];
    for (int i = 0; i < sz; ++i) if (arr[i].c_ <= nc && arr[i].v_ >= nv) return;
    int w = 0;
    for (int i = 0; i < sz; ++i) if (!(arr[i].c_ >= nc && arr[i].v_ <= nv)) arr[w++] = arr[i];
    sz = (uint8_t)w;
    if (sz < K_PAR) {
      int p = sz;
      while (p > 0 && arr[p - 1].c_ > nc) { arr[p] = arr[p - 1]; --p; }
      arr[p] = {nc, nv, pn, pl}; sz++;
    } else {
      PLabel tmp[18]; int p = 0;
      while (p < sz && arr[p].c_ < nc) { tmp[p] = arr[p]; ++p; }
      tmp[p] = {nc, nv, pn, pl};
      for (int i = p; i < sz; ++i) tmp[i + 1] = arr[i];
      int drop = 1; db min_loss = 1e100;
      for (int i = 1; i < sz; ++i) {
        db dc1 = (db)(tmp[i].c_ - tmp[i - 1].c_), dc2 = (db)(tmp[i + 1].c_ - tmp[i - 1].c_);
        db dv = tmp[i].v_ - (tmp[i - 1].v_ + (dc2 > 0 ? (tmp[i + 1].v_ - tmp[i - 1].v_) * (dc1 / dc2) : 0.0));
        if (dv < min_loss) { min_loss = dv; drop = i; }
      }
      int oi = 0;
      for (int i = 0; i <= sz; ++i) if (i != drop) arr[oi++] = tmp[i];
    }
  };
  int full = tM - 1;
  auto run_pareto = [&](db plam) {
    fill(cnt.begin(), cnt.end(), 0);
    for (int v = 0; v < N; ++v) if (Ll[v] <= 0 && 0 <= Rl[v] && aM[v] == 0) {
      ll c1 = P[v] * L0 + Pout[v] * O[v]; int m1 = 1 << v, rem = full ^ m1;
      if (c1 + (L0 + O[v]) * sumP[rem] + sum_gdO[rem] + int_sm[rem] <= B)
        ins_lbl((size_t)m1 * N + v, c1, 0.0, -1, -1);
    }
    for (int k = 1; k < N; ++k) {
      for (int m : by_pc[k]) {
        ll mB = L0 + sumO[m];
        int avail[16], nA = 0, tr = full ^ m;
        while (tr) { int v = __builtin_ctz(tr); tr &= tr - 1; if (Ll[v] <= k && k <= Rl[v] && (aM[v] & m) == aM[v]) avail[nA++] = v; }
        if (!nA) continue;
        ll addC[16], remLB[16];
        for (int i = 0; i < nA; ++i) {
          int v = avail[i], r2 = full ^ (m | (1 << v));
          addC[i] = P[v] * mB + Pout[v] * O[v];
          remLB[i] = (mB + O[v]) * sumP[r2] + sum_gdO[r2] + int_sm[r2];
        }
        int mi = m;
        while (mi) {
          int u = __builtin_ctz(mi); mi &= mi - 1;
          size_t su = (size_t)m * N + u; int sz_u = cnt[su];
          if (!sz_u) continue;
          const PLabel* au = &labels[su * K_PAR];
          for (int i = 0; i < nA; ++i) {
            int v = avail[i]; size_t sv = (size_t)(m | (1 << v)) * N + v;
            db ev = plam * (db)S[u][v] - 2e-6 * (db)R[u][v];
            for (int li = 0; li < sz_u; ++li) {
              ll nc = au[li].c_ + addC[i];
              if (nc + remLB[i] > B) break;
              ins_lbl(sv, nc, au[li].v_ + ev, (int8_t)u, (int8_t)li);
            }
          }
        }
      }
    }
    for (int v = 0; v < N; ++v) {
      size_t slot = (size_t)full * N + v; int sz = cnt[slot];
      for (int li = 0; li < sz; ++li) {
        if (labels[slot * K_PAR + li].c_ > B) continue;
        int cm = full, cn = v, cl = li;
        for (int k = N - 1; k >= 0; --k) {
          tmpP[k] = cn;
          const PLabel& L = labels[((size_t)cm * N + cn) * K_PAR + cl];
          cm ^= (1 << cn); cn = L.pn_; cl = L.pl_;
        }
        sub_perm(tmpP);
      }
    }
  };
  ll startG = b_ok ? b_G : -1;
  run_pareto(lam);
  if (b_ok && (startG <= 0 || b_G > startG + max(1LL, startG / 100))) {
    db nl = 1.0 / max(1.0, (db)(zG + b_G));
    if (fabs(nl - lam) > lam * 0.01) run_pareto(nl);
  }
}

int sp_ag[15], sp_vm[15], sp_ia[15], sp_lF[15], sp_rF[15];
ll sp_wE[15], sp_wD[15];
void build_sub(const State& st, const vector<int>& sl) {
  int K = (int)sl.size();
  static int in_s[MAXN]; fill(in_s, in_s + N, -1);
  for (int i = 0; i < K; ++i) { sp_ag[i] = st.pi[sl[i]]; in_s[sp_ag[i]] = i; }
  for (int i = 0; i < K; ++i) {
    int u = sp_ag[i], lo = Ll[u], hi = Rl[u], ia = 0;
    if (M > 0) {
      anc_mask[u].for_each_bit([&](int w) { if (in_s[w] != -1) ia |= (1 << in_s[w]); else lo = max(lo, st.pos[w] + 1); });
      desc_mask[u].for_each_bit([&](int w) { if (in_s[w] == -1) hi = min(hi, st.pos[w] - 1); });
    }
    sp_ia[i] = ia;
    int vm = 0; for (int t = 0; t < K; ++t) if (lo <= sl[t] && sl[t] <= hi) vm |= (1 << t);
    sp_vm[i] = vm;
  }
  ll mW = 0, sPs = 0, mV = 0;
  for (int i = 0; i < K; ++i) sPs += P[sp_ag[i]];
  for (int t = 0; t < K; ++t) {
    int p = sl[t];
    sp_wE[t] = L0 + st.pO[p] - mW; mW += O[sp_ag[t]]; mV += P[sp_ag[t]];
    sp_wD[t] = (st.pP[N] - st.pP[p + 1]) - (sPs - mV);
    bool ap = (t > 0 && sl[t] == sl[t - 1] + 1), an = (t + 1 < K && sl[t + 1] == sl[t] + 1);
    sp_lF[t] = (!ap && p > 0) ? st.pi[p - 1] : -1;
    sp_rF[t] = (!an && p + 1 < N) ? st.pi[p + 1] : -1;
  }
}

// Shared Lagrangian bracket + geometric binary search driver
template <typename TryFn>
bool lagrangian_bs(TryFn&& try_h, db& gam_ref, int max_expand = 10, int bs_steps = 5, bool allow_low_probe = true) {
  db h0 = max(1.0, gam_ref * 0.75);
  int r0 = try_h(h0);
  if (r0 == 2) return true;
  if (r0 == -1) {
    db lo_inf = h0, hi_feas = -1.0, h = h0;
    for (int st = 0; st < max_expand && h < 5e4; ++st) {
      h *= 2.8;
      int r = try_h(h);
      if (r >= 0) { hi_feas = h; break; }
      lo_inf = h;
    }
    if (hi_feas > 0.0) {
      for (int bs = 0; bs < bs_steps; ++bs) {
        db mid = sqrt(lo_inf * hi_feas);
        if (try_h(mid) >= 0) hi_feas = mid;
        else lo_inf = mid;
      }
      gam_ref = 0.5 * gam_ref + 0.5 * hi_feas;
    }
    return false;
  }
  if (allow_low_probe && r0 == 1 && h0 > 1.35) {
    int rl = try_h(1.0);
    if (rl == 2) { gam_ref = 0.5 * gam_ref + 0.5; return true; }
    if (rl == -1) {
      db lo_inf = 1.0, hi_feas = h0;
      for (int bs = 0; bs < bs_steps; ++bs) {
        db mid = sqrt(lo_inf * hi_feas);
        if (try_h(mid) >= 0) hi_feas = mid;
        else lo_inf = mid;
      }
      gam_ref = 0.5 * gam_ref + 0.5 * hi_feas;
    }
  }
  return false;
}

bool win_dp(State& st, const vector<int>& sl, db& gam_ref, bool cost_only = false) {
  ScopedMod _pm(0, &st);
  int K = (int)sl.size();
  if (K < 2 || K > 11) return false;
  build_sub(st, sl);
  bool adj[12]; for (int t = 0; t < K; ++t) adj[t] = (t > 0 && sl[t] == sl[t - 1] + 1);
  int tM = 1 << K;
  static ll subO[1 << 11]; subO[0] = 0;
  for (int m = 1; m < tM; ++m) { int b = __builtin_ctz(m); subO[m] = subO[m ^ (1 << b)] + O[sp_ag[b]]; }
  static int by_pc[12][500]; int pc_n[12] = {0};
  for (int m = 0; m < tM; ++m) { int pc = __builtin_popcount(m); by_pc[pc][pc_n[pc]++] = m; }
  db invG = cost_only ? 0.0 : (1.0 / max(1.0, (db)(zG + st.G))), rW = cost_only ? 0.0 : 2e-6;
  db eS[12][12], vD[12][12];
  for (int i = 0; i < K; ++i) {
    int u = sp_ag[i];
    for (int j = 0; j < K; ++j) { int v = sp_ag[j]; eS[i][j] = (db)S[u][v] * invG - rW * (db)R[u][v]; }
    for (int t = 0; t < K; ++t) {
      db b = 0.0;
      if (sp_lF[t] != -1) b += (db)S[sp_lF[t]][u] * invG - rW * (db)R[sp_lF[t]][u];
      if (sp_rF[t] != -1) b += (db)S[u][sp_rF[t]] * invG - rW * (db)R[u][sp_rF[t]];
      vD[t][i] = b;
    }
  }

  int orig_seq[12], test_seq[12], best_seq[12];
  for (int t = 0; t < K; ++t) orig_seq[t] = st.pi[sl[t]];
  ll oldC = st.C; db bT = st.ts(), bL = st.ls(); bool imp = false, dirty = false;
  auto put = [&](const int* sq) { st.begin_seg(sl[0], sl.back()); for (int t = 0; t < K; ++t) st.pi[sl[t]] = sq[t]; st.end_seg(sl[0], sl.back()); };

  auto solve_at = [&](db h6) -> int {
    db cW = cost_only ? 1e-6 : (h6 * invB);
    static db dp[(1 << 11) * 11]; static int8_t prv[(1 << 11) * 11];
    const db NINF = -1e100;
    for (int i = 0; i < tM * K; ++i) dp[i] = NINF;
    for (int i = 0; i < K; ++i) if ((sp_vm[i] & 1) && !sp_ia[i]) {
      int u = sp_ag[i];
      dp[(1 << i) * K + i] = vD[0][i] - cW * (db)(P[u] * sp_wE[0] + O[u] * sp_wD[0]);
      prv[(1 << i) * K + i] = -1;
    }
    for (int t = 1; t < K; ++t) {
      bool a = adj[t]; int cnt = pc_n[t];
      for (int mi = 0; mi < cnt; ++mi) {
        int m = by_pc[t][mi]; ll cT = sp_wE[t] + subO[m];
        int rem = (tM - 1) ^ m, av[12], nA = 0;
        while (rem) { int i = __builtin_ctz(rem); rem &= rem - 1; if (((sp_vm[i] >> t) & 1) && (sp_ia[i] & m) == sp_ia[i]) av[nA++] = i; }
        if (!nA) continue;
        db bC[12]; for (int li = 0; li < nA; ++li) { int i = av[li], u = sp_ag[i]; bC[li] = vD[t][i] - cW * (db)(P[u] * cT + O[u] * sp_wD[t]); }
        if (!a) {
          db bP = NINF; int bU = -1, mI = m;
          while (mI) { int u = __builtin_ctz(mI); mI &= mI - 1; if (dp[m * K + u] > bP) { bP = dp[m * K + u]; bU = u; } }
          if (bU == -1) continue;
          for (int li = 0; li < nA; ++li) { int i = av[li], ni = (m | (1 << i)) * K + i; db nv = bP + bC[li]; if (nv > dp[ni]) { dp[ni] = nv; prv[ni] = (int8_t)bU; } }
        } else {
          int mI = m;
          while (mI) {
            int u = __builtin_ctz(mI); mI &= mI - 1; db base = dp[m * K + u]; if (base <= NINF * 0.5) continue;
            for (int li = 0; li < nA; ++li) { int i = av[li], ni = (m | (1 << i)) * K + i; db nv = base + eS[u][i] + bC[li]; if (nv > dp[ni]) { dp[ni] = nv; prv[ni] = (int8_t)u; } }
          }
        }
      }
    }
    int full = tM - 1, bL_n = -1; db bV = NINF * 0.5;
    for (int i = 0; i < K; ++i) if (dp[full * K + i] > bV) { bV = dp[full * K + i]; bL_n = i; }
    if (bL_n == -1) return 1;
    int cm = full, cur = bL_n; bool ch = false;
    for (int t = K - 1; t >= 0; --t) {
      test_seq[t] = sp_ag[cur]; if (test_seq[t] != sp_ag[t]) ch = true;
      int pv = prv[cm * K + cur]; cm ^= (1 << cur); cur = pv;
    }
    if (!ch) return 1;
    put(test_seq);
    dirty = true;
    if (cost_only) {
      if (st.C < oldC) { oldC = st.C; memcpy(best_seq, test_seq, sizeof(int) * K); imp = true; return 2; }
      return 0;
    }
    if (st.C > B) return -1;
    db nt = st.ts(), nl = st.ls();
    if (nt > bT + 1e-13 || (fabs(nt - bT) <= 1e-13 && nl > bL + 1e-12)) {
      bT = nt; bL = nl; memcpy(best_seq, test_seq, sizeof(int) * K); imp = true; return 2;
    }
    return 1;
  };

  if (cost_only) solve_at(1.0);
  else {
    lagrangian_bs(solve_at, gam_ref, 10, 5, true);
    if (!imp && st.C < 0.92 * B) gam_ref = max(1.0, gam_ref * 0.90);
  }
  if (imp) { put(best_seq); if (!cost_only) sub_st(st); return true; }
  if (dirty) put(orig_seq);
  return false;
}

ll h_mat[MAXN * MAXN];
void hungarian(int K, int* nx) {
  static constexpr ll INF_C = 1000000000000000LL;
  static ll u[MAXN], v[MAXN], minv[MAXN];
  static int p[MAXN], way[MAXN];
  static bool used[MAXN];
  int stp = K + 1;
  for (int i = 0; i <= K; ++i) u[i] = v[i] = p[i] = way[i] = 0;
  for (int i = 1; i <= K; ++i) {
    p[0] = i; int j_0 = 0;
    for (int j = 0; j <= K; ++j) { minv[j] = INF_C * 10; used[j] = false; }
    do {
      used[j_0] = true; int i0 = p[j_0], j_1 = 0; ll d = INF_C * 10;
      const ll* row = h_mat + i0 * stp;
      for (int j = 1; j <= K; ++j) if (!used[j]) {
        ll cur = row[j] - u[i0] - v[j];
        if (cur < minv[j]) { minv[j] = cur; way[j] = j_0; }
        if (minv[j] < d) { d = minv[j]; j_1 = j; }
      }
      for (int j = 0; j <= K; ++j) {
        if (used[j]) { u[p[j]] += d; v[j] -= d; }
        else minv[j] -= d;
      }
      j_0 = j_1;
    } while (p[j_0] != 0);
    do { int j_1 = way[j_0]; p[j_0] = p[j_1]; j_0 = j_1; } while (j_0);
  }
  for (int j = 1; j <= K; ++j) nx[j] = p[j];
}

void rank_weak_pos(const State& st, vector<pair<db, int>>& out) {
  db invG = 1.0 / max(1.0, (db)(zG + st.G));
  out.resize(N);
  for (int k = 0; k < N; ++k) {
    db sc = 0.0; int d = 0;
    if (k > 0) { sc += edge_obj(st.pi[k - 1], st.pi[k], invG); d++; }
    if (k + 1 < N) { sc += edge_obj(st.pi[k], st.pi[k + 1], invG); d++; }
    out[k] = {sc / max(1, d), k};
  }
  sort(out.begin(), out.end());
}

template <typename EW>
bool cycle_patch(int K, EW&& eW, vector<int>& nx) {
  static constexpr ll INF_C = 1000000000000000LL;
  db mxW = -1e100;
  for (int i = 0; i < K; ++i) for (int j = 0; j < K; ++j) if (i != j) mxW = max(mxW, eW(i, j));
  int stp = K + 1;
  for (int i = 0; i < K; ++i) {
    ll* row = h_mat + (i + 1) * stp;
    for (int j = 0; j < K; ++j) {
      if (i == j) { row[j + 1] = INF_C; continue; }
      db d = (mxW - eW(i, j)) * 1e9;
      row[j + 1] = (ll)(d < 0.0 ? 0.0 : (d > 1e13 ? 1e13 : d));
    }
  }
  static int pM[MAXN]; hungarian(K, pM); nx.resize(K);
  for (int j = 1; j <= K; ++j) { int r = pM[j] - 1; if (r < 0 || r >= K || h_mat[(r + 1) * stp + j] >= INF_C / 2) return false; nx[r] = j - 1; }
  vector<vector<int>> cycs;
  auto find_c = [&]() {
    cycs.clear(); vector<char> vis(K, 0);
    for (int i = 0; i < K; ++i) if (!vis[i]) { vector<int> cy; int x = i; while (!vis[x]) { vis[x] = 1; cy.push_back(x); x = nx[x]; } cycs.push_back(move(cy)); }
  };
  find_c();
  while (cycs.size() > 1) {
    int iS = 0, iL = 0;
    for (int i = 1; i < (int)cycs.size(); ++i) {
      if (cycs[i].size() < cycs[iS].size()) iS = i;
      if (cycs[i].size() >= cycs[iL].size()) iL = i;
    }
    if (iS == iL) iL = (iS == 0) ? 1 : 0;
    db bd = -1e100; int bu = -1, bv = -1;
    for (int u : cycs[iS]) {
      int nu = nx[u]; db wU = eW(u, nu);
      for (int v : cycs[iL]) {
        int nv = nx[v]; db d = eW(u, nv) + eW(v, nu) - eW(v, nv) - wU;
        if (d > bd) { bd = d; bu = u; bv = v; }
      }
    }
    if (bu == -1) return false;
    swap(nx[bu], nx[bv]); find_c();
  }
  return true;
}

bool global_patch(int rY, db estG, int* out_pi, int first_sz = 0, db gam = 0.0) {
  ScopedMod _pm(3, nullptr);
  if (M > 0 || N < 4 || rY < 3) return false;
  db invG = 1.0 / max(1.0, estG);
  auto eW = [&](int u, int v) -> db {
    db w = edge_obj(u, v, invG);
    if (gam > 0.0) {
      int ru = sm_rk[u], rv = sm_rk[v], hm = (ru + rv) >> 1;
      ll ms = min(sm_dev(u, rv), min(sm_dev(v, ru), sm_dev(u, hm) + sm_dev(v, hm)));
      w -= gam * (db)ms * invB;
    }
    return w;
  };
  vector<int> ord(N);
  if (!has_int) {
    for (int i = 0; i < N; ++i) ord[i] = sm_ord[i];
  } else {
    vector<int> freq(N, 0); vector<bool> used(N, false);
    for (int i = 0; i < N; ++i) freq[Rl[i]]++;
    for (int k = 0; k < N; ++k) {
      int ds = N - 1, acc = 0;
      for (int r = k; r < N; ++r) { acc += freq[r]; if (acc > r - k + 1) return false; if (acc == r - k + 1) { ds = r; break; } }
      int pk = -1;
      for (int si = 0; si < N; ++si) { int u = sm_ord[si]; if (!used[u] && Ll[u] <= k && Rl[u] <= ds) { pk = u; break; } }
      if (pk == -1) return false;
      ord[k] = pk; used[pk] = true; freq[Rl[pk]]--;
    }
  }
  int sz = 0;
  for (int s0 = 0; s0 < N;) {
    int s1 = (s0 == 0 && first_sz > 0) ? min(N, first_sz) : min(N, s0 + rY);
    if (has_int) {
      int me = s1;
      for (int p = s0; p < me; ++p) { int u = ord[p]; if (Ll[u] > s0 || Rl[u] < p) { me = p; break; } me = min(me, Rl[u] + 1); }
      while (me > s0 + 1) {
        bool ok = true; for (int p = s0; p < me; ++p) if (Ll[ord[p]] > s0 || Rl[ord[p]] < me - 1) { ok = false; break; }
        if (ok) break; me--;
      }
      s1 = max(s0 + 1, me);
    }
    int K = s1 - s0; const int* blk = ord.data() + s0; s0 = s1;
    if (K <= 2) { for (int k = 0; k < K; ++k) out_pi[sz++] = blk[k]; continue; }
    vector<int> nx;
    if (!cycle_patch(K, [&](int i, int j) { return eW(blk[i], blk[j]); }, nx)) {
      for (int k = 0; k < K; ++k) out_pi[sz++] = blk[k]; continue;
    }
    vector<int> tr(K); int x = 0; for (int k = 0; k < K; ++k) { tr[k] = x; x = nx[x]; }
    int bi = 0, pv = (sz > 0) ? out_pi[sz - 1] : -1; db bbr = -1e100;
    for (int k = 0; k < K; ++k) {
      int u = blk[tr[k]], v = blk[tr[(k + 1) % K]];
      db sc = -edge_obj(u, v, invG); if (pv != -1) sc += edge_obj(pv, v, invG);
      if (sc > bbr) { bbr = sc; bi = k; }
    }
    for (int k = 0; k < K; ++k) out_pi[sz++] = blk[tr[(bi + 1 + k) % K]];
  }
  return sz == N;
}

bool dag_batch_patch(int rY, db estG, int* out_pi, db gam, int sel_mode) {
  ScopedMod _pm(2, nullptr);
  if (M == 0 || N < 4 || rY < 3) return false;
  rY = min(rY, 120);
  db invG = 1.0 / max(1.0, estG);
  static int dep[MAXN], rp[MAXN], fq[MAXN]; static bool us[MAXN];
  static db dmin[MAXN];
  for (int i = 0; i < N; ++i) { dep[i] = 0; rp[i] = (int)pred[i].size(); us[i] = false; fq[i] = 0; }
  if (has_int) for (int i = 0; i < N; ++i) fq[Rl[i]]++;
  for (int idx = 0; idx < N; ++idx) {
    int u = topo_ord[idx];
    for (int v : succ[u]) dep[v] = max(dep[v], dep[u] + 1);
  }
  for (int idx = N - 1; idx >= 0; --idx) {
    int u = topo_ord[idx];
    db dm = (db)O[u] / (db)max<ll>(1, P[u]);
    for (int v : succ[u]) dm = min(dm, dmin[v]);
    dmin[u] = dm;
  }
  vector<int> av; av.reserve(N);
  int sz = 0, pv = -1;
  while (sz < N) {
    int ds = N - 1, first_dl = N, min_slack = N;
    if (has_int) {
      int acc = 0;
      for (int r = sz; r < N; ++r) {
        acc += fq[r];
        if (fq[r] > 0 && first_dl == N) first_dl = r;
        if (acc > r - sz + 1) return false;
        if (acc == r - sz + 1) { ds = r; break; }
        if (acc > 0) min_slack = min(min_slack, (r - sz + 1) - acc);
      }
    }
    av.clear();
    for (int u = 0; u < N; ++u) if (!us[u] && !rp[u] && Ll[u] <= sz && (!has_int || Rl[u] <= ds)) av.push_back(u);
    if (av.empty()) return false;
    int cap = min(rY, (int)av.size());
    if (has_int) {
      if (min_slack < 2 || first_dl - sz < 2) cap = 1;
      else cap = min(cap, min(first_dl - sz, min_slack));
    }
    if (cap <= 1) {
      int pk = -1; db bs = -1e100;
      for (int u : av) {
        if (has_int && Rl[u] > ds) continue;
        db sc = (pv != -1 ? edge_obj(pv, u, invG) : 0.0) - gam * 0.5 * invB * dmin[u] * 100.0;
        if (pk == -1 || sc > bs) { bs = sc; pk = u; }
      }
      if (pk == -1) return false;
      out_pi[sz++] = pk; us[pk] = true; if (has_int) fq[Rl[pk]]--;
      for (int v : succ[pk]) rp[v]--;
      pv = pk;
      continue;
    }
    sort(av.begin(), av.end(), [&](int a, int b) {
      if (sel_mode == 1) return (dep[a] != dep[b]) ? (dep[a] < dep[b]) : (fabs(dmin[a] - dmin[b]) > 1e-12 ? dmin[a] < dmin[b] : a < b);
      if (sel_mode == 2) {
        db ra = (db)O[a] / (db)max<ll>(1, P[a]), rb = (db)O[b] / (db)max<ll>(1, P[b]);
        return fabs(ra - rb) > 1e-12 ? ra < rb : a < b;
      }
      return fabs(dmin[a] - dmin[b]) > 1e-12 ? dmin[a] < dmin[b] : a < b;
    });
    int W = cap;
    int blk[125], ws[125], wrk[125]; ll wO[125], wP[125];
    for (int i = 0; i < W; ++i) blk[i] = av[i];
    if (W == 2) {
      int a = blk[0], b = blk[1];
      db s0 = (pv != -1 ? edge_obj(pv, a, invG) : 0.0) + edge_obj(a, b, invG) - gam * invB * (db)(O[a] * P[b]);
      db s1 = (pv != -1 ? edge_obj(pv, b, invG) : 0.0) + edge_obj(b, a, invG) - gam * invB * (db)(O[b] * P[a]);
      if (s1 > s0) swap(blk[0], blk[1]);
    } else {
      for (int i = 0; i < W; ++i) ws[i] = i;
      sort(ws, ws + W, [&](int a, int b) {
        ll l = O[blk[a]] * P[blk[b]], r = O[blk[b]] * P[blk[a]];
        return l != r ? l < r : a < b;
      });
      wO[0] = wP[0] = 0;
      for (int r = 0; r < W; ++r) { int idx = ws[r], u = blk[idx]; wrk[idx] = r; wO[r + 1] = wO[r] + O[u]; wP[r + 1] = wP[r] + P[u]; }
      auto wdev = [&](int idx, int rk) -> ll {
        int i = wrk[idx], u = blk[idx];
        if (rk > i) return (wO[rk + 1] - wO[i + 1]) * P[u] - O[u] * (wP[rk + 1] - wP[i + 1]);
        if (rk < i) return O[u] * (wP[i] - wP[rk]) - (wO[i] - wO[rk]) * P[u];
        return 0;
      };
      int K = W + 1;
      auto eW = [&](int i, int j) -> db {
        if (i < W && j < W) {
          int u = blk[i], v = blk[j]; db w = edge_obj(u, v, invG);
          if (gam > 0.0) {
            int ri = wrk[i], rj = wrk[j], hm = (ri + rj) >> 1;
            ll wms = min(wdev(i, rj), min(wdev(j, ri), wdev(i, hm) + wdev(j, hm)));
            ll dJ = max(0LL, O[u] * P[v] - O[v] * P[u]);
            w -= gam * (db)(wms / 2 + dJ) * invB;
          }
          return w;
        }
        if (i == W && j < W) return ((pv != -1) ? edge_obj(pv, blk[j], invG) : 0.0) - gam * (db)wdev(j, 0) * invB;
        if (i < W && j == W) return -gam * (db)wdev(i, W - 1) * invB;
        return 0.0;
      };
      vector<int> nx;
      if (cycle_patch(K, eW, nx)) {
        int ord_w[125], x = nx[W];
        for (int k = 0; k < W; ++k) { ord_w[k] = blk[x]; x = nx[x]; }
        for (int k = 0; k < W; ++k) blk[k] = ord_w[k];
      }
    }
    for (int k = 0; k < W; ++k) {
      int pk = blk[k];
      out_pi[sz++] = pk; us[pk] = true; if (has_int) fq[Rl[pk]]--;
      for (int v : succ[pk]) rp[v]--;
    }
    pv = out_pi[sz - 1];
  }
  return sz == N;
}

bool win_patch(State& st, int lP, int rP, db aC = 0.0, bool retry = true) {
  int W = rP - lP + 1;
  if (W < 6 || W > 110) return false;
  if (has_int) for (int k = lP; k <= rP; ++k) { int u = st.pi[k]; if (Ll[u] > lP || Rl[u] < rP) return false; }
  if (M > 0) for (int k = lP; k <= rP; ++k) for (int v : succ[st.pi[k]]) if (st.pos[v] <= rP) return false;
  int K = W + 1, uL = (lP > 0) ? st.pi[lP - 1] : -1, uR = (rP + 1 < N) ? st.pi[rP + 1] : -1;
  int blk[115], ws[115], wrk[115]; ll wO[115], wP[115];
  for (int i = 0; i < W; ++i) { blk[i] = st.pi[lP + i]; ws[i] = i; }
  sort(ws, ws + W, [&](int a, int b) {
    ll l = O[blk[a]] * P[blk[b]], r = O[blk[b]] * P[blk[a]];
    return l != r ? l < r : a < b;
  });
  wO[0] = wP[0] = 0;
  for (int r = 0; r < W; ++r) { int idx = ws[r], u = blk[idx]; wrk[idx] = r; wO[r + 1] = wO[r] + O[u]; wP[r + 1] = wP[r] + P[u]; }
  auto wdev = [&](int idx, int rk) -> ll {
    int i = wrk[idx], u = blk[idx];
    if (rk > i) return (wO[rk + 1] - wO[i + 1]) * P[u] - O[u] * (wP[rk + 1] - wP[i + 1]);
    if (rk < i) return O[u] * (wP[i] - wP[rk]) - (wO[i] - wO[rk]) * P[u];
    return 0;
  };
  db invG = 1.0 / max(1.0, (db)(zG + st.G));
  auto eW = [&](int i, int j) -> db {
    if (i < W && j < W) {
      int u = blk[i], v = blk[j]; db w = edge_obj(u, v, invG);
      if (aC > 0.0) {
        int ri = wrk[i], rj = wrk[j], hm = (ri + rj) >> 1;
        ll wms = min(wdev(i, rj), min(wdev(j, ri), wdev(i, hm) + wdev(j, hm)));
        ll dJ = max(0LL, O[u] * P[v] - O[v] * P[u]);
        w -= aC * (db)(wms / 2 + dJ) * invB;
      }
      return w;
    }
    if (i == W && j < W) return ((uL != -1) ? edge_obj(uL, blk[j], invG) : 0.0) - aC * (db)wdev(j, 0) * invB;
    if (i < W && j == W) return ((uR != -1) ? edge_obj(blk[i], uR, invG) : 0.0) - aC * (db)wdev(i, W - 1) * invB;
    return 0.0;
  };
  vector<int> nx;
  if (!cycle_patch(K, eW, nx)) return false;
  db oT = st.ts(), oL = st.ls(); int x = nx[W];
  st.begin_seg(lP, rP);
  for (int k = 0; k < W; ++k) { st.pi[lP + k] = blk[x]; x = nx[x]; }
  st.end_seg(lP, rP);
  bool over_good = false;
  if (st.C <= B) {
    db nt = st.ts(), nl = st.ls();
    if (nt > oT + 1e-13 || (fabs(nt - oT) <= 1e-13 && nl > oL + 1e-12)) { sub_st(st); return true; }
  } else if (retry && aC < 50.0 && st.ls() > oL + 1e-12) over_good = true;
  st.begin_seg(lP, rP);
  for (int i = 0; i < W; ++i) st.pi[lP + i] = blk[i];
  st.end_seg(lP, rP);
  if (over_good) return win_patch(st, lP, rP, max(2.5, aC * 3.0), false);
  return false;
}

void win_patch_pass(State& st, db tl) {
  ScopedMod _pm(1, &st);
  if (st.C > B || N < 14) return;
  db cr = (db)st.C * invB;
  vector<db> gs;
  if (cr < 0.25) gs = {0.0};
  else if (cr < 0.85) gs = {0.0, 0.8, max(1.8, learned_gam)};
  else if (cr > 0.94 && M == 0 && !has_int) gs = {max(1.0, learned_gam * 0.6), max(2.0, learned_gam), max(6.0, learned_gam * 2.5)};
  else gs = {0.8, 2.0, max(4.5, learned_gam)};
  if (M == 0 && !has_int) {
    vector<int> ws = (cr > 0.94) ? vector<int>{min(N, 56), min(N, 36), min(N, 22)}
                                 : vector<int>{min(N, 88), min(N, 56), min(N, 36)};
    for (int W : ws) {
      if (W < 6 || elapsed() >= tl) continue;
      int stp = max(8, W * 2 / 3);
      for (db aC : gs) {
        if (elapsed() >= tl) break;
        int off = r_ni(min(stp, max(1, N - W + 1)));
        for (int L = off; L + W <= N && elapsed() < tl; L += stp) win_patch(st, L, L + W - 1, aC);
        if (N > W && elapsed() < tl) win_patch(st, N - W, N - 1, aC);
      }
    }
    if (elapsed() < tl && N >= 20) {
      vector<pair<db, int>> wp; rank_weak_pos(st, wp);
      int wC = min(N, cr > 0.94 ? 28 : 48), cnt = 0; vector<int> picked;
      db w_gam = gs.back();
      for (int i = 0; i < N && cnt < 12 && elapsed() < tl; ++i) {
        int p = wp[i].second; bool ok_d = true;
        for (int prev : picked) if (abs(prev - p) < 10) { ok_d = false; break; }
        if (!ok_d) continue;
        picked.push_back(p); cnt++;
        int L = max(0, min(N - wC, p - wC / 2));
        win_patch(st, L, L + wC - 1, w_gam);
      }
    }
  } else {
    for (db aC : gs) {
      if (elapsed() >= tl) break;
      for (int L = 0; L + 7 <= N && elapsed() < tl;) {
        int lim = min(N - 1, L + 55), R = L;
        for (; R <= lim; ++R) {
          int u = st.pi[R];
          if (has_int) { if (Ll[u] > L) break; lim = min(lim, Rl[u]); if (R > lim) break; }
          if (M > 0) for (int v : succ[u]) lim = min(lim, st.pos[v] - 1);
        }
        int Re = R - 1;
        if (Re - L + 1 >= 7) { win_patch(st, L, Re, aC); L += max(4, (Re - L + 1) / 2); }
        else L++;
      }
    }
  }
}

struct InitCfg { int md_; db ac_, m3_, ns_, eg_; };

bool greedy_fwd(const InitCfg& cfg, int* out_pi) {
  static int rp[MAXN], fq[MAXN], av[MAXN]; static bool us[MAXN];
  static ll wL[MAXN], wK[MAXN]; static db kS[MAXN], aK[MAXN];
  for (int i = 0; i < N; ++i) { rp[i] = (int)pred[i].size(); us[i] = false; fq[i] = 0; }
  ll rO = 0, rP = 0; for (int i = 0; i < N; ++i) { fq[Rl[i]]++; rO += O[i]; rP += P[i]; }
  bool need_r = (cfg.md_ == 0 || cfg.md_ == 1 || cfg.ac_ > 0.0);
  if (need_r) for (int i = 0; i < N; ++i) {
    ll so = O[i], sp = P[i];
    anc_mask[i].for_each_bit([&](int a) { so += O[a]; sp += P[a]; });
    wL[i] = so; wK[i] = sp; kS[i] = (db)so / (db)max<ll>(1, sp);
  }
  db invG = 1.0 / max(1.0, cfg.eg_);
  if (cfg.md_ == 2 && cfg.m3_ > 0.0) for (int v = 0; v < N; ++v) {
    db mx = -1e9; for (int u = 0; u < N; ++u) if (u != v && !anc_mask[u].test(v)) mx = max(mx, edge_obj(u, v, invG));
    aK[v] = (mx > -1e8) ? mx : 0.0;
  }
  int pv = -1;
  for (int k = 0; k < N; ++k) {
    int ds = N - 1, acc = 0;
    for (int r = k; r < N; ++r) { acc += fq[r]; if (acc > r - k + 1) return false; if (acc == r - k + 1) { ds = r; break; } }
    int nA = 0;
    for (int u = 0; u < N; ++u) if (!us[u] && !rp[u] && Ll[u] <= k && Rl[u] <= ds) av[nA++] = u;
    if (!nA) return false;
    int pk = av[0];
    if (nA > 1) {
      if (cfg.md_ == 0) {
        db bs = 1e100;
        for (int i = 0; i < nA; ++i) {
          int u = av[i]; db rM = kS[u];
          if (M > 0) desc_mask[u].for_each_bit([&](int v) { if (!us[v] && kS[v] < rM) rM = kS[v]; });
          db sc = rM + 1e-7 * min(1e4, (db)O[u] / (db)max<ll>(1, P[u])) + 1e-7 * (db)Rl[u];
          if (pv != -1) sc -= 1e-6 * edge_obj(pv, u, invG);
          if (cfg.ns_ > 0.0) sc *= (1.0 + cfg.ns_ * (r_nd() - 0.5));
          if (sc < bs) { bs = sc; pk = u; }
        }
      } else if (cfg.md_ == 1) {
        int bR = N + 1; db bT = 1e100;
        for (int i = 0; i < nA; ++i) {
          int u = av[i]; db rM = kS[u];
          if (M > 0) desc_mask[u].for_each_bit([&](int v) { if (!us[v] && kS[v] < rM) rM = kS[v]; });
          if (cfg.ns_ > 0.0) rM *= (1.0 + cfg.ns_ * (r_nd() - 0.5));
          if (Rl[u] < bR || (Rl[u] == bR && rM < bT)) { bR = Rl[u]; bT = rM; pk = u; }
        }
      } else {
        // Global delta rX already scaled properly (no /(N-k))
        db bs = -1e100, cS = 0.5 * cfg.ac_ * invB;
        for (int i = 0; i < nA; ++i) {
          int u = av[i]; db sc = (pv != -1) ? edge_obj(pv, u, invG) : 0.0;
          if (cfg.m3_ > 0.0) sc -= cfg.m3_ * aK[u];
          if (cfg.ac_ > 0.0) {
            db rX = (db)O[u] * (db)(rP - P[u]) - (db)P[u] * (db)(rO - O[u]);
            if (M > 0) {
              db rM = kS[u];
              desc_mask[u].for_each_bit([&](int v) { if (!us[v] && kS[v] < rM) rM = kS[v]; });
              db sr = (db)O[u] / (db)max<ll>(1, P[u]);
              if (rM < sr) rX -= (sr - rM) * ((db)rP / (db)max(1, N - k)) * (db)P[u] * 0.5;
            }
            sc -= cS * rX;
          }
          int sl = Rl[u] - k; if (sl <= 2) sc += 1e-4 / (db)(sl + 1);
          if (cfg.ns_ > 0.0) sc += cfg.ns_ * (r_nd() - 0.5);
          if (sc > bs) { bs = sc; pk = u; }
        }
      }
    }
    out_pi[k] = pk; us[pk] = true; fq[Rl[pk]]--; rO -= O[pk]; rP -= P[pk];
    for (int v : succ[pk]) rp[v]--;
    if (need_r && M > 0) {
      ll oc = O[pk], pc = P[pk];
      desc_mask[pk].for_each_bit([&](int v) { if (!us[v]) { wL[v] -= oc; wK[v] -= pc; kS[v] = (db)wL[v] / (db)max<ll>(1, wK[v]); } });
    }
    pv = pk;
  }
  return true;
}

bool greedy_bwd(const InitCfg& cfg, int* out_pi) {
  static int rs[MAXN], fq[MAXN], av[MAXN]; static bool us[MAXN];
  for (int i = 0; i < N; ++i) { rs[i] = (int)succ[i].size(); us[i] = false; fq[i] = 0; }
  ll rO = 0, rP = 0; for (int i = 0; i < N; ++i) { fq[Ll[i]]++; rO += O[i]; rP += P[i]; }
  db invG = 1.0 / max(1.0, cfg.eg_); int nx = -1;
  for (int k = N - 1; k >= 0; --k) {
    int ls = 0, acc = 0;
    for (int l = k; l >= 0; --l) { acc += fq[l]; if (acc > k - l + 1) return false; if (acc == k - l + 1) { ls = l; break; } }
    int nA = 0;
    for (int u = 0; u < N; ++u) if (!us[u] && !rs[u] && Rl[u] >= k && Ll[u] >= ls) av[nA++] = u;
    if (!nA) return false;
    int pk = av[0];
    if (nA > 1) {
      db bs = -1e100, cS = 0.5 * cfg.ac_ * invB;
      for (int i = 0; i < nA; ++i) {
        int u = av[i]; db sc = (nx != -1) ? edge_obj(u, nx, invG) : 0.0;
        if (cfg.ac_ > 0.0) sc -= cS * ((db)P[u] * (db)(rO - O[u]) - (db)O[u] * (db)(rP - P[u]));
        if (cfg.ns_ > 0.0) sc += cfg.ns_ * (r_nd() - 0.5);
        if (sc > bs) { bs = sc; pk = u; }
      }
    }
    out_pi[k] = pk; us[pk] = true; fq[Ll[pk]]--; rO -= O[pk]; rP -= P[pk];
    for (int w : pred[pk]) rs[w]--;
    nx = pk;
  }
  return true;
}

bool flow_init(db estG, int* out_sm, int* out_eg, db tl) {
  if (M == 0 || N < 4) return false;
  db invG = 1.0 / max(1.0, estG);
  struct DE { int to, rev; db cap; };
  vector<char> alive(N, 1); vector<int> nds, mp(N, -1), lv, ptr; nds.reserve(N);
  int ac = N, p1 = 0, p2 = 0, pv1 = -1, pv2 = -1;
  ll tO = 0, tP = 0; for (int i = 0; i < N; ++i) { tO += O[i]; tP += P[i]; }
  vector<vector<DE>> Gf;
  auto min_pref = [&](db lam, vector<int>& sub) {
    int n = ac, S0 = n, T0 = n + 1; nds.clear();
    for (int i = 0; i < N; ++i) { if (alive[i]) { mp[i] = (int)nds.size(); nds.push_back(i); } else mp[i] = -1; }
    Gf.assign(n + 2, {});
    auto ae = [&](int u, int v, db c) { Gf[u].push_back({v, (int)Gf[v].size(), c}); Gf[v].push_back({u, (int)Gf[u].size() - 1, 0.0}); };
    db sc = 0.0;
    for (int i = 0; i < n; ++i) {
      int u = nds[i]; db w = lam * (db)P[u] - (db)O[u];
      if (w > 0.0) { ae(S0, i, w); sc += w; } else if (w < 0.0) ae(i, T0, -w);
      for (int v : succ[u]) if (mp[v] != -1) ae(mp[v], i, 1e30);
    }
    sub.clear(); if (sc <= 1e-12) return;
    db eps = max(1e-7, sc * 1e-11); lv.resize(n + 2); ptr.resize(n + 2); vector<int> q(n + 2);
    auto bfs = [&]() -> bool {
      fill(lv.begin(), lv.end(), -1); lv[S0] = 0; int qh = 0, qt = 0; q[qt++] = S0;
      while (qh < qt) { int u = q[qh++]; for (const auto& e : Gf[u]) if (e.cap > eps && lv[e.to] == -1) { lv[e.to] = lv[u] + 1; q[qt++] = e.to; } }
      return lv[T0] != -1;
    };
    auto dfs = [&](auto& self, int u, db f) -> db {
      if (u == T0) return f;
      for (int& i = ptr[u]; i < (int)Gf[u].size(); ++i) {
        auto& e = Gf[u][i];
        if (e.cap > eps && lv[e.to] == lv[u] + 1) {
          db d = self(self, e.to, min(f, e.cap));
          if (d > eps) { e.cap -= d; Gf[e.to][e.rev].cap += d; return d; }
        }
      }
      return 0.0;
    };
    while (bfs()) { fill(ptr.begin(), ptr.end(), 0); while (dfs(dfs, S0, 1e30) > eps) {} }
    for (int i = 0; i < n; ++i) if (lv[i] != -1) sub.push_back(nds[i]);
  };
  static char in_s[MAXN]; memset(in_s, 0, sizeof(in_s));
  static int d1[MAXN], d2[MAXN];
  while (ac > 0 && elapsed() < tl) {
    db rt = (db)tO / (db)max<ll>(1, tP);
    vector<int> bs, cd; bs.reserve(ac);
    for (int i = 0; i < N; ++i) if (alive[i]) bs.push_back(i);
    for (int it = 0; it < 10 && elapsed() < tl; ++it) {
      min_pref(rt * (1.0 - 1e-9), cd); if (cd.empty()) break;
      ll sO = 0, sP = 0; for (int u : cd) { sO += O[u]; sP += P[u]; }
      db nr = (db)sO / (db)max<ll>(1, sP);
      if (nr < rt - 1e-9 * max(1.0, rt)) { rt = nr; bs.swap(cd); } else break;
    }
    int sz = (int)bs.size();
    for (int u : bs) { in_s[u] = 1; d1[u] = 0; }
    for (int u : bs) for (int v : succ[u]) if (in_s[v]) d1[v]++;
    for (int u : bs) d2[u] = d1[u];
    vector<int> q1, q2; q1.reserve(sz); q2.reserve(sz);
    for (int u : bs) if (!d1[u]) { q1.push_back(u); q2.push_back(u); }
    for (int st = 0; st < sz; ++st) {
      int m1 = 0; db b1 = 1e100;
      for (int i = 0; i < (int)q1.size(); ++i) {
        int u = q1[i]; db sc = (db)O[u] / (db)max<ll>(1, P[u]) + 1e-7 * (db)Rl[u];
        if (pv1 != -1) sc -= 1e-8 * edge_obj(pv1, u, invG);
        if (sc < b1) { b1 = sc; m1 = i; }
      }
      int u0 = q1[m1]; q1[m1] = q1.back(); q1.pop_back();
      out_sm[p1++] = u0; pv1 = u0;
      for (int v : succ[u0]) if (in_s[v] && --d1[v] == 0) q1.push_back(v);
    }
    ll uO = tO, uP = tP;
    for (int st = 0; st < sz; ++st) {
      int m2 = 0; db b2 = -1e100;
      for (int i = 0; i < (int)q2.size(); ++i) {
        int u = q2[i]; db sc = (pv2 != -1 ? edge_obj(pv2, u, invG) : 0.0);
        sc -= 0.10 * invB * ((db)O[u] * (db)uP - (db)P[u] * (db)uO) + 1e-6 * (db)Rl[u];
        if (sc > b2) { b2 = sc; m2 = i; }
      }
      int u1 = q2[m2]; q2[m2] = q2.back(); q2.pop_back();
      out_eg[p2++] = u1; pv2 = u1; uO -= O[u1]; uP -= P[u1];
      for (int v : succ[u1]) if (in_s[v] && --d2[v] == 0) q2.push_back(v);
    }
    for (int u : bs) { in_s[u] = 0; alive[u] = 0; tO -= O[u]; tP -= P[u]; }
    ac -= sz;
  }
  return p1 == N && p2 == N;
}

bool feas_sa_init(int* out_pi, db tl) {
  vector<int> ind(N, 0); for (int u = 0; u < N; ++u) for (int v : succ[u]) ind[v]++;
  vector<bool> us(N, false); int pi[MAXN], pos[MAXN];
  for (int k = 0; k < N; ++k) {
    int pk = -1;
    for (int u = 0; u < N; ++u) if (!us[u] && !ind[u] && (pk == -1 || Rl[u] < Rl[pk] || (Rl[u] == Rl[pk] && Ll[u] < Ll[pk]))) pk = u;
    pi[k] = pk; pos[pk] = k; us[pk] = true; for (int v : succ[pk]) ind[v]--;
  }
  auto pen_fn = [&](const int* p, const int* pp) -> ll {
    ll iv = 0, pv = 0;
    for (int k = 0; k < N; ++k) { int u = p[k]; if (k < origL[u]) iv += origL[u] - k; else if (k > origR[u]) iv += k - origR[u]; }
    for (const auto& e : raw_edges) if (pp[e.first] >= pp[e.second]) pv += (pp[e.first] - pp[e.second] + 1);
    return pv * 20 + iv;
  };
  ll cP = pen_fn(pi, pos);
  if (!cP) { memcpy(out_pi, pi, sizeof(int) * N); return true; }
  db t0 = elapsed(), t_m = 15.0;
  for (int it = 0;; ++it) {
    if ((it & 255) == 0) { db el = elapsed(); if (el >= tl) break; t_m = 15.0 * pow(0.01, (el - t0) / max(1e-6, tl - t0)); }
    int i = r_ni(N);
    if (r_ni(4) != 0) for (int tr = 0; tr < 10; ++tr) {
      int c = r_ni(N), u = pi[c]; bool bad = (c < origL[u] || c > origR[u]);
      if (!bad) for (int v : succ[u]) if (pos[v] < c) { bad = true; break; }
      if (!bad) for (int w : pred[u]) if (pos[w] > c) { bad = true; break; }
      if (bad) { i = c; break; }
    }
    int u = pi[i], j = (r_ni(2) == 0) ? r_nr(origL[u], origR[u]) : r_ni(N);
    if (i == j) continue;
    bool sw = (r_ni(2) == 0);
    if (sw) { swap(pi[i], pi[j]); pos[pi[i]] = i; pos[pi[j]] = j; }
    else {
      if (i < j) rotate(pi + i, pi + i + 1, pi + j + 1); else rotate(pi + j, pi + i, pi + i + 1);
      for (int k = min(i, j); k <= max(i, j); ++k) pos[pi[k]] = k;
    }
    ll np = pen_fn(pi, pos);
    if (!np) { memcpy(out_pi, pi, sizeof(int) * N); return true; }
    ll d = np - cP;
    if (d <= 0 || r_nd() < exp(-(db)d / t_m)) cP = np;
    else {
      if (sw) { swap(pi[i], pi[j]); pos[pi[i]] = i; pos[pi[j]] = j; }
      else {
        if (i < j) rotate(pi + i, pi + j, pi + j + 1); else rotate(pi + j, pi + j + 1, pi + i + 1);
        for (int k = min(i, j); k <= max(i, j); ++k) pos[pi[k]] = k;
      }
    }
  }
  return false;
}

void repair_cost(State& st, db tl) {
  if (st.C <= B) { sub_st(st); return; }
  auto gpass = [&]() -> bool {
    bool ch = false;
    for (int i = 0; i < N; ++i) {
      int bJ = -1; ll bG = 0, bE = 0, bC = 0;
      for (int j = 0; j < N; ++j) if (i != j) {
        ll dg, de, dc; int a = min(i, j), b = (i < j) ? i : i - 1, c = max(i, j);
        st.d_adj(a, b, c, dg, de, dc);
        if (dc < bC && st.ok_adj(a, b, c)) { bC = dc; bG = dg; bE = de; bJ = j; }
      }
      if (bJ != -1) {
        st.do_adj_fast(min(i, bJ), (i < bJ) ? i : i - 1, max(i, bJ), bG, bE, bC);
        ch = true; if (st.C <= B) return true;
      }
    }
    for (int i = 0; i < N; ++i) {
      int bJ = -1; ll bG = 0, bE = 0, bC = 0;
      for (int j = max(i + 1, Ll[st.pi[i]]); j <= min(N - 1, Rl[st.pi[i]]); ++j) {
        ll dg, de, dc; st.d_sw2(i, j, dg, de, dc);
        if (dc < bC && st.ok_sw2(i, j)) { bC = dc; bG = dg; bE = de; bJ = j; }
      }
      if (bJ != -1) { st.do_sw2_fast(i, bJ, bG, bE, bC); ch = true; if (st.C <= B) return true; }
    }
    for (int a = 0; a < N; ++a) for (int b = a; b <= min(N - 2, a + 15); ++b)
      for (int c = b + 1; c <= min(N - 1, b + 20); ++c) {
        ll dg, de, dc; st.d_adj(a, b, c, dg, de, dc);
        if (dc < 0 && st.ok_adj(a, b, c)) { st.do_adj_fast(a, b, c, dg, de, dc); ch = true; if (st.C <= B) return true; break; }
      }
    int K = min(N, 10);
    if (K >= 2) {
      vector<int> sl(K); db dg = 1.0;
      for (int s = 0; s + K <= N; s += 4) {
        for (int t = 0; t < K; ++t) sl[t] = s + t;
        if (win_dp(st, sl, dg, true)) { ch = true; if (st.C <= B) return true; }
      }
    }
    return ch;
  };
  for (int p = 0; p < 8 && st.C > B && elapsed() < tl; ++p) if (!gpass()) break;
  if (st.C <= B) { sub_st(st); return; }
  db t0 = elapsed(), dur = max(0.02, tl - t0), t_m = max(1e-4, 0.05 * (db)(st.C - B) * invB);
  static int tmp_s[MAXN];
  for (int it = 0; st.C > B; ++it) {
    if ((it & 511) == 0) { db el = elapsed(); if (el >= tl) break; t_m = max(1e-5, 0.05 * pow(0.005, (el - t0) / dur)); }
    if ((it & 32767) == 0 && it > 0 && elapsed() < tl) { gpass(); if (st.C <= B) break; }
    int mv = r_ni(100); ll dg, de, dc;
    if (mv < 35) {
      int a = r_ni(N - 1), lA = 1 + r_ni(min(24, N - 1 - a)), b = a + lA - 1, lB = 1 + r_ni(min(32, N - 1 - b)), c = b + lB;
      st.d_adj(a, b, c, dg, de, dc); db d = (db)dc * invB;
      if ((d <= 0.0 || r_nd() < exp(-d / t_m)) && st.ok_adj(a, b, c)) st.do_adj_fast(a, b, c, dg, de, dc);
    } else if (mv < 60) {
      int i = r_ni(N), u = st.pi[i], j = r_nr(Ll[u], Rl[u]); if (i == j) continue;
      int a = min(i, j), b = (i < j) ? i : i - 1, c = max(i, j);
      st.d_adj(a, b, c, dg, de, dc); db d = (db)dc * invB;
      if ((d <= 0.0 || r_nd() < exp(-d / t_m)) && st.ok_adj(a, b, c)) st.do_adj_fast(a, b, c, dg, de, dc);
    } else if (mv < 80) {
      int i = r_ni(N), j = r_ni(N); if (i == j) continue; if (i > j) swap(i, j);
      st.d_sw2(i, j, dg, de, dc); db d = (db)dc * invB;
      if ((d <= 0.0 || r_nd() < exp(-d / t_m)) && st.ok_sw2(i, j)) st.do_sw2_fast(i, j, dg, de, dc);
    } else {
      int a = r_ni(N - 1), b = min(N - 1, a + 1 + r_ni(min(80, N - 1 - a)));
      if (st.try_topo(a, b, r_ni(2) == 0, tmp_s, dg, de, dc)) {
        db d = (db)dc * invB;
        if (d <= 0.0 || r_nd() < exp(-d / t_m)) { memcpy(st.pi + a, tmp_s, sizeof(int) * (b - a + 1)); st.upd(a, b, dg, de, dc); }
      }
    }
  }
  if (st.C <= B) sub_st(st);
}


void local_search(State& st, db tl, int max_passes = 8) {
  if (st.C > B) return;
  db cur_ls = st.ls(), totG = (db)(zG + st.G), invG = (totG > 0.0) ? (1.0 / totG) : 0.0;
  auto refresh = [&]() { double pb = cur_bts(); cur_ls = st.ls(); totG = (db)(zG + st.G); invG = (totG > 0.0) ? (1.0 / totG) : 0.0; sub_st(st); PROF.ls_mv[PROF.ls_step]++; double nb = cur_bts(); if (nb > pb + 1e-13) PROF.ls_gb_g[PROF.ls_step] += (nb - pb); };
  build_cands((db)(zG + st.G), st, max(0.35, learned_gam), true);

  auto accept_mv = [&](auto&& d_fn, auto&& ok_fn, auto&& do_fn) -> bool {
    ll dg, de, dc; d_fn(dg, de, dc); ll nc = st.C + dc;
    if (nc > B) return false;
    if (totG > 0.0 && (db)dg * invG - (db)dc * invB - 2e-6 * (db)de <= 1e-14) return false;
    db nl = log_score(st.G + dg, st.E + de, nc);
    if (nl > cur_ls + 1e-13 && ok_fn()) { do_fn(dg, de, dc); refresh(); return true; }
    return false;
  };
  auto try_adj = [&](int a, int b, int c) {
    if (a < 0 || c >= N || a > b || b >= c) return false;
    return accept_mv([&](ll& g, ll& e, ll& dc) { st.d_adj(a, b, c, g, e, dc); },
                     [&]() { return st.ok_adj(a, b, c); },
                     [&](ll g, ll e, ll dc) { st.do_adj_fast(a, b, c, g, e, dc); });
  };
  auto try_revB = [&](int a, int b, int c) {
    if (a < 0 || c >= N || a > b || b + 1 >= c) return false;
    return accept_mv([&](ll& g, ll& e, ll& dc) { st.d_revB(a, b, c, g, e, dc); },
                     [&]() { return st.ok_revB(a, b, c); },
                     [&](ll g, ll e, ll dc) { st.do_revB_fast(a, b, c, g, e, dc); });
  };
  auto try_revA = [&](int a, int b, int c) {
    if (a < 0 || c >= N || a >= b || b >= c) return false;
    return accept_mv([&](ll& g, ll& e, ll& dc) { st.d_revA(a, b, c, g, e, dc); },
                     [&]() { return st.ok_revA(a, b, c); },
                     [&](ll g, ll e, ll dc) { st.do_revA_fast(a, b, c, g, e, dc); });
  };
  auto try_nonadj = [&](int l1, int r1, int l2, int r2) {
    if (l1 < 0 || l1 > r1 || r1 + 1 >= l2 || l2 > r2 || r2 >= N) return false;
    return accept_mv([&](ll& g, ll& e, ll& dc) { st.d_nonadj(l1, r1, l2, r2, g, e, dc); },
                     [&]() { return st.ok_nonadj(l1, r1, l2, r2); },
                     [&](ll g, ll e, ll dc) { st.do_nonadj_fast(l1, r1, l2, r2, g, e, dc); });
  };
  auto or_try = [&](auto&& f) -> bool { for (int l : {1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 24}) { int r = f(l); if (r < 0) break; if (r > 0) return true; } return false; };
  auto rv_try = [&](auto&& f) -> bool {
    if (!near_sym && M > 0) return false;
    for (int l : {2, 3, 4, 6, 8, 12}) { if (!near_sym && l > 4) break; int r = f(l); if (r < 0) break; if (r > 0) return true; }
    return false;
  };

  auto best_reloc = [&](int i, ll bG0 = 0, ll bE0 = 0, ll bC0 = 0) -> bool {
    int u = st.pi[i], lo = Ll[u], hi = Rl[u];
    if (M > 0) {
      for (int ei = pred_off[u], ee = pred_off[u + 1]; ei < ee; ++ei) lo = max(lo, st.pos[pred_adj[ei]] + 1);
      for (int ei = succ_off[u], ee = succ_off[u + 1]; ei < ee; ++ei) hi = min(hi, st.pos[succ_adj[ei]] - 1);
    }
    int bJ = -1; db bG = 1e-13; ll dQ = 0, dR = 0, dCb = 0;
    for (int j = lo; j <= hi; ++j) if (j != i) {
      int a = min(i, j), b = (i < j) ? i : i - 1, c = max(i, j);
      if (i < j) { if (st.hL[j + 1] != st.hL[i + 1]) continue; }
      else { if (st.hR[i] != st.hR[j]) continue; }
      ll dg, de, dc; st.d_adj(a, b, c, dg, de, dc); ll nc = st.C + dc;
      if (nc > B) continue;
      if (totG > 0.0 && (db)(bG0 + dg) * invG - (db)(bC0 + dc) * invB - 2e-6 * (db)(bE0 + de) <= bG - 1e-14) continue;
      db nl = log_score(st.G + dg, st.E + de, nc);
      if (nl - cur_ls > bG) { bG = nl - cur_ls; bJ = j; dQ = dg; dR = de; dCb = dc; }
    }
    if (bJ == -1) return false;
    st.do_adj_fast(min(i, bJ), (i < bJ) ? i : i - 1, max(i, bJ), dQ, dR, dCb); refresh(); return true;
  };

  for (int pass = 0; pass < max_passes && elapsed() < tl; ++pass) {
    bool imp = false;

    double _ls_t0 = 0, _ls_s0 = 0;
    PROF.ls_step = 1; _ls_t0 = p_now(); _ls_s0 = st.ts();
    // 1. Best-improvement 1-node relocate
    for (int i = 0; i < N && elapsed() < tl; ++i) if (best_reloc(i)) imp = true;

    PROF.ls_t[1] += p_now() - _ls_t0; PROF.ls_st_g[1] += st.ts() - _ls_s0;
    PROF.ls_step = 2; _ls_t0 = p_now(); _ls_s0 = st.ts();
    // 2. Symmetric candidate Or-opt/3-opt + revB/revA + non-adjacent block swap
    for (int aP = 0; aP < N && elapsed() < tl; ++aP) {
      int u = st.pi[aP], kL = min(dO[u], 24), nA = (aP + 1 < N) ? st.pi[aP + 1] : -1;
      for (int ci = 0; ci < kL; ++ci) {
        int v = cO[u][ci], bP = st.pos[v];
        if (bP == aP + 1) continue;
        bool ok = false;
        if (nA != -1) {
          for (int wi = 0; wi < min(dI[nA], 16); ++wi) {
            int c = st.pos[cI[nA][wi]];
            if (aP < bP && bP <= c) { if (try_adj(aP + 1, bP - 1, c)) { ok = true; break; } }
            else if (bP <= c && c < aP) { if (try_adj(bP, c, aP)) { ok = true; break; } }
          }
          if (ok) { imp = true; break; }
        }
        if (bP > 0) {
          int pB = st.pi[bP - 1];
          for (int zi = 0; zi < min(dO[pB], 16); ++zi) {
            int c = st.pos[cO[pB][zi]] - 1;
            if (aP < bP && bP <= c) { if (try_adj(aP + 1, bP - 1, c)) { ok = true; break; } }
            else if (bP <= c && c < aP) { if (try_adj(bP, c, aP)) { ok = true; break; } }
          }
          if (ok) { imp = true; break; }
        }
        if (aP < bP) {
          ok = or_try([&](int l) { int c = bP + l - 1; return (c >= N) ? -1 : (int)try_adj(aP + 1, bP - 1, c); }) ||
               or_try([&](int l) { int d = aP - l + 1; return (d < 0) ? -1 : (int)try_adj(d, aP, bP - 1); }) ||
               rv_try([&](int l) { int b = bP - l; return (b <= aP) ? -1 : (int)try_revB(aP + 1, b, bP); }) ||
               rv_try([&](int l) { int b = aP + l - 1; return (b >= bP - 1) ? -1 : (int)try_revA(aP, b, bP - 1); });
        } else {
          ok = or_try([&](int l) { int c = bP + l - 1; return (c >= aP) ? -1 : (int)try_adj(bP, c, aP); }) ||
               or_try([&](int l) { int d = aP - l + 1; return (d <= bP) ? -1 : (int)try_adj(bP, d - 1, aP); }) ||
               rv_try([&](int l) { int c = aP + l - 1; return (c >= N) ? -1 : (int)try_revB(bP, aP - 1, c); }) ||
               rv_try([&](int l) { int d = bP - l + 1; return (d < 0) ? -1 : (int)try_revA(d, bP, aP); });
        }
        if (ok) { imp = true; break; }
        if (ci < 12) {
          if (bP > aP + 2) {
            for (int l1 = 1; l1 <= 3 && !ok; ++l1) if (aP + l1 + 1 < bP)
              for (int l2 = 1; l2 <= 3; ++l2) if (bP + l2 - 1 < N && try_nonadj(aP + 1, aP + l1, bP, bP + l2 - 1)) { ok = true; break; }
          } else if (bP + 2 < aP) {
            for (int l2 = 1; l2 <= 3 && !ok; ++l2) if (bP + l2 < aP)
              for (int l1 = 1; l1 <= 3; ++l1) if (aP + l1 < N && try_nonadj(bP, bP + l2 - 1, aP + 1, aP + l1)) { ok = true; break; }
          }
          if (ok) { imp = true; break; }
        }
      }
      if (aP > 0 && elapsed() < tl) {
        for (int wi = 0; wi < min(dI[u], 14); ++wi) {
          int w = cI[u][wi], bP = st.pos[w]; if (bP == aP - 1) continue;
          bool ok = (bP < aP - 1)
            ? or_try([&](int l) { int d = bP - l + 1; return (d < 0) ? -1 : (int)try_adj(d, bP, aP - 1); })
            : (or_try([&](int l) { int c = bP + l - 1; return (c >= N) ? -1 : (int)try_adj(aP, bP - 1, c); }) ||
               or_try([&](int l) { int b = aP + l - 1; return (b >= bP) ? -1 : (int)try_adj(aP, b, bP); }));
          if (ok) { imp = true; break; }
        }
      }
    }

    PROF.ls_t[2] += p_now() - _ls_t0; PROF.ls_st_g[2] += st.ts() - _ls_s0;
    PROF.ls_step = 3; _ls_t0 = p_now(); _ls_s0 = st.ts();
    // 3. 2-node swap
    for (int i = 0; i < N && elapsed() < tl; ++i) {
      int a = st.pi[i], bJ = -1, jL = min(N - 1, Rl[a]); db bG = 1e-13; ll dQ = 0, dR = 0, dCb = 0;
      for (int j = max(i + 1, Ll[a]); j <= jL; ++j) {
        int b = st.pi[j]; if (i < Ll[b] || i > Rl[b]) continue;
        ll dg, de, dc; st.d_sw2(i, j, dg, de, dc); ll nc = st.C + dc; if (nc > B) continue;
        if (totG > 0.0 && (db)dg * invG - (db)dc * invB - 2e-6 * (db)de <= bG - 1e-14) continue;
        db nl = log_score(st.G + dg, st.E + de, nc);
        if (nl - cur_ls > bG && st.ok_sw2(i, j)) { bG = nl - cur_ls; bJ = j; dQ = dg; dR = de; dCb = dc; }
      }
      if (bJ != -1) { st.do_sw2_fast(i, bJ, dQ, dR, dCb); refresh(); imp = true; }
    }

    PROF.ls_t[3] += p_now() - _ls_t0; PROF.ls_st_g[3] += st.ts() - _ls_s0;
    PROF.ls_step = 4; _ls_t0 = p_now(); _ls_s0 = st.ts();
    // 4. 2-opt segment reversal
    for (int l = 0; l + 2 < N && elapsed() < tl; ++l) {
      int u0 = st.pi[l], u1 = st.pi[l + 1], bR = -1, rL = min(N - 1, Rl[u0]);
      if (M > 0) rL = min(rL, l + 44);
      if (rL < l + 2) continue;
      db bG = 1e-13; ll dQ = 0, dR = 0, dCb = 0;
      ll aG = (ll)ESR[u1][u0].s - ESR[u0][u1].s, aE = (ll)ESR[u1][u0].r - ESR[u0][u1].r;
      ll sO = O[u0] + O[u1], sP = P[u0] + P[u1], sumOP = O[u0] * P[u0] + O[u1] * P[u1], vF = P[u1] * O[u0];
      for (int r = l + 2; r <= rL; ++r) {
        int pv = st.pi[r - 1], ur = st.pi[r];
        aG += (ll)ESR[ur][pv].s - ESR[pv][ur].s; aE += (ll)ESR[ur][pv].r - ESR[pv][ur].r;
        vF += P[ur] * sO; sO += O[ur]; sP += P[ur]; sumOP += O[ur] * P[ur];
        if (r < Ll[u0] || l < Ll[ur] || l > Rl[ur]) continue;
        ll dg = aG, de = aE;
        if (l > 0) { int pl = st.pi[l - 1]; dg += (ll)ESR[pl][ur].s - ESR[pl][u0].s; de += (ll)ESR[pl][ur].r - ESR[pl][u0].r; }
        if (r + 1 < N) { int pr = st.pi[r + 1]; dg += (ll)ESR[u0][pr].s - ESR[ur][pr].s; de += (ll)ESR[u0][pr].r - ESR[ur][pr].r; }
        ll dc = sO * sP - sumOP - 2 * vF; ll nc = st.C + dc; if (nc > B) continue;
        if (totG > 0.0 && (db)dg * invG - (db)dc * invB - 2e-6 * (db)de <= bG - 1e-14) continue;
        db nl = log_score(st.G + dg, st.E + de, nc);
        if (nl - cur_ls > bG && st.ok_rev(l, r)) { bG = nl - cur_ls; bR = r; dQ = dg; dR = de; dCb = dc; }
      }
      if (bR != -1) { st.do_rev_fast(l, bR, dQ, dR, dCb); refresh(); imp = true; }
    }

    PROF.ls_t[4] += p_now() - _ls_t0; PROF.ls_st_g[4] += st.ts() - _ls_s0;
    PROF.ls_step = 5; _ls_t0 = p_now(); _ls_s0 = st.ts();
    // 5. Bounded small block relocate
    for (int a = 0; a + 2 < N && elapsed() < tl; ++a) {
      bool fd = false;
      for (int b = a; b <= min(N - 2, a + 5) && !fd; ++b)
        for (int c = b + 1; c <= min(N - 1, b + 6); ++c)
          if (!(b == a && c == b + 1) && try_adj(a, b, c)) { imp = true; fd = true; break; }
    }

    PROF.ls_t[5] += p_now() - _ls_t0; PROF.ls_st_g[5] += st.ts() - _ls_s0;
    PROF.ls_step = 6; _ls_t0 = p_now(); _ls_s0 = st.ts();
    // 6. Candidate-guided 4-opt Double-Bridge when stalled
    if (!imp && N >= 8 && elapsed() < tl) {
      static constexpr int P4A[4] = {1, 3, 0, 2}, P4B[4] = {2, 0, 3, 1};
      vector<pair<db, int>> wk; wk.reserve(N);
      for (int k = 0; k + 1 < N; ++k) wk.push_back({edge_obj(st.pi[k], st.pi[k + 1], invG), k});
      int nw = min((int)wk.size(), 22);
      if ((int)wk.size() > nw) nth_element(wk.begin(), wk.begin() + nw, wk.end());
      sort(wk.begin(), wk.begin() + nw);
      bool db_ok = [&]() -> bool {
        for (int i1 = 0; i1 < nw && elapsed() < tl; ++i1) {
          for (int i2 = i1 + 1; i2 < nw; ++i2) {
            int e1 = min(wk[i1].second, wk[i2].second), e3 = max(wk[i1].second, wk[i2].second);
            if (e3 - e1 < 3 || e3 - e1 > 90) continue;
            for (int lA : {1, 2, 4}) {
              int a0 = e1 - lA + 1; if (a0 < 0) continue;
              for (int lB : {1, 2, 3}) {
                int b1 = e1 + lB; if (b1 >= e3) continue;
                for (int lD : {1, 2, 4}) {
                  int d1 = e3 + lD; if (d1 >= N) continue;
                  int bl[4] = {a0, e1 + 1, b1 + 1, e3 + 1}, br[4] = {e1, b1, e3, d1};
                  for (int pt = 0; pt < 2; ++pt) {
                    const int* prm = pt ? P4B : P4A;
                    if (accept_mv([&](ll& g, ll& e, ll& dc) { st.d_4opt(bl, br, prm, g, e, dc); },
                                  [&]() { return st.ok_4opt(bl, br, prm); },
                                  [&](ll g, ll e, ll dc) { st.do_4opt_fast(bl, br, prm, g, e, dc); })) return true;
                  }
                }
              }
            }
          }
        }
        return false;
      }();
      if (db_ok) imp = true;
      for (int i1 = 0; i1 < min(nw, 18) && !db_ok && elapsed() < tl; ++i1) {
        int e1 = wk[i1].second, u1 = st.pi[e1];
        for (int ci = 0; ci < min(dO[u1], 6) && !db_ok; ++ci) {
          int q1 = st.pos[cO[u1][ci]];
          if (q1 > e1 + 3) {
            for (int w1 : {2, 4, 8, 12}) {
              int r1 = e1 + w1; if (r1 + 2 > q1 || db_ok) break;
              for (int w2 : {2, 4, 8, 12}) {
                int r2 = q1 + w2 - 1; if (r2 >= N) break;
                if (try_nonadj(e1 + 1, r1, q1, r2)) { imp = db_ok = true; break; }
              }
            }
          }
        }
      }
    }

    PROF.ls_t[6] += p_now() - _ls_t0; PROF.ls_st_g[6] += st.ts() - _ls_s0;
    PROF.ls_step = 7; _ls_t0 = p_now(); _ls_s0 = st.ts();
    // 7. Variable-depth Ejection Chain (depth-2 compound relocate) when stalled
    if (!imp && N >= 6 && elapsed() < tl) {
      vector<pair<db, int>> nsc; rank_weak_pos(st, nsc);
      int lim = min(N, 32);
      bool ej_ok = false;
      for (int ni = 0; ni < lim && !ej_ok && elapsed() < tl; ++ni) {
        int i = nsc[ni].second, u = st.pi[i], cj[8], nj = 0;
        for (int ci = 0; ci < min(dO[u], 4) && nj < 4; ++ci) { int p = st.pos[cO[u][ci]], j = (i < p) ? p - 1 : p; if (j != i && j >= Ll[u] && j <= Rl[u]) cj[nj++] = j; }
        for (int wi = 0; wi < min(dI[u], 4) && nj < 6; ++wi) { int p = st.pos[cI[u][wi]], j = (i < p) ? p : p + 1; if (j != i && j >= Ll[u] && j <= Rl[u]) cj[nj++] = j; }
        for (int ji = 0; ji < nj && !ej_ok; ++ji) {
          int j_1 = cj[ji], a1 = min(i, j_1), b1 = (i < j_1) ? i : i - 1, c1 = max(i, j_1);
          if (a1 > b1 || b1 >= c1) continue;
          ll dg1, de1, dc1; st.d_adj(a1, b1, c1, dg1, de1, dc1);
          if ((db)(st.C + dc1) > (db)B * 1.015) continue;
          if (log_score(st.G + dg1, st.E + de1, st.C + dc1) < cur_ls - 0.008) continue;
          if (!st.ok_adj(a1, b1, c1)) continue;
          int lB1 = c1 - b1;
          st.do_adj_fast(a1, b1, c1, dg1, de1, dc1);
          int prb[6] = {i - 1, i, i + 1, j_1 - 1, j_1, j_1 + 1};
          for (int pk = 0; pk < 6 && !ej_ok; ++pk) {
            int i2 = prb[pk];
            if (i2 >= 0 && i2 < N && i2 != j_1 && best_reloc(i2, dg1, de1, dc1)) { imp = true; ej_ok = true; }
          }
          if (!ej_ok) st.do_adj_fast(a1, a1 + lB1 - 1, c1, -dg1, -de1, -dc1);
        }
      }
    }

    PROF.ls_t[7] += p_now() - _ls_t0; PROF.ls_st_g[7] += st.ts() - _ls_s0;
    if (!imp) break;
  }
}

void dp_pass(State& st, db tl, bool full = true) {
  if (st.C > B || N < 3) return;
  int K = min(N, (N <= 180) ? 11 : 10), stp = full ? 3 : 5;
  vector<int> sl(K); bool any = true;
  db t0 = elapsed(), t_half = full ? (t0 + (tl - t0) * 0.65) : tl;
  for (int sw = 0; sw < (full ? 2 : 1) && any && elapsed() < t_half; ++sw) {
    any = false; int s0 = (sw == 0) ? r_ni(max(1, N - K + 1)) : 0;
    for (int s = s0; s + K <= N && elapsed() < t_half; s += stp) { for (int t = 0; t < K; ++t) sl[t] = s + t; if (win_dp(st, sl, learned_gam)) any = true; }
    for (int s = 0; s < s0 && s + K <= N && elapsed() < t_half; s += stp) { for (int t = 0; t < K; ++t) sl[t] = s + t; if (win_dp(st, sl, learned_gam)) any = true; }
    if (N > K && elapsed() < t_half) { for (int t = 0; t < K; ++t) sl[t] = N - K + t; if (win_dp(st, sl, learned_gam)) any = true; }
  }
  if (full && N >= 14 && elapsed() < tl) {
    vector<pair<db, int>> qS; rank_weak_pos(st, qS);
    int r_blk = min(24, max(8, N / 16));
    for (int r = 0; r < r_blk && elapsed() < tl; ++r) {
      int s1 = (r < 10) ? max(0, min(N - 5, qS[r_ni(min(N, 40))].second - 2)) : r_ni(N - 5);
      int s2 = (r < 10) ? max(0, min(N - 5, qS[r_ni(min(N, 40))].second - 2)) : r_ni(N - 5);
      if (abs(s1 - s2) < 6) continue; if (s1 > s2) swap(s1, s2);
      sl.clear(); for (int t = 0; t < 5; ++t) sl.push_back(s1 + t); for (int t = 0; t < 5; ++t) sl.push_back(s2 + t);
      win_dp(st, sl, learned_gam);
    }
  }
}

void est_temps(const State& st, db acc0, db acc1, db& T0, db& T1, db& med_out) {
  db gam_l = (st.C > 0.96 * B) ? 2.0 : 1.0;
  auto ev = [&](ll g, ll e, ll c) -> db {
    db v = log_score(g, e, c);
    if (c > B) v -= gam_l * (db)(c - B) * invB;
    return v;
  };
  db base = ev(st.G, st.E, st.C);
  vector<db> us; us.reserve(768);
  int n_tot = 0;
  for (int t = 0; t < 3500 && (int)us.size() < 700; ++t) {
    n_tot++;
    int mv = r_ni(10); ll dg, de, dc;
    if (mv < 6) {
      int aP = r_ni(N), u = st.pi[aP]; bool outg = (r_ni(2) == 0); int cs = outg ? dO[u] : dI[u];
      if (!cs) { outg = !outg; cs = outg ? dO[u] : dI[u]; if (!cs) continue; }
      uint64_t rq = r_nx();
      int idx = (r_ni(3) != 0) ? (int)(((((rq & 0xFFFFFFULL) * ((rq >> 24) & 0xFFFFFFULL)) >> 24) * (uint64_t)cs) >> 24) : r_ni(cs);
      int v = outg ? cO[u][idx] : cI[u][idx], bP = st.pos[v];
      int len = 1 + r_ni(min(12, N - 1)), a = -1, b = -1, c = -1;
      if (outg) {
        if (bP == aP + 1) continue;
        if (aP < bP) { a = aP + 1; b = bP - 1; c = min(N - 1, bP + len - 1); }
        else { a = bP; b = min(aP - 1, bP + len - 1); c = aP; }
      } else {
        if (bP == aP - 1) continue;
        if (bP < aP - 1) { a = max(0, bP - len + 1); b = bP; c = aP - 1; }
        else { a = aP; b = bP - 1; c = min(N - 1, bP + len - 1); }
      }
      if (a < 0 || c >= N || a > b || b >= c || !st.ok_adj(a, b, c)) continue;
      st.d_adj(a, b, c, dg, de, dc);
    } else if (mv < 9) {
      int i = r_ni(N), u = st.pi[i], lo = Ll[u], hi = Rl[u];
      if (M > 0) {
        for (int ei = pred_off[u], ee = pred_off[u + 1]; ei < ee; ++ei) lo = max(lo, st.pos[pred_adj[ei]] + 1);
        for (int ei = succ_off[u], ee = succ_off[u + 1]; ei < ee; ++ei) hi = min(hi, st.pos[succ_adj[ei]] - 1);
      }
      if (lo >= hi) continue;
      int j = -1, rt = r_ni(3);
      if (rt == 0) {
        if (r_ni(2) == 0 && dO[u] > 0) { int v = cO[u][r_ni(dO[u])]; j = st.pos[v] - (i < st.pos[v] ? 1 : 0); }
        else if (dI[u] > 0) { int w = cI[u][r_ni(dI[u])]; j = st.pos[w] + (i > st.pos[w] ? 1 : 0); }
      }
      if (j < 0) {
        if (rt <= 1) { int sp = max(8, N / 10); j = r_nr(max(lo, i - sp), min(hi, i + sp)); }
        else j = r_nr(lo, hi);
      }
      if (j < lo || j > hi || j == i) continue;
      int a = min(i, j), b = (i < j) ? i : i - 1, c = max(i, j);
      if (i < j) { if (st.hL[j + 1] != st.hL[i + 1]) continue; } else { if (st.hR[i] != st.hR[j]) continue; }
      if (!st.ok_adj(a, b, c)) continue;
      st.d_adj(a, b, c, dg, de, dc);
    } else {
      int i = r_ni(N), a = st.pi[i], lo = Ll[a], hi = Rl[a];
      if (M > 0) {
        for (int ei = pred_off[a], ee = pred_off[a + 1]; ei < ee; ++ei) lo = max(lo, st.pos[pred_adj[ei]] + 1);
        for (int ei = succ_off[a], ee = succ_off[a + 1]; ei < ee; ++ei) hi = min(hi, st.pos[succ_adj[ei]] - 1);
      }
      if (lo >= hi) continue;
      int sp = max(6, N / 10);
      int j = (r_ni(2) == 0) ? r_nr(max(lo, i - sp), min(hi, i + sp)) : r_nr(lo, hi);
      if (j == i) continue;
      if (i > j) swap(i, j);
      if (!st.ok_sw2(i, j)) continue;
      st.d_sw2(i, j, dg, de, dc);
    }
    if ((db)(st.C + dc) > (db)B * 1.015) continue;
    db d = ev(st.G + dg, st.E + de, st.C + dc) - base;
    if (d < -1e-12) us.push_back(-d);
  }
  if (us.empty()) {
    med_out = max(0.001, 50000.0 / max(100000.0, (db)(zG + st.G)));
    T0 = 0.35 * med_out; T1 = 0.005 * med_out;
    return;
  }
  sort(us.begin(), us.end());
  med_out = max(1e-5, min(0.05, us[us.size() / 4]));
  acc0 = min(0.15, max(0.0005, acc0));
  acc1 = min(acc0 * 0.10, max(1e-6, acc1));
  auto solve_T = [&](db tgt_acc) -> db {
    db tgt = tgt_acc * (db)max(1, n_tot);
    if ((db)us.size() <= tgt) return max(1e-5, us.back() * 2.0);
    db lo = 1e-8, hi = max(1.0, us.back() * 4.0);
    for (int it = 0; it < 38; ++it) {
      db mid = sqrt(lo * hi), invM = 1.0 / mid, s = 0.0;
      for (db u : us) {
        db z = u * invM;
        if (z < 35.0) s += exp(-z);
        else break;
      }
      if (s < tgt) lo = mid; else hi = mid;
    }
    return hi;
  };
  T0 = solve_T(acc0);
  T1 = solve_T(acc1);
  if (T1 > T0 * 0.15) T1 = T0 * 0.15;
  if (T1 < 1e-8) T1 = 1e-8;
  if (T0 < T1 * 2.0) T0 = T1 * 2.0;
}

void sa_run(State& st, db dur, db aU, db aT, db init_pen = 6.0) {
  db t0 = elapsed(), t_end = t0 + dur;
  if (dur <= 0.005 || N <= 2) return;
  db pen = max(init_pen, learned_gam);
  auto cand_gam = [&]() -> db { return (st.C > 0.94 * B) ? max(1.0, learned_gam) : 1.0; };
  build_cands((db)(zG + st.G), st, cand_gam(), true);
  db med = 0.001, T0 = 0.001, T1 = 1e-6;
  est_temps(st, aU, aT, T0, T1, med);
  db log_r = log(T1 / T0), t_m = T0, invT = 1.0 / t_m;
  db totG = 0.0, invG = 0.0, logG = -40.0, avg_eo = 0.0;
  auto upd_g = [&]() {
    totG = (db)(zG + st.G); invG = (totG > 0.0) ? (1.0 / totG) : 0.0; logG = (totG > 0.0) ? log(totG) : -40.0;
    avg_eo = ((db)st.G * invG - 2e-6 * (db)st.E) / (db)max(1, N - 1);
  };
  upd_g();
  uint64_t cur_it = 0, last_gb_it = 0;
  auto rec = [&]() {
    if (st.C <= B && (!b_ok || logG - (db)st.C * invB - 2e-6 * (db)st.E > b_ls - 1e-11)) {
      if (sub_st(st) || st.ls() > b_ls - 1e-11) last_gb_it = cur_it;
    }
  };

  static db lut[2050]; static bool linit = false;
  if (!linit) { for (int i = 0; i <= 2048; ++i) lut[i] = exp(-(db)i / 128.0); linit = true; }
  auto acc = [&](ll dg, ll de, ll dc) -> int {
    db fE;
    if (totG > 0.0) {
      db x = (db)dg * invG;
      if (fabs(x) < 0.05) fE = x * (1.0 + x * (-0.5 + x * ((1.0 / 3.0) + x * (-0.25 + 0.2 * x))));
      else { ll vY = zG + st.G + dg; fE = (vY > 0 ? log((db)vY) : -40.0) - logG; }
    } else { ll vY = zG + st.G + dg; fE = (vY > 0 ? log((db)vY) : -40.0) - logG; }
    db d = fE - (db)dc * invB - 2e-6 * (db)de;
    if (st.C > B) { db ov = (db)(st.C - B) * invB; d += pen * ov + 30.0 * pen * ov * ov; }
    ll nc = st.C + dc;
    if (nc > B) { db ov = (db)(nc - B) * invB; d -= pen * ov + 30.0 * pen * ov * ov; }
    if (d > 1e-15) return 2;
    if (d >= 0.0) return 1;
    db ea = d * invT; if (ea < -15.5) return 0;
    return (r_nd() < lut[(int)(-ea * 128.0)]) ? 1 : 0;
  };

  static int tmp_s[MAXN]; db bw[7], wt[7]; int tr_c[7] = {0}, ok_c[7] = {0}, cdf[7];
  int _dec = 0;
  auto ack = [&](int op, int ac) { double pb = cur_bts(); upd_g(); rec(); ok_c[op] += (ac == 2 ? 3 : 1); PROF.sa_ac[op]++; PROF.sa_dec_ac[_dec]++; if (ac == 2) PROF.sa_st[op]++; double nb = cur_bts(); if (nb > pb + 1e-13) { PROF.sa_gb[op]++; PROF.sa_gain[op] += (nb - pb); PROF.sa_dec_gb[_dec]++; PROF.sa_dec_gain[_dec] += (nb - pb); } };
  if (M > 0) { db p[7] = {42, 24, 14, 7, 1, 6, 6}; memcpy(bw, p, sizeof(p)); }
  else if (very_sym) { db p[7] = {36, 20, 11, 6, 2, 16, 9}; memcpy(bw, p, sizeof(p)); }
  else { db p[7] = {45, 24, 12, 7, 1, 7, 4}; memcpy(bw, p, sizeof(p)); }
  memcpy(wt, bw, sizeof(wt));
  auto rcdf = [&]() { db sw = 0; for (int m = 0; m < 7; ++m) sw += wt[m]; db aw = 0; for (int m = 0; m < 7; ++m) { aw += wt[m]; cdf[m] = (m == 6) ? 1024 : (int)(aw * 1024.0 / sw + 0.5); } };
  rcdf();

  double _sa_t0 = p_now();
  for (uint64_t it = 0;; ++it) {
    cur_it = it;
    if ((it & 511) == 0) {
      db now = elapsed(); if (now >= t_end) break;
      db p = (now - t0) / dur; _dec = min(9, max(0, (int)(p * 10.0))); t_m = T0 * exp(log_r * p); invT = 1.0 / t_m;
      if (st.C > B) {
        db ov = (db)(st.C - B) * invB;
        db fc = (p < 0.80) ? (1.05 + min(0.35, 8.0 * ov)) : (1.12 + min(0.50, 12.0 * ov));
        pen = min((p < 0.80 ? 800.0 : 5000.0), pen * fc);
      } else {
        db fp = (p > 0.90) ? max(6.0, learned_gam) : (p > 0.80 ? 2.5 : 1.0);
        pen = max(fp, pen * 0.94);
      }
      if (st.C > 0.96 * B) learned_gam = min(40.0, 0.90 * learned_gam + 0.10 * (1.0 + min(pen, 40.0)));
      else if (st.C < 0.92 * B) learned_gam = max(1.0, learned_gam * 0.95);
      if ((it & 16383) == 0 && it > 0) {
        if (p > 0.12 && p < 0.88 && b_ok) {
          db sls = st.ls();
          if ((st.C <= B && sls < b_ls - max(0.04, 10.0 * med)) ||
              (it - last_gb_it > 600000ULL && p > 0.25 && p < 0.80 && sls < b_ls - max(0.015, 4.0 * med))) {
            st.init(b_pi); upd_g(); last_gb_it = it;
          }
        }
        db rt[7], sr = 0; for (int m = 0; m < 7; ++m) { rt[m] = (db)(ok_c[m] + 2) / (db)(tr_c[m] + 40); sr += rt[m]; }
        db ar = max(1e-6, sr / 7.0);
        for (int m = 0; m < 7; ++m) {
          wt[m] = max(max(1.0, 0.40 * bw[m]), min(min(58.0, 2.2 * bw[m]), 0.75 * wt[m] + 0.25 * bw[m] * (0.45 + 1.1 * (rt[m] / ar))));
          tr_c[m] >>= 1; ok_c[m] >>= 1;
        }
        rcdf();
      }
      if ((it & 131071) == 0 && it > 0) { build_cands((db)(zG + st.G), st, cand_gam(), false); upd_g(); }
    }
    int mv = r_ni(1024), op = 0; while (op < 6 && mv >= cdf[op]) ++op;
    tr_c[op]++; PROF.sa_it++; PROF.sa_tr[op]++; PROF.sa_dec_tr[_dec]++; ll dg, de, dc;
    auto mv_sa = [&](auto&& d_fn, auto&& ok_fn, auto&& ap_fn) {
      d_fn(); int ac = acc(dg, de, dc); if (ac && ok_fn()) { ap_fn(); ack(op, ac); }
    };
    auto adj_sa = [&](int a, int b, int c) {
      mv_sa([&]() { st.d_adj(a, b, c, dg, de, dc); }, [&]() { return st.ok_adj(a, b, c); }, [&]() { st.do_adj_fast(a, b, c, dg, de, dc); });
    };
    if (op == 0) {
      int aP = r_ni(N), u = st.pi[aP]; bool outg = (r_ni(2) == 0); int cs = outg ? dO[u] : dI[u];
      if (!cs) { outg = !outg; cs = outg ? dO[u] : dI[u]; if (!cs) continue; }
      uint64_t rq = r_nx();
      int idx = (r_ni(3) != 0) ? (int)(((((rq & 0xFFFFFFULL) * ((rq >> 24) & 0xFFFFFFULL)) >> 24) * (uint64_t)cs) >> 24) : r_ni(cs);
      int v = outg ? cO[u][idx] : cI[u][idx], bP = st.pos[v];
      if ((outg && bP == aP + 1) || (!outg && bP == aP - 1)) continue;
      int a = -1, b = -1, c = -1;
      if (outg) {
        int sM = r_ni(10);
        if (sM < 5) {
          bool ok = false;
          if (r_ni(2) == 0 && aP + 1 < N) {
            int nA = st.pi[aP + 1], nI = min(dI[nA], 14);
            if (nI > 0) { int cP = st.pos[cI[nA][r_ni(nI)]]; if (aP < bP && bP <= cP) { a = aP + 1; b = bP - 1; c = cP; ok = true; } else if (bP <= cP && cP < aP) { a = bP; b = cP; c = aP; ok = true; } }
          }
          if (!ok && bP > 0) {
            int pB = st.pi[bP - 1], nO = min(dO[pB], 14);
            if (nO > 0) { int cP = st.pos[cO[pB][r_ni(nO)]] - 1; if (aP < bP && bP <= cP) { a = aP + 1; b = bP - 1; c = cP; ok = true; } else if (bP <= cP && cP < aP) { a = bP; b = cP; c = aP; ok = true; } }
          }
          if (!ok) sM = 6;
        }
        if (sM >= 5 && sM < 8) {
          int cL = (aP < bP) ? min(N - 1, bP + 32) : (aP - 1), cP = bP;
          ll mO = (aP < bP) ? (st.pO[bP] - st.pO[aP + 1]) : (st.pO[aP + 1] - st.pO[bP]);
          ll mP = (aP < bP) ? (st.pP[bP] - st.pP[aP + 1]) : (st.pP[aP + 1] - st.pP[bP]);
          while (cP < cL) {
            int x = st.pi[cP], y = st.pi[cP + 1];
            db eo = (db)S[x][y] * invG - 2e-6 * (db)R[x][y];
            db g_est = (st.C > 0.96 * B) ? max(1.0, learned_gam) : 1.0;
            db sc_step = (aP < bP) ? ((db)(O[y] * mP - P[y] * mO) * invB * g_est) : ((db)(P[y] * mO - O[y] * mP) * invB * g_est);
            if (eo - sc_step * 0.25 < avg_eo) break;
            cP++;
          }
          if (aP < bP) { a = aP + 1; b = bP - 1; c = cP; } else if (cP < aP) { a = bP; b = cP; c = aP; }
        }
        if (a == -1) {
          int len = 1 + r_ni(min((r_ni(5) != 0) ? 14 : 48, N - 1));
          if (aP < bP) { if (r_ni(2) == 0) { a = aP + 1; b = bP - 1; c = min(N - 1, bP + len - 1); } else { a = max(0, aP - len + 1); b = aP; c = bP - 1; } }
          else { if (r_ni(2) == 0) { a = bP; b = min(aP - 1, bP + len - 1); c = aP; } else { int d = max(bP + 1, aP - len + 1); a = bP; b = d - 1; c = aP; } }
        }
      } else {
        int sM = r_ni(10);
        if (sM < 5) {
          if (bP < aP - 1) {
            int d = -1;
            if (r_ni(2) == 0 && bP + 1 < N) {
              int nB = st.pi[bP + 1], nI = min(dI[nB], 14);
              if (nI > 0) d = st.pos[cI[nB][r_ni(nI)]] + 1;
            } else if (aP > 0) {
              int pA = st.pi[aP - 1], nO = min(dO[pA], 14);
              if (nO > 0) d = st.pos[cO[pA][r_ni(nO)]];
            }
            if (d >= 0 && d <= bP) { a = d; b = bP; c = aP - 1; }
          } else if (aP < bP) {
            int d = -1;
            if (r_ni(2) == 0 && aP > 0) {
              int pA = st.pi[aP - 1], nO = min(dO[pA], 14);
              if (nO > 0) d = st.pos[cO[pA][r_ni(nO)]] - 1;
            } else if (bP + 1 < N) {
              int nB = st.pi[bP + 1], nI = min(dI[nB], 14);
              if (nI > 0) d = st.pos[cI[nB][r_ni(nI)]];
            }
            if (d >= aP && d < bP) { a = aP; b = d; c = bP; }
          }
        }
        if (a == -1) {
          int len = 1 + r_ni(min((r_ni(5) != 0) ? 14 : 48, N - 1));
          if (bP < aP - 1) { if (r_ni(2) == 0) { a = max(0, bP - len + 1); b = bP; c = aP - 1; } else { a = bP + 1; b = aP - 1; c = min(N - 1, aP + len - 1); } }
          else { if (r_ni(2) == 0) { a = aP; b = bP - 1; c = min(N - 1, bP + len - 1); } else { a = aP; b = min(bP - 1, aP + len - 1); c = bP; } }
        }
      }
      if (a < 0 || c >= N || a > b || b >= c) continue;
      if (a + (c - b) > Rl[st.pi[a]] || c - (b - a + 1) < Ll[st.pi[c]]) continue;
      adj_sa(a, b, c);
    } else if (op == 1) {
      int i = r_ni(N), u = st.pi[i], lo = Ll[u], hi = Rl[u];
      if (M > 0) {
        for (int ei = pred_off[u], ee = pred_off[u + 1]; ei < ee; ++ei) lo = max(lo, st.pos[pred_adj[ei]] + 1);
        for (int ei = succ_off[u], ee = succ_off[u + 1]; ei < ee; ++ei) hi = min(hi, st.pos[succ_adj[ei]] - 1);
      }
      if (lo >= hi) continue;
      int j = -1, rt = r_ni(3);
      if (rt == 0) {
        if (r_ni(2) == 0 && dO[u] > 0) { int v = cO[u][r_ni(dO[u])]; j = st.pos[v] - (i < st.pos[v] ? 1 : 0); }
        else if (dI[u] > 0) { int w = cI[u][r_ni(dI[u])]; j = st.pos[w] + (i > st.pos[w] ? 1 : 0); }
      }
      if (j < 0) {
        if (rt <= 1) { int sp = max(8, N / 10); j = r_nr(max(lo, i - sp), min(hi, i + sp)); }
        else j = r_nr(lo, hi);
      }
      if (j < lo || j > hi || j == i) continue;
      int a = min(i, j), b = (i < j) ? i : i - 1, c = max(i, j);
      if (i < j) { if (st.hL[j + 1] != st.hL[i + 1]) continue; } else { if (st.hR[i] != st.hR[j]) continue; }
      adj_sa(a, b, c);
    } else if (op == 2) {
      int i = r_ni(N), a = st.pi[i], lo = Ll[a], hi = Rl[a];
      if (M > 0) {
        for (int ei = pred_off[a], ee = pred_off[a + 1]; ei < ee; ++ei) lo = max(lo, st.pos[pred_adj[ei]] + 1);
        for (int ei = succ_off[a], ee = succ_off[a + 1]; ei < ee; ++ei) hi = min(hi, st.pos[succ_adj[ei]] - 1);
      }
      if (lo >= hi) continue;
      int sp = max(6, N / 10);
      int j = (r_ni(2) == 0) ? r_nr(max(lo, i - sp), min(hi, i + sp)) : r_nr(lo, hi);
      if (j == i) continue;
      if (i > j) swap(i, j);
      if (i < Ll[st.pi[j]] || i > Rl[st.pi[j]] || j < Ll[st.pi[i]] || j > Rl[st.pi[i]]) continue;
      mv_sa([&]() { st.d_sw2(i, j, dg, de, dc); }, [&]() { return st.ok_sw2(i, j); }, [&]() { st.do_sw2_fast(i, j, dg, de, dc); });
    } else if (op == 3) {
      int a = r_ni(N - 1), mS = (r_ni(4) != 0) ? 24 : max(24, N / 2);
      int lA = 1 + r_ni(min(mS, N - 1 - a)), b = a + lA - 1, lB = 1 + r_ni(min(mS, N - 1 - b)), c = b + lB;
      if (a + lB > Rl[st.pi[a]] || c - lA < Ll[st.pi[c]]) continue;
      adj_sa(a, b, c);
    } else if (op == 4) {
      if (N < 5) continue;
      int l1 = r_ni(N - 3), w1 = 1 + r_ni(min(14, N - 3 - l1)), r1 = l1 + w1 - 1; if (r1 + 2 >= N) continue;
      int l2 = r_nr(r1 + 2, N - 1), w2 = (r_ni(2) == 0) ? min(w1, N - l2) : (1 + r_ni(min(14, N - l2))), r2 = l2 + w2 - 1;
      if (l1 + (r2 - r1) > Rl[st.pi[l1]] || l2 - (l2 - l1) < Ll[st.pi[l2]]) continue;
      mv_sa([&]() { st.d_nonadj(l1, r1, l2, r2, dg, de, dc); }, [&]() { return st.ok_nonadj(l1, r1, l2, r2); }, [&]() { st.do_nonadj_fast(l1, r1, l2, r2, dg, de, dc); });
    } else if (op == 5) {
      int l = r_ni(N - 1);
      int mL = !near_sym ? min(6, N - 1 - l) : ((r_ni(2) == 0) ? min(24, N - 1 - l) : min(max(30, N / 2), N - 1 - l));
      int r = min(N - 1, l + 1 + r_ni(max(1, mL)));
      if (r <= l || r < Ll[st.pi[l]] || r > Rl[st.pi[l]] || l < Ll[st.pi[r]] || l > Rl[st.pi[r]]) continue;
      if (M > 0) {
        if (!st.ok_rev(l, r)) continue;
        st.d_rev(l, r, dg, de, dc);
        int ac = acc(dg, de, dc);
        if (ac) { st.do_rev_fast(l, r, dg, de, dc); ack(op, ac); }
      } else {
        mv_sa([&]() { st.d_rev(l, r, dg, de, dc); }, [&]() { return st.ok_rev(l, r); }, [&]() { st.do_rev_fast(l, r, dg, de, dc); });
      }
    } else {
      if (M > 0 && r_ni(2) == 0) {
        int a = r_ni(N - 1), b = min(N - 1, a + 1 + r_ni(min(60, N - 1 - a)));
        if (st.try_topo(a, b, r_ni(2) == 0, tmp_s, dg, de, dc)) {
          int ac = acc(dg, de, dc);
          if (ac) { memcpy(st.pi + a, tmp_s, sizeof(int) * (b - a + 1)); st.upd(a, b, dg, de, dc); ack(op, ac); }
        }
      } else if (N >= 4) {
        bool do_rA = (r_ni(2) == 0); int a = -1, b = -1, c = -1;
        int mSpan = near_sym ? 35 : 12, mTail = near_sym ? 12 : 5, mBlk = near_sym ? 13 : 5;
        if (r_ni(10) < 6) {
          int aP = r_ni(N), u = st.pi[aP];
          if (dI[u] > 0) { int b0 = cI[u][r_ni(min(dI[u], 14))], bP = st.pos[b0]; if (bP > aP && bP - aP <= mSpan && bP + 1 < N) { a = aP; b = bP - 1; c = min(N - 1, bP + 1 + r_ni(mTail)); } }
        }
        if (a == -1) {
          a = r_ni(N - 3); int lA = (do_rA ? 2 : 1) + r_ni(min(mBlk, N - 3 - a)); b = a + lA - 1;
          if (b + 2 >= N) continue; int lB = (do_rA ? 1 : 2) + r_ni(min(mTail, N - 1 - b)); c = min(N - 1, b + lB);
        }
        if (a >= 0 && b >= a && c > b) {
          if (!do_rA && b + 1 < c) {
            if (M > 0) {
              if (!st.ok_revB(a, b, c)) continue;
              st.d_revB(a, b, c, dg, de, dc);
              int ac = acc(dg, de, dc);
              if (ac) { st.do_revB_fast(a, b, c, dg, de, dc); ack(op, ac); }
            } else {
              mv_sa([&]() { st.d_revB(a, b, c, dg, de, dc); }, [&]() { return st.ok_revB(a, b, c); }, [&]() { st.do_revB_fast(a, b, c, dg, de, dc); });
            }
          } else if (do_rA && a < b) {
            if (M > 0) {
              if (!st.ok_revA(a, b, c)) continue;
              st.d_revA(a, b, c, dg, de, dc);
              int ac = acc(dg, de, dc);
              if (ac) { st.do_revA_fast(a, b, c, dg, de, dc); ack(op, ac); }
            } else {
              mv_sa([&]() { st.d_revA(a, b, c, dg, de, dc); }, [&]() { return st.ok_revA(a, b, c); }, [&]() { st.do_revA_fast(a, b, c, dg, de, dc); });
            }
          }
        }
      }
    }
  }
  PROF.sa_t += p_now() - _sa_t0;
  if (st.C <= B) sub_st(st);
}

void kick(State& st, int cnt, bool big = false) {
  if (big && N >= 12) {
    static constexpr int P4A[4] = {1, 3, 0, 2};
    for (int tr = 0; tr < 60; ++tr) {
      int p0 = r_nr(0, max(0, N / 4)), p1 = r_nr(p0 + 1, max(p0 + 1, N / 2 - 2));
      int p2 = r_nr(p1 + 2, max(p1 + 2, (3 * N) / 4 - 1)), p3 = r_nr(p2 + 2, N - 2), p4 = min(N - 1, p3 + r_nr(2, max(2, N / 6)));
      if (p1 >= p2 || p3 >= p4) continue;
      int bl[4] = {p0, p1 + 1, p2 + 1, p3 + 1}, br[4] = {p1, p2, p3, p4}; ll dg, de, dc;
      st.d_4opt(bl, br, P4A, dg, de, dc);
      if ((db)(st.C + dc) <= (db)B * 1.02 && st.ok_4opt(bl, br, P4A)) { st.do_4opt_fast(bl, br, P4A, dg, de, dc); return; }
    }
    for (int tr = 0; tr < 80; ++tr) {
      int l1 = r_nr(0, max(0, N / 2 - 2)), hO = N - 4 - l1; if (hO < 2) continue;
      int a3 = min(hO, max(2, N / 6)), w1 = r_nr(min(a3, max(2, N / 20)), a3), r1 = l1 + w1 - 1; if (r1 + 2 > N - 2) continue;
      int l2 = r_nr(r1 + 2, N - 2), aL = N - l2; if (aL < 2) continue;
      int a2 = min(aL, max(2, N / 6)), w2 = r_nr(min(a2, max(2, N / 20)), a2), r2 = l2 + w2 - 1;
      ll dg, de, dc; st.d_nonadj(l1, r1, l2, r2, dg, de, dc);
      if ((db)(st.C + dc) <= (db)B * 1.02 && st.ok_nonadj(l1, r1, l2, r2)) { st.do_nonadj_fast(l1, r1, l2, r2, dg, de, dc); return; }
    }
  }
  int dn = 0;
  for (int tr = 0; tr < cnt * 25 && dn < cnt; ++tr) {
    int mv = r_ni(3); ll dg, de, dc;
    if (mv == 0) {
      int a = r_ni(N - 1), lA = 1 + r_ni(min(24, N - 1 - a)), b = a + lA - 1, lB = 1 + r_ni(min(24, N - 1 - b)), c = b + lB;
      st.d_adj(a, b, c, dg, de, dc); if ((db)(st.C + dc) <= (db)B * 1.02 && st.ok_adj(a, b, c)) { st.do_adj_fast(a, b, c, dg, de, dc); dn++; }
    } else if (mv == 1 && N >= 6) {
      int l1 = r_ni(N - 4), w1 = 2 + r_ni(min(12, N - 4 - l1)), r1 = l1 + w1 - 1; if (r1 + 2 >= N) continue;
      int l2 = r_nr(r1 + 2, N - 1), w2 = 1 + r_ni(min(12, N - l2)), r2 = l2 + w2 - 1;
      st.d_nonadj(l1, r1, l2, r2, dg, de, dc); if ((db)(st.C + dc) <= (db)B * 1.02 && st.ok_nonadj(l1, r1, l2, r2)) { st.do_nonadj_fast(l1, r1, l2, r2, dg, de, dc); dn++; }
    } else {
      int i = r_ni(N), u = st.pi[i], j = r_nr(Ll[u], Rl[u]); if (i == j) continue;
      int a = min(i, j), b = (i < j) ? i : i - 1, c = max(i, j);
      st.d_adj(a, b, c, dg, de, dc); if ((db)(st.C + dc) <= (db)B * 1.02 && st.ok_adj(a, b, c)) { st.do_adj_fast(a, b, c, dg, de, dc); dn++; }
    }
  }
}

bool regret_ins(State& st, const vector<int>& rem_nodes, db gam_ins, db tl, const int* bonus_nx = nullptr) {
  int D = (int)rem_nodes.size(); if (D < 2 || D >= N) return false;
  static bool is_r[MAXN]; memset(is_r, 0, sizeof(bool) * N); for (int u : rem_nodes) is_r[u] = true;
  static int seq[MAXN], ra[MAXN]; static ll pOr[MAXN], pPs[MAXN]; int k5 = 0, uU = 0;
  for (int k = 0; k < N; ++k) { int u = st.pi[k]; if (is_r[u]) ra[uU++] = u; else seq[k5++] = u; }
  db invG = 1.0 / max(1.0, (db)(zG + st.G));

  for (int stp = 0; stp < uU; ++stp) {
    pOr[0] = pPs[0] = 0;
    for (int k = 0; k < k5; ++k) { pOr[k + 1] = pOr[k] + O[seq[k]]; pPs[k + 1] = pPs[k] + P[seq[k]]; }
    int f1 = uU - stp, mng = 0, mxg = k5;
    if (has_int) {
      for (int k = 0; k < k5; ++k) {
        int w = seq[k];
        if (k + 1 > Rl[w]) mng = max(mng, k + 1);
        if (k + f1 - 1 < Ll[w]) mxg = min(mxg, k);
      }
      if (mng > mxg) return false;
    }
    int bri = -1, bgp = 0; db breg = -1e100;
    for (int ri = 0; ri < f1; ++ri) {
      int u = ra[ri], uA = 0, uD = 0, vR = 0, vS = k5;
      if (M > 0) {
        for (int rj = 0; rj < f1; ++rj) if (rj != ri) { if (anc_mask[u].test(ra[rj])) uA++; if (desc_mask[u].test(ra[rj])) uD++; }
        for (int k = 0; k < k5; ++k) { if (anc_mask[u].test(seq[k])) vR = max(vR, k + 1); if (desc_mask[u].test(seq[k])) vS = min(vS, k); }
      }
      if (vR > vS) return false;
      int lo = max(mng, max(vR, Ll[u] - (f1 - 1 - uD))), hi = min(mxg, min(vS, Rl[u] - uA));
      if (lo > hi) return false;
      db b1 = -1e100, b2 = -1e100; int bg = lo;
      for (int g = lo; g <= hi; ++g) {
        ll dg = 0, de = 0;
        if (g > 0 && g < k5) { const EdgeSR& ed = ESR[seq[g - 1]][seq[g]]; dg -= ed.s; de -= ed.r; }
        if (g > 0) { const EdgeSR& ed = ESR[seq[g - 1]][u]; dg += ed.s; de += ed.r; }
        if (g < k5) { const EdgeSR& ed = ESR[u][seq[g]]; dg += ed.s; de += ed.r; }
        ll dc = P[u] * pOr[g] + O[u] * (pPs[k5] - pPs[g]);
        db sc = (db)dg * invG - 2e-6 * (db)de - gam_ins * (db)dc * invB + 1e-5 * r_nd();
        if (bonus_nx) {
          if (g > 0 && bonus_nx[seq[g - 1]] == u) sc += 0.25 * max(0.001, edge_obj(seq[g - 1], u, invG));
          if (g < k5 && bonus_nx[u] == seq[g]) sc += 0.25 * max(0.001, edge_obj(u, seq[g], invG));
        }
        if (sc > b1) { b2 = b1; b1 = sc; bg = g; } else if (sc > b2) b2 = sc;
      }
      db reg = (b2 > -1e90) ? (b1 - b2) : (b1 + 10.0);
      if (reg > breg) { breg = reg; bri = ri; bgp = bg; }
    }
    if (bri == -1) return false;
    int pk = ra[bri]; ra[bri] = ra[f1 - 1];
    for (int k = k5; k > bgp; --k) seq[k] = seq[k - 1];
    seq[bgp] = pk; k5++;
  }
  if (!check_perm(seq)) return false;
  ll T = L0, c = 0; for (int k = 0; k < N; ++k) { int u = seq[k]; c += P[u] * T + Pout[u] * O[u]; T += O[u]; }
  if ((db)c > (db)B * 1.07) return false;
  State cd; cd.init(seq);
  if (cd.C > B) { repair_cost(cd, min(elapsed() + 0.04, tl)); if (cd.C > B) return false; }
  st = cd; sub_st(st); return true;
}

bool ruin_recreate(State& st, db gam_ins, db tl) {
  ScopedMod _pm(4, &st);
  if (N < 12) return false;
  int r0 = min(10, max(2, N / 6)), r1 = min(26, max(r0, N / 5)), D = r_nr(r0, r1);
  static bool mk[MAXN]; memset(mk, 0, sizeof(bool) * N);
  db invG = 1.0 / max(1.0, (db)(zG + st.G)); vector<int> rem; rem.reserve(D);
  if (r_ni(2) == 0) {
    vector<pair<db, int>> wk(N);
    for (int k = 0; k < N; ++k) {
      db sc = 0.0; int d = 0;
      if (k > 0) { sc += edge_obj(st.pi[k - 1], st.pi[k], invG); d++; }
      if (k + 1 < N) { sc += edge_obj(st.pi[k], st.pi[k + 1], invG); d++; }
      wk[k] = {sc / max(1, d) + 25000.0 * invG * r_nd(), k};
    }
    sort(wk.begin(), wk.end()); int sp = min(N, D * 3);
    for (int tr = 0; tr < 200 && (int)rem.size() < D; ++tr) { int u = st.pi[wk[r_ni(sp)].second]; if (!mk[u]) { mk[u] = true; rem.push_back(u); } }
  } else {
    int s = r_ni(N - D + 1); for (int k = s; k < s + D; ++k) { int u = st.pi[k]; mk[u] = true; rem.push_back(u); }
  }
  return regret_ins(st, rem, gam_ins, tl);
}

bool cross_prefix(const int* p1, const int* p2, State& out) {
  ScopedMod _pm(5, out, true);
  if (N < 4) return false;
  static int q1[MAXN], q2[MAXN], df[MAXN], ct[MAXN];
  memcpy(q1, p1, sizeof(int) * N); memcpy(q2, p2, sizeof(int) * N); memset(df, 0, sizeof(int) * N);
  int nz = 0, nc = 0; ct[nc++] = 0;
  for (int k = 0; k < N; ++k) {
    int u = q1[k], v = q2[k];
    if (!df[u]) nz++; if (++df[u] == 0) nz--;
    if (!df[v]) nz++; if (--df[v] == 0) nz--;
    if (!nz) ct[nc++] = k + 1;
  }
  int nb = nc - 1; if (nb <= 1) return false;
  int dbk = 0; for (int b = 0; b < nb; ++b) for (int k = ct[b]; k < ct[b + 1]; ++k) if (q1[k] != q2[k]) { dbk++; break; }
  if (dbk < 2) return false;
  struct BS_t { ll g_, e_, c_; int f_, l_; }; static BS_t bv[2][MAXN];
  for (int b = 0; b < nb; ++b) {
    int l = ct[b], r = ct[b + 1];
    for (int s = 0; s < 2; ++s) {
      const int* p = s ? q2 : q1; ll c = 0, t = 0, g = 0, er = 0;
      for (int k = l; k < r; ++k) { int u = p[k]; c += P[u] * t; t += O[u]; }
      for (int k = l; k + 1 < r; ++k) { g += S[p[k]][p[k + 1]]; er += R[p[k]][p[k + 1]]; }
      bv[s][b] = {g, er, c, p[l], p[r - 1]};
    }
  }
  db invG = 1.0 / max(1.0, (db)(zG + b_G));
  static int8_t prv[MAXN][2], ch[MAXN]; static int rT[MAXN]; bool imp = false;
  db gs[7] = {1.0, max(1.5, learned_gam * 0.5), learned_gam, learned_gam * 2.0, 10.0, 40.0, 200.0};
  for (db h4 : gs) {
    db v0 = (db)bv[0][0].g_ * invG - 2e-6 * (db)bv[0][0].e_ - h4 * (db)bv[0][0].c_ * invB;
    db v1 = (db)bv[1][0].g_ * invG - 2e-6 * (db)bv[1][0].e_ - h4 * (db)bv[1][0].c_ * invB;
    for (int b = 1; b < nb; ++b) {
      db nv[2];
      for (int cS = 0; cS < 2; ++cS) {
        db mk = (db)bv[cS][b].g_ * invG - 2e-6 * (db)bv[cS][b].e_ - h4 * (db)bv[cS][b].c_ * invB;
        db s0 = v0 + edge_obj(bv[0][b - 1].l_, bv[cS][b].f_, invG);
        db s1 = v1 + edge_obj(bv[1][b - 1].l_, bv[cS][b].f_, invG);
        if (s0 >= s1) { nv[cS] = s0 + mk; prv[b][cS] = 0; } else { nv[cS] = s1 + mk; prv[b][cS] = 1; }
      }
      v0 = nv[0]; v1 = nv[1];
    }
    int cS = (v0 >= v1) ? 0 : 1;
    for (int b = nb - 1; b >= 0; --b) { ch[b] = (int8_t)cS; if (b > 0) cS = prv[b][cS]; }
    int sz = 0; for (int b = 0; b < nb; ++b) { const int* p = ch[b] ? q2 : q1; for (int k = ct[b]; k < ct[b + 1]; ++k) rT[sz++] = p[k]; }
    if (sub_perm(rT)) imp = true;
  }
  if (imp) { out.init(b_pi); return true; }
  return false;
}

bool cross_regret(const int* p1, const int* p2, State& out, db tl) {
  ScopedMod _pm(6, out, true);
  if (N < 12) return false;
  static int nx2[MAXN]; fill(nx2, nx2 + N, -1);
  for (int k = 0; k + 1 < N; ++k) nx2[p2[k]] = p2[k + 1];
  db invG = 1.0 / max(1.0, (db)(zG + b_G));
  vector<pair<db, int>> cr; cr.reserve(N);
  for (int k = 0; k < N; ++k) {
    int u = p1[k], mis = 0, d = 0; db sc = 0.0;
    if (k > 0) { if (nx2[p1[k - 1]] != u) mis++; sc += edge_obj(p1[k - 1], u, invG); d++; }
    if (k + 1 < N) { if (nx2[u] != p1[k + 1]) mis++; sc += edge_obj(u, p1[k + 1], invG); d++; }
    if (mis > 0) cr.push_back({sc / max(1, d) - 0.5 * (db)mis + 5000.0 * invG * r_nd(), u});
  }
  int hi_d = min((int)cr.size(), N - 2); if (hi_d < 4) return false;
  sort(cr.begin(), cr.end());
  int D = r_nr(min(hi_d, 12), min(hi_d, 26));
  vector<int> rem(D); for (int i = 0; i < D; ++i) rem[i] = cr[i].second;
  State tmp; tmp.init(p1);
  if (!regret_ins(tmp, rem, max(1.0, learned_gam * (0.9 + 0.25 * r_nd())), tl, nx2)) return false;
  local_search(tmp, min(elapsed() + 0.04, tl), 3);
  sub_st(tmp); out = tmp; return true;
}

struct EP_E { int pi_[MAXN]; ll C_, G_, E_; db ts_, ls_; };
vector<EP_E> ep;
int ep_dist(const int* a, const int* b) {
  static int nx[MAXN]; fill(nx, nx + N, -1);
  for (int k = 0; k + 1 < N; ++k) nx[b[k]] = b[k + 1];
  int d = 0; for (int k = 0; k + 1 < N; ++k) if (nx[a[k]] != a[k + 1]) d++;
  return d;
}
bool ep_add(const State& st) {
  if (st.C > B) return false;
  db ts = st.ts(), ls = st.ls(); int md = max(4, N / 18), ci = -1, cd = N + 1;
  for (int i = 0; i < (int)ep.size(); ++i) {
    int d = ep_dist(st.pi, ep[i].pi_); if (!d) return false;
    if (d < cd) { cd = d; ci = i; }
  }
  EP_E e; memcpy(e.pi_, st.pi, sizeof(int) * N); e.C_ = st.C; e.G_ = st.G; e.E_ = st.E; e.ts_ = ts; e.ls_ = ls;
  auto bt = [](const EP_E& a, const EP_E& b) { return (fabs(a.ts_ - b.ts_) > 1e-13) ? (a.ts_ > b.ts_) : (a.ls_ > b.ls_ + 1e-12); };
  if ((int)ep.size() < 10) {
    if (cd >= md || ep.empty() || bt(e, ep[0])) { ep.push_back(e); sort(ep.begin(), ep.end(), bt); return true; }
    if (bt(e, ep[ci])) { ep[ci] = e; sort(ep.begin(), ep.end(), bt); return true; }
    return false;
  }
  if (!bt(e, ep.back())) return false;
  if (cd < md) { if (bt(e, ep[ci])) { ep[ci] = e; sort(ep.begin(), ep.end(), bt); return true; } return false; }
  ep.back() = e; sort(ep.begin(), ep.end(), bt); return true;
}
const EP_E& ep_pick() {
  if (ep.size() == 1 || r_ni(100) < 55) return ep[0];
  int k = min((int)ep.size(), 6), r1 = r_nr(1, k - 1), r2 = r_nr(1, k - 1);
  return ep[min(r1, r2)];
}

int main() {
  start_tp = chrono::steady_clock::now();
  r_init(2026040812345ULL);
  FastScanner sc;
  N = (int)sc.read_ll(); L0 = sc.read_ll(); B = sc.read_ll();
  invB = (B > 0) ? (1.0 / (db)B) : 1.0; zG = 0; C0 = 0;
  for (int i = 0; i < N; ++i) {
    Qi[i] = sc.read_sc3(); O[i] = sc.read_ll(); P[i] = sc.read_ll(); Pout[i] = sc.read_ll();
    zG += Qi[i]; C0 += P[i] * L0 + Pout[i] * O[i];
  }
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) S[i][j] = sc.read_sc3();
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) R[i][j] = sc.read_sc3();
  M = (int)sc.read_ll(); raw_edges.reserve(M);
  for (int i = 0; i < M; ++i) { int u = (int)sc.read_ll() - 1, v = (int)sc.read_ll() - 1; raw_edges.push_back({u, v}); }
  for (int i = 0; i < N; ++i) { origL[i] = (int)sc.read_ll() - 1; origR[i] = (int)sc.read_ll() - 1; }
  if (N == 1) { printf("1\n"); prof_dump(); return 0; }

  preprocess();
  if (N <= 16) {
    solve_small_dp();
    if (b_ok) {
      State st; st.init(b_pi);
      local_search(st, 0.38, 10);
      sa_run(st, 0.25, 0.010, 0.00005, max(6.0, learned_gam));
      if (st.C > B) repair_cost(st, 0.65);
      st.init(b_pi); local_search(st, 0.72, 10);
      for (int k = 0; k < N; ++k) printf("%d%c", b_pi[k] + 1, (k + 1 == N) ? '\n' : ' ');
      prof_dump();
      return 0;
    }
  }

  static constexpr db TL = 4.42;
  db estG = max(1.0, (db)zG + 65000.0 * (N - 1));
  vector<State> inits; State fb_perm; bool has_fb = false;
  auto reg_init = [&](const int* perm) {
    if (!check_perm(perm)) return;
    State st; st.init(perm);
    if (!has_fb || st.C < fb_perm.C) { fb_perm = st; has_fb = true; }
    if (st.C <= B) {
      sub_st(st); inits.push_back(st);
      db cG = (db)(zG + st.G); if (cG > estG * 0.5) estG = max(estG * 0.7, cG);
    }
  };

  static int tmp_pi[MAXN];
  vector<InitCfg> cfgs = {
    {0, 1.0, 0.0, 0.0, estG},   {1, 1.0, 0.0, 0.0, estG},   {2, 0.0, 0.25, 0.0, estG},
    {2, 0.3, 0.25, 0.0, estG},  {2, 1.0, 0.20, 0.0, estG},  {2, 2.5, 0.15, 0.0, estG},
    {2, 8.0, 0.0, 0.0, estG},   {2, 25.0, 0.0, 0.0, estG},  {2, 80.0, 0.0, 0.0, estG},
    {2, 250.0, 0.0, 0.0, estG}, {3, 0.0, 0.0, 0.0, estG},   {3, 1.0, 0.0, 0.0, estG},   {3, 5.0, 0.0, 0.0, estG},   {0, 1.0, 0.0, 0.15, estG},
    {0, 1.0, 0.0, 0.30, estG},  {2, 0.5, 0.20, 0.004, estG},{2, 1.5, 0.20, 0.004, estG},
    {2, 0.0, 0.35, 0.005, estG},{3, 0.5, 0.0, 0.004, estG},
  };
  double _pt = 0, _pg = 0;
  _pt = p_now(); _pg = cur_bts();
  for (auto& cfg : cfgs) {
    if (elapsed() > 0.38) break;
    cfg.eg_ = estG;
    if ((cfg.md_ == 3) ? greedy_bwd(cfg, tmp_pi) : greedy_fwd(cfg, tmp_pi)) reg_init(tmp_pi);
  }
  PROF.ph_t[0] += p_now() - _pt; PROF.ph_g[0] += cur_bts() - _pg;
  _pt = p_now(); _pg = cur_bts();
  if (M > 0 && N >= 4 && elapsed() < 0.48) {
    static int mY[MAXN], mX[MAXN];
    if (flow_init(estG, mY, mX, min(elapsed() + 0.14, 0.56))) { reg_init(mY); reg_init(mX); }
  }
  PROF.ph_t[1] += p_now() - _pt; PROF.ph_g[1] += cur_bts() - _pg;
  bool patch_won = false;
  _pt = p_now(); _pg = cur_bts();
  if (M > 0 && N >= 6) {
    db pb = b_ok ? b_ls : -1e100, cG = b_ok ? max(1.0, (db)(zG + b_G)) : estG;
    State ov_st; bool has_ov = false;
    auto sub_d = [&](const int* p) {
      if (!check_perm(p)) return;
      State s; s.init(p);
      if (s.C <= B) reg_init(p);
      else if ((db)s.C <= (db)B * 1.05 && (!has_ov || s.ls() > ov_st.ls())) { ov_st = s; has_ov = true; }
    };
    const int d_r0[4] = {48, 80, 36, 120}; const db d_g0[4] = {0.0, 0.8, 1.8, 0.4};
    for (int i = 0; i < 4 && elapsed() < 0.64; ++i) {
      if (dag_batch_patch(d_r0[i], cG, tmp_pi, d_g0[i], 0)) sub_d(tmp_pi);
      cG = b_ok ? max(1.0, (db)(zG + b_G)) : estG;
    }
    const int d_r1[3] = {64, 80, 40}; const db d_g1[3] = {0.0, 1.0, 2.0};
    for (int i = 0; i < 3 && elapsed() < 0.70; ++i) {
      if (dag_batch_patch(d_r1[i], cG, tmp_pi, d_g1[i], 1)) sub_d(tmp_pi);
      cG = b_ok ? max(1.0, (db)(zG + b_G)) : estG;
    }
    if (elapsed() < 0.72 && dag_batch_patch(40, cG, tmp_pi, 1.0, 2)) sub_d(tmp_pi);
    if (has_ov && (!b_ok || ov_st.ls() > b_ls - 0.03)) {
      repair_cost(ov_st, min(elapsed() + 0.05, 0.85));
      if (ov_st.C <= B) reg_init(ov_st.pi);
    }
    if (b_ok && b_ls > pb + 1e-12) patch_won = true;
  }
  PROF.ph_t[2] += p_now() - _pt; PROF.ph_g[2] += cur_bts() - _pg;
  _pt = p_now(); _pg = cur_bts();
  if (M == 0 && N >= 4) {
    db pb = b_ok ? b_ls : -1e100, cG = b_ok ? max(1.0, (db)(zG + b_G)) : estG;
    if (!has_int) {
      State ov_st; bool has_ov = false;
      auto sub_p = [&](const int* p) {
        if (!check_perm(p)) return;
        State s; s.init(p);
        if (s.C <= B) reg_init(p);
        else if ((db)s.C <= (db)B * 1.04 && (!has_ov || s.ls() > ov_st.ls())) { ov_st = s; has_ov = true; }
      };
      if (elapsed() < 0.52 && global_patch(N, cG, tmp_pi)) sub_p(tmp_pi);
      cG = b_ok ? max(1.0, (db)(zG + b_G)) : estG;
      for (int rY : {125, 100, 160, 80}) if (rY < N && elapsed() < 0.58 && global_patch(rY, cG, tmp_pi)) sub_p(tmp_pi);
      if (125 < N && elapsed() < 0.60 && global_patch(125, cG, tmp_pi, 62, 0.0)) sub_p(tmp_pi);
      if (200 < N && elapsed() < 0.63 && global_patch(200, cG, tmp_pi, 0, 0.6)) sub_p(tmp_pi);
      if (250 < N && elapsed() < 0.66 && global_patch(250, cG, tmp_pi, 0, 1.2)) sub_p(tmp_pi);
      for (int rY : {24, 40, 64}) if (rY < N && elapsed() < 0.62 && global_patch(rY, cG, tmp_pi, 0, 0.8)) sub_p(tmp_pi);
      if (24 < N && elapsed() < 0.64 && global_patch(24, cG, tmp_pi, 12, 0.0)) sub_p(tmp_pi);
      if (40 < N && elapsed() < 0.66 && global_patch(40, cG, tmp_pi, 20, 2.5)) sub_p(tmp_pi);
      if (has_ov && (!b_ok || ov_st.ls() > b_ls - 0.02)) {
        repair_cost(ov_st, min(elapsed() + 0.04, 0.84));
        if (ov_st.C <= B) reg_init(ov_st.pi);
      }
    } else {
      for (int rY : {64, 40}) if (elapsed() < 0.64 && global_patch(rY, cG, tmp_pi, 0, 0.6)) reg_init(tmp_pi);
    }
    if (b_ok && b_ls > pb + 1e-12) patch_won = true;
  }
  PROF.ph_t[3] += p_now() - _pt; PROF.ph_g[3] += cur_bts() - _pg;
  _pt = p_now(); _pg = cur_bts();
  if (!b_ok) {
    for (int r = 0; r < 24 && !b_ok && elapsed() < 0.85; ++r) {
      InitCfg rc = {0, 1.0, 0.0, 0.04 + 0.015 * r, estG};
      if (greedy_fwd(rc, tmp_pi)) reg_init(tmp_pi);
    }
  }
  if (!has_fb && feas_sa_init(tmp_pi, min(1.5, TL - 1.0))) reg_init(tmp_pi);
  if (!b_ok && has_fb) {
    repair_cost(fb_perm, TL - 0.15);
    if (fb_perm.C <= B) { sub_st(fb_perm); inits.push_back(fb_perm); }
  }

  PROF.ph_t[4] += p_now() - _pt; PROF.ph_g[4] += cur_bts() - _pg;
  if (b_ok) {
    sort(inits.begin(), inits.end(), [](const State& a, const State& b) { return a.ls() > b.ls(); });
    ep.clear();
    State cur; cur.init(b_pi); _pt = p_now(); _pg = cur_bts();
    local_search(cur, min(elapsed() + 0.24, TL - 0.5), 5);
    win_patch_pass(cur, min(elapsed() + 0.08, TL - 0.5));
    cur.init(b_pi); ep_add(cur);

    PROF.ph_t[5] += p_now() - _pt; PROF.ph_g[5] += cur_bts() - _pg;
    _pt = p_now(); _pg = cur_bts();
    for (int i = 0; i < (int)inits.size() && (int)ep.size() < 4 && elapsed() < 1.15; ++i) {
      bool is_far = true;
      for (const auto& pe : ep) if (ep_dist(inits[i].pi, pe.pi_) <= max(4, N / 10)) { is_far = false; break; }
      if (is_far) { State alt = inits[i]; local_search(alt, min(elapsed() + 0.05, 1.25), 2); ep_add(alt); }
    }
    State f5; bool use_f5 = false;
    for (int i = 1; i < (int)ep.size(); ++i) {
      if (ep_dist(ep[i].pi_, b_pi) > max(6, N / 5) && ep[i].ls_ >= b_ls - 0.025) {
        f5.init(ep[i].pi_); use_f5 = true; break;
      }
    }

    auto proc = [&](State& st, db ls_tl) {
      if (st.C > B) { repair_cost(st, min(elapsed() + 0.06, TL - 0.05)); if (st.C > B) return; }
      local_search(st, min(elapsed() + ls_tl, TL - 0.04), 4);
      sub_st(st); ep_add(st);
      if (elapsed() < TL - 0.12) {
        State ch;
        if (cross_prefix(st.pi, b_pi, ch)) { local_search(ch, min(elapsed() + 0.04, TL - 0.08), 2); ep_add(ch); }
        if ((int)ep.size() >= 2) {
          int ri = r_ni((int)ep.size());
          if (ep_dist(st.pi, ep[ri].pi_) > max(4, N / 15) && cross_prefix(st.pi, ep[ri].pi_, ch)) {
            local_search(ch, min(elapsed() + 0.04, TL - 0.08), 2); ep_add(ch);
          }
        }
      }
    };

    auto deep_pol = [&](db dp_t, db ls_t, bool do_wp) {
      cur.init(b_pi);
      dp_pass(cur, min(elapsed() + dp_t, TL - 0.04), true);
      if (do_wp) win_patch_pass(cur, min(elapsed() + 0.08, TL - 0.22));
      local_search(cur, min(elapsed() + ls_t, TL - 0.02), 4);
      ep_add(cur);
    };

    PROF.ph_t[6] += p_now() - _pt; PROF.ph_g[6] += cur_bts() - _pg; PROF.used_f5 = use_f5 ? 1 : 0;
    if (b_C > 0.94 * B) learned_gam = max(learned_gam, 3.0);
    db tA1 = patch_won ? 0.0045 : 0.0075, tA2 = 0.0055;
    db rem_t = TL - elapsed();
    if (rem_t > 0.5) {
      db d1 = use_f5 ? min(rem_t * 0.58, 2.30) : min(rem_t * 0.68, 2.65);
      _pt = p_now(); _pg = cur_bts();
      cur.init(b_pi); sa_run(cur, d1, tA1, 0.000018, max(6.0, learned_gam)); proc(cur, 0.10); PROF.ph_t[7] += p_now() - _pt; PROF.ph_g[7] += cur_bts() - _pg;
    }
    _pt = p_now(); _pg = cur_bts(); deep_pol(0.14, 0.07, true); PROF.ph_t[8] += p_now() - _pt; PROF.ph_g[8] += cur_bts() - _pg;

    ll lG = b_G, lE = b_E, lC = b_C;
    db rem2 = TL - 0.62 - elapsed();
    if (rem2 > 0.25) {
      if (use_f5) {
        _pt = p_now(); _pg = cur_bts();
        db d2 = min(rem2 * 0.45, 0.45);
        sa_run(f5, d2, tA2, 0.000025, max(6.0, learned_gam)); proc(f5, 0.08);
        State ch;
        if (elapsed() < TL - 0.25 && cross_regret(b_pi, f5.pi, ch, TL - 0.20)) ep_add(ch);
        PROF.ph_t[9] += p_now() - _pt; PROF.ph_g[9] += cur_bts() - _pg;
      } else {
        _pt = p_now(); _pg = cur_bts();
        db d2 = min(rem2, 1.15);
        cur.init(ep_pick().pi_);
        db gi = max(1.0, learned_gam * (0.9 + 0.3 * r_nd()));
        if (!ruin_recreate(cur, gi, TL - 0.30)) kick(cur, 4, true);
        sa_run(cur, d2, tA2, 0.000025, max(6.0, learned_gam)); proc(cur, 0.08);
        PROF.ph_t[10] += p_now() - _pt; PROF.ph_g[10] += cur_bts() - _pg;
      }
      if (elapsed() < TL - 0.25 && (b_G != lG || b_E != lE || b_C != lC)) {
        _pt = p_now(); _pg = cur_bts();
        deep_pol(0.11, 0.05, false); PROF.ph_t[11] += p_now() - _pt; PROF.ph_g[11] += cur_bts() - _pg;
        lG = b_G; lE = b_E; lC = b_C;
      }
    }

    _pt = p_now(); _pg = cur_bts();
    int iter = 0;
    while (elapsed() < TL - 0.16) {
      iter++;
      db rl = TL - 0.12 - elapsed(); if (rl <= 0.10) break;
      db sa_t = min(rl * 0.72, 0.48);
      const auto& par = ep_pick(); cur.init(par.pi_);
      if (iter % 3 == 1) {
        db gi = max(1.0, learned_gam * (0.85 + 0.45 * r_nd()));
        if (!ruin_recreate(cur, gi, TL - 0.12)) kick(cur, 4, true);
      } else if (iter % 3 == 2) {
        kick(cur, 4, true);
      } else if ((int)ep.size() >= 2) {
        int i2 = r_ni((int)ep.size());
        if (ep_dist(par.pi_, ep[i2].pi_) > 2) {
          State ch;
          if (cross_regret(par.pi_, ep[i2].pi_, ch, TL - 0.12)) cur = ch; else kick(cur, 4, true);
        } else kick(cur, 4, true);
      } else kick(cur, 4, true);

      sa_run(cur, sa_t, 0.0065, 0.000030, max(6.0, learned_gam)); proc(cur, 0.07);
      if (cur.C <= B && cur.ls() >= b_ls - 0.003 && (cur.G != b_G || cur.E != b_E) && elapsed() < TL - 0.08) {
        local_search(cur, min(elapsed() + 0.04, TL - 0.04), 2);
        ep_add(cur);
      }
      if ((int)ep.size() >= 2 && elapsed() < TL - 0.10) {
        int jx = r_ni(min((int)ep.size(), 5));
        if (ep_dist(b_pi, ep[jx].pi_) > max(4, N / 15)) {
          State ch; if (cross_regret(b_pi, ep[jx].pi_, ch, TL - 0.08)) ep_add(ch);
        }
      }
      if (elapsed() < TL - 0.08 && (b_G != lG || b_E != lE || b_C != lC)) {
        deep_pol(0.09, 0.04, false);
        lG = b_G; lE = b_E; lC = b_C;
      }
    }

    PROF.ph_t[12] += p_now() - _pt; PROF.ph_g[12] += cur_bts() - _pg;
    _pt = p_now(); _pg = cur_bts();
    cur.init(b_pi);
    local_search(cur, 4.44, 8);
    dp_pass(cur, 4.49, true);
    win_patch_pass(cur, 4.53);
    local_search(cur, 4.56, 5);
    PROF.ph_t[13] += p_now() - _pt; PROF.ph_g[13] += cur_bts() - _pg;
  }

  if (b_ok) for (int k = 0; k < N; ++k) printf("%d%c", b_pi[k] + 1, (k + 1 == N) ? '\n' : ' ');
  else if (has_fb) for (int k = 0; k < N; ++k) printf("%d%c", fb_perm.pi[k] + 1, (k + 1 == N) ? '\n' : ' ');
  else for (int k = 0; k < N; ++k) printf("%d%c", topo_ord[k] + 1, (k + 1 == N) ? '\n' : ' ');
  prof_dump();
  return 0;
}
