#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using namespace std;
using ll = long long;
using ld = long double;

struct BitSet512 {
  uint64_t w[8] = {0, 0, 0, 0, 0, 0, 0, 0};
  void clear() { memset(w, 0, sizeof(w)); }
  void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
  bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
  bool any() const {
    for (int i = 0; i < 8; ++i) if (w[i]) return true;
    return false;
  }
  void merge_or(const BitSet512& o) { for (int i = 0; i < 8; ++i) w[i] |= o.w[i]; }
  bool intersects(const BitSet512& o) const {
    for (int i = 0; i < 8; ++i) if (w[i] & o.w[i]) return true;
    return false;
  }
  template <typename F>
  void for_each_bit(F&& fn) const {
    for (int b = 0; b < 8; ++b) {
      uint64_t x = w[b];
      while (x) { fn((b << 6) | __builtin_ctzll(x)); x &= x - 1; }
    }
  }
};

constexpr int MAXN = 505;
int N, M;
ll L0, B;
ld Q[MAXN], gainM[MAXN][MAXN], riskM[MAXN][MAXN];
ll O[MAXN], P[MAXN], Pout[MAXN];
int origL[MAXN], origR[MAXN], Ll[MAXN], Rl[MAXN];
vector<pair<int, int>> raw_edges;
vector<int> succ[MAXN];
BitSet512 anc_mask[MAXN], desc_mask[MAXN];
int topo_ord[MAXN];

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

int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  if (!(cin >> N >> L0 >> B)) return 1;
  ld qsum = 0;
  for (int i = 0; i < N; ++i) {
    cin >> Q[i] >> O[i] >> P[i] >> Pout[i];
    qsum += Q[i];
  }
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) cin >> gainM[i][j];
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) cin >> riskM[i][j];
  cin >> M;
  raw_edges.resize(M);
  for (int i = 0; i < M; ++i) {
    int u, v;
    cin >> u >> v;
    raw_edges[i] = {u - 1, v - 1};
  }
  for (int i = 0; i < N; ++i) {
    cin >> origL[i] >> origR[i];
    --origL[i];
    --origR[i];
  }

  // Exact Smith's rule lower bound on cost
  vector<int> sm_ord(N);
  iota(sm_ord.begin(), sm_ord.end(), 0);
  sort(sm_ord.begin(), sm_ord.end(), [](int a, int b) {
    ll l = O[a] * P[b], r = O[b] * P[a];
    return l != r ? l < r : a < b;
  });
  ll T = L0, C_smith = 0;
  for (int u : sm_ord) {
    C_smith += P[u] * T + Pout[u] * O[u];
    T += O[u];
  }

  ld upper = qsum + 100.0L * (N - 1);
  if (N == 1) {
    ld ub = 100.0L * exp(-(ld)C_smith / (ld)B);
    cout << C_smith << " " << fixed << setprecision(6) << ub << " 0.000 0.000\n";
    return 0;
  }

  // Transitive closure + sound interval propagation
  vector<int> indeg(N, 0), q;
  vector<vector<int>> adj(N);
  for (auto [u, v] : raw_edges) { adj[u].push_back(v); indeg[v]++; }
  for (int i = 0; i < N; ++i) if (!indeg[i]) q.push_back(i);
  for (int h = 0; h < (int)q.size(); ++h)
    for (int v : adj[q[h]]) if (--indeg[v] == 0) q.push_back(v);
  for (int i = 0; i < N; ++i) { topo_ord[i] = q[i]; anc_mask[i].clear(); desc_mask[i].clear(); }
  for (int i = 0; i < N; ++i) {
    int u = topo_ord[i];
    for (int v : adj[u]) { anc_mask[v].set(u); anc_mask[v].merge_or(anc_mask[u]); }
  }
  for (int i = N - 1; i >= 0; --i) {
    int u = topo_ord[i];
    for (int v : adj[u]) { desc_mask[u].set(v); desc_mask[u].merge_or(desc_mask[v]); }
  }
  for (int u = 0; u < N; ++u) {
    for (int v : adj[u]) {
      bool red = false;
      for (int w : adj[u]) if (w != v && desc_mask[w].test(v)) { red = true; break; }
      if (!red) succ[u].push_back(v);
    }
  }
  for (int i = 0; i < N; ++i) { Ll[i] = origL[i]; Rl[i] = origR[i]; }
  vector<int> cnt(N, 0);
  for (int it = 0; it < 28; ++it) {
    bool ch = false;
    for (int idx = 0; idx < N; ++idx) {
      int u = topo_ord[idx];
      for (int v : succ[u]) if (Ll[v] < Ll[u] + 1) { Ll[v] = Ll[u] + 1; ch = true; }
    }
    for (int idx = N - 1; idx >= 0; --idx) {
      int u = topo_ord[idx];
      for (int v : succ[u]) if (Rl[u] > Rl[v] - 1) { Rl[u] = Rl[v] - 1; ch = true; }
    }
    if (M > 0) {
      for (int i = 0; i < N; ++i) {
        fill(cnt.begin(), cnt.end(), 0);
        anc_mask[i].for_each_bit([&](int u) { cnt[Ll[u]]++; });
        int acc = 0;
        for (int x = N - 1; x >= 0; --x) {
          acc += cnt[x];
          if (acc > 0 && x + acc > Ll[i]) { Ll[i] = x + acc; ch = true; }
        }
        fill(cnt.begin(), cnt.end(), 0);
        desc_mask[i].for_each_bit([&](int v) { cnt[Rl[v]]++; });
        acc = 0;
        for (int y = 0; y < N; ++y) {
          acc += cnt[y];
          if (acc > 0 && y - acc < Rl[i]) { Rl[i] = y - acc; ch = true; }
        }
      }
    }
    for (int a = 0; a < N; ++a) {
      fill(cnt.begin() + a, cnt.end(), 0);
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

  int K = N + 1, stp = K + 1;
  vector<vector<char>> allowed(K, vector<char>(K, 0));
  for (int i = 0; i < N; ++i) {
    if (Rl[i] == N - 1 && !desc_mask[i].any()) allowed[i][N] = 1;
    if (Ll[i] == 0 && !anc_mask[i].any()) allowed[N][i] = 1;
    for (int j = 0; j < N; ++j) {
      if (i == j || Ll[i] + 1 > Rl[j] || Ll[j] > Rl[i] + 1 || anc_mask[i].test(j)) continue;
      if (M > 0 && desc_mask[i].intersects(anc_mask[j])) continue;
      allowed[i][j] = 1;
    }
  }

  ld best_ub = 1e30L, rep_G = 0, rep_R = 0;
  vector<vector<ld>> W(K, vector<ld>(K, 0.0L));
  auto solve_tangent = [&](ld X0) -> pair<ld, ld> {
    if (X0 < 1e-6L) X0 = 1e-6L;
    ld mxW = -1e30L, mnW = 1e30L;
    for (int i = 0; i < K; ++i) {
      for (int j = 0; j < K; ++j) {
        if (!allowed[i][j]) continue;
        ld w = (i < N && j < N) ? (gainM[i][j] / X0 - 0.002L * riskM[i][j]) : 0.0L;
        W[i][j] = w;
        mxW = max(mxW, w);
        mnW = min(mnW, w);
      }
    }
    static constexpr ll INF_C = 1000000000000000LL;
    ld span = max(1e-9L, mxW - mnW);
    ld scale = 1e10L / span;
    for (int i = 0; i < K; ++i) {
      ll* row = h_mat + (i + 1) * stp;
      for (int j = 0; j < K; ++j) {
        if (!allowed[i][j]) { row[j + 1] = INF_C; continue; }
        ld diff = (mxW - W[i][j]) * scale;
        ll c = (diff <= 0.0L) ? 0LL : (ll)floorl(diff);
        if (c < 0) c = 0;
        row[j + 1] = c;
      }
    }
    int pM[MAXN];
    hungarian(K, pM);
    ll min_cost = 0;
    ld G_ap = 0, R_ap = 0;
    for (int j = 1; j <= K; ++j) {
      int r = pM[j] - 1, c = j - 1;
      ll w = h_mat[(r + 1) * stp + j];
      if (w >= INF_C / 2) return {-1.0L, -1.0L};
      min_cost += w;
      if (r < N && c < N) {
        G_ap += gainM[r][c];
        R_ap += riskM[r][c];
      }
    }
    ld val_ap_ub = mxW * (ld)K - (ld)min_cost / scale;
    ld log_ub = logl(X0) + qsum / X0 - 1.0L + val_ap_ub - (ld)C_smith / (ld)B;
    ld ub_pts = (upper == 0.0L) ? (100.0L * expl(-(ld)C_smith / (ld)B))
                                : (100.0L * expl(log_ub) / upper);
    if (ub_pts < best_ub) {
      best_ub = ub_pts;
      rep_G = G_ap;
      rep_R = R_ap;
    }
    return {ub_pts, G_ap};
  };

  ld X0 = max(1.0L, qsum + 85.0L * (N - 1));
  for (int it = 0; it < 7; ++it) {
    auto [ub, gap] = solve_tangent(X0);
    if (ub < 0) break;
    ld Xnext = max(1e-3L, qsum + gap);
    if (it < 4) {
      solve_tangent(sqrtl(X0 * Xnext));
    }
    if (fabsl(Xnext - X0) <= 1e-6L * X0) break;
    X0 = Xnext;
  }
  cout << C_smith << " " << fixed << setprecision(6) << best_ub << " "
       << setprecision(3) << (rep_G / max(1, N - 1)) << " "
       << (rep_R / max(1, N - 1)) << "\n";
  return 0;
}
