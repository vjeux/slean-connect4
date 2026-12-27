// The rule with groups: p has moved, and the opponent is next. In each group of two or three columns p answers inside, and everywhere else on top.
// A game in a group is played in 64 bits, with 16 for each column. It's over as soon as answering on top does it.
#pragma once
#include "cells.h"
#include <memory>
static inline bool some8(const u64 *P, int n, u64 x) {
  __m512i nx = _mm512_set1_epi64((long long)~x);
  for (int b = 0; b < n; b += 8)
    if (_mm512_testn_epi64_mask(_mm512_load_si512((const void *)(P + b)), nx)) return true;
  return false;
} // is one of the sets inside x?
struct GSet {
  int n = 0;
  alignas(64) u64 P[200];
  inline bool in(u64 x) const { return some8(P, n, x); }
  inline bool add(u64 q) {
    for (int i = 0; i < n; i++)
      if ((P[i] & ~q) == 0) return true;
    int m = 0;
    for (int i = 0; i < n; i++)
      if ((q & ~P[i]) != 0) P[m++] = P[i];
    n = m;
    if (n >= 64) return false;
    P[n++] = q;
    for (int i = n; i < ((n + 7) & ~7); i++) P[i] = ~0ULL;
    return true;
  }
  inline void copy(const GSet &o) {
    n = o.n;
    memcpy(P, o.P, ((n + 7) & ~7) * 8);
  }
};
struct GCount {
  long calls = 0, yes = 0, leaves = 0, games = 0, nodes = 0, cut = 0;
};
template <class U> struct Strong {
  const Cg<U> &B;
  int w, h, its;
  u64 lowc = 0, topc = 0;
  Strong(const Cg<U> &b) : B(b), w(b.w), h(b.h), its((b.h - 1) / 2) {
    if (getenv("SIZE")) most = atoi(getenv("SIZE"));
    for (int z = 0; z < 3; z++) {
      lowc |= ((1ULL << (h > 2 ? h - 2 : 0)) - 1) << (16 * z);
      topc |= (1ULL << (h - 1)) << (16 * z);
    }
  }
  struct GT {
    u32 gen = 0;
    bool ok, full;
    int k;
    int c[3];
    U cells;
    u64 nx, col[3];
    GSet M, T;
  }; // M: the parts of lines whose other cells the opponent has; T: what p needs for a line
  // all lines that one player can still get: the whole line, its empty cells, the columns of these, the direction
  struct Lines {
    int n, n3;
    U q[640], e[640];
    unsigned t[640];
    uint8_t d[640];
    alignas(64) u64 lo[640], hi[640];
    short nx[640], h2[24 * 24], l3[640];
    GSet one[24];
    bool bad;
    // which lines have all their empty cells in m? f gets each of them
    template <class F> inline bool inside(U m, F f) const {
      __m512i a = _mm512_set1_epi64((long long)~(u64)m), b = a;
      if constexpr (sizeof(U) > 8) b = _mm512_set1_epi64((long long)~(u64)(m >> 64));
      for (int i = 0; i < n; i += 8) {
        unsigned k = _mm512_testn_epi64_mask(_mm512_load_si512(lo + i), a);
        if constexpr (sizeof(U) > 8) k &= _mm512_testn_epi64_mask(_mm512_load_si512(hi + i), b);
        if (i + 8 > n) k &= (1u << (n - i)) - 1;
        for (; k; k &= k - 1)
          if (!f(i + __builtin_ctz(k))) return false;
      }
      return true;
    }
  };
  void collect(Lines &L, U al, U em) const {
    L.n = L.n3 = 0;
    L.bad = false;
    memset(L.h2, -1, sizeof L.h2);
    for (int c = 0; c < w; c++) L.one[c].n = 0;
    for (int k = 0; k < 4; k++)
      for (U x = B.run(al, B.D[k]) & B.S[k]; x != 0; x &= x - 1) {
        U b = B.lo1(x), q = B.lineAt(b, B.D[k]), e = q & em;
        int i = L.n++;
        L.q[i] = q;
        L.e[i] = e;
        L.d[i] = k;
        L.lo[i] = (u64)e;
        if constexpr (sizeof(U) > 8) L.hi[i] = (u64)(e >> 64);
        unsigned t = 0;
        int c0 = B.co[cz(b)];
        if (k == 0) t = e != 0 ? 1u << c0 : 0;
        else
          for (int z = 0; z < 4; z++)
            if ((e & (b << (z * B.D[k]))) != 0) t |= 1u << (c0 + z);
        L.t[i] = t;
        int p = __builtin_popcount(t);
        if (p == 0) L.bad = true;
        else if (p == 1) {
          int c = __builtin_ctz(t);
          if (!L.one[c].add((u64)(e >> (c * h)) & (u64)B.colm)) L.bad = true;
        } else if (p == 2) {
          int a = __builtin_ctz(t), c = 31 - __builtin_clz(t);
          L.nx[i] = L.h2[a * 24 + c];
          L.h2[a * 24 + c] = i;
        } else if (p == 3) L.l3[L.n3++] = i;
      }
  }
  bool fill(GSet &S, const Lines &L, const GT &g) const {
    S.n = 0;
    unsigned cm = 0;
    for (int z = 0; z < g.k; z++) {
      cm |= 1u << g.c[z];
      const GSet &o = L.one[g.c[z]];
      for (int i = 0; i < o.n; i++) S.P[S.n++] = o.P[i] << (16 * z);
    }
    if (S.n > 64) return false;
    for (int i = S.n; i < ((S.n + 7) & ~7); i++) S.P[i] = ~0ULL;
    for (int x = 0; x < g.k; x++)
      for (int y = x + 1; y < g.k; y++)
        for (int i = L.h2[g.c[x] * 24 + g.c[y]]; i >= 0; i = L.nx[i])
          if (!S.add(pack(L.e[i], g))) return false;
    if (g.k == 3)
      for (int j = 0; j < L.n3; j++)
        if ((L.t[L.l3[j]] & ~cm) == 0 && !S.add(pack(L.e[L.l3[j]], g))) return false;
    return true;
  }
  struct Run {
    Lines LO, LP;
    U mine, opp, next, W, E, em;
    bool win;
    int budget, leaves;
    bool odd[24], full[24];
    u32 gen = 0;
    GT g2[24 * 24];
    GT g3[24 * 24 * 24 / 6];
    GCount n;
  };
  static Run &ws() {
    static thread_local unique_ptr<Run> r(new Run());
    return *r;
  }
  inline u64 pack(U x, const GT &g) const {
    u64 r = 0;
    for (int z = 0; z < g.k; z++) r |= ((u64)(x >> (g.c[z] * h)) & (u64)B.colm) << (16 * z);
    return r;
  }
  static inline u64 winsNow(const GSet &T, u64 pb) {
    __m512i w = _mm512_setzero_si512(), np = _mm512_set1_epi64((long long)~pb), m1 = _mm512_set1_epi64(-1);
    for (int i = 0; i < T.n; i += 8) {
      __m512i t = _mm512_and_si512(_mm512_load_si512((const void *)(T.P + i)), np);
      w = _mm512_mask_or_epi64(w, _mm512_testn_epi64_mask(t, _mm512_add_epi64(t, m1)), w, t);
    }
    return (u64)_mm512_reduce_or_epi64(w);
  }
  struct Gm {
    const GT *g;
    const GSet *Q;
    const GSet *E;
    bool dyn;
    u64 W0;
  };
  bool play(Run &R, const Gm &G, u64 ob, u64 pb, u64 nx) const {
    const GT &g = *G.g;
    u64 W = G.dyn ? winsNow(g.T, pb) : G.W0;
    u64 go = lowc & ~(W >> 1), lo = nx, x = nx;
    for (int i = 0; i < its; i++) {
      x = (x & go) << 2;
      lo |= x;
    }
    bool q = G.Q->in(ob | lo);
    if ((lo & topc) == 0 && !q && (!G.E || G.E->in(pb | (lo << 1)))) return true;
    if (nx == 0) return false;
    if (--R.budget < 0) {
      R.n.cut++;
      return false;
    }
    R.n.nodes++;
    if (q && G.Q->in(ob | nx))
      for (int z = 0; z < g.k; z++) {
        u64 m = nx & g.col[z];
        if (m && G.Q->in(ob | m)) return false;
      }
    for (int z = 0; z < g.k; z++) {
      u64 m = nx & g.col[z];
      if (!m) continue;
      u64 up = (m << 1) & g.col[z];
      if (W & up) continue;
      u64 n2 = (nx ^ m) | up;
      bool f = false;
      if (n2 & W) continue;
      for (int y = 0; y < g.k && !f; y++) {
        int d = y == 0 ? z : y <= z ? y - 1 : y;
        u64 a = n2 & g.col[d];
        if (!a) continue;
        f = play(R, G, ob | m, pb | a, (n2 ^ a) | ((a << 1) & g.col[d]));
      }
      if (!f) return false;
    }
    return true;
  }
  // how many nodes Lean would look at with the first good answer everywhere; 0 if there are more than `most`
  int size(Run &R, const Gm &G, u64 ob, u64 pb, u64 nx, int most) const {
    const GT &g = *G.g;
    if (most <= 0 || --R.budget < 0) return 0;
    u64 W = G.dyn ? winsNow(g.T, pb) : G.W0;
    u64 go = lowc & ~(W >> 1), lo = nx, x = nx;
    for (int i = 0; i < its; i++) {
      x = (x & go) << 2;
      lo |= x;
    }
    if ((lo & topc) == 0 && !G.Q->in(ob | lo) && (!G.E || G.E->in(pb | (lo << 1)))) return 1;
    if (nx == 0) return 0;
    int sum = 1;
    for (int z = 0; z < g.k; z++) {
      u64 m = nx & g.col[z];
      if (m && G.Q->in(ob | m)) return 0;
    }
    for (int z = 0; z < g.k; z++) {
      u64 m = nx & g.col[z];
      if (!m) continue;
      u64 up = (m << 1) & g.col[z];
      if (W & up) continue;
      u64 n2 = (nx ^ m) | up;
      if (n2 & W) continue;
      int f = 0;
      for (int y = 0; y < g.k && !f; y++) {
        int d = y == 0 ? z : y <= z ? y - 1 : y;
        u64 a = n2 & g.col[d];
        if (!a) continue;
        f = size(R, G, ob | m, pb | a, (n2 ^ a) | ((a << 1) & g.col[d]), most - sum);
      }
      if (!f) return 0;
      sum += f;
    }
    return sum;
  }
  int most = 300; // the largest game
  // dyn: keep p's winning cells up to date
  bool solve(Run &R, const GT &g, const GSet &Q, const GSet *E, bool dyn = true) const {
    R.n.games++;
    Gm G{&g, &Q, E, dyn, winsNow(g.T, 0)};
    if (E && E->n == 0) return false;
    return play(R, G, 0, 0, g.nx);
  }
  const GT &group(Run &R, int a, int b, int c) const {
    GT &g = c < 0 ? R.g2[a * 24 + b] : R.g3[c * (c - 1) * (c - 2) / 6 + b * (b - 1) / 2 + a];
    if (g.gen == R.gen) return g;
    g.gen = R.gen;
    g.k = c < 0 ? 2 : 3;
    g.c[0] = a;
    g.c[1] = b;
    g.c[2] = c;
    U cm = 0;
    for (int z = 0; z < g.k; z++) {
      cm |= U(B.colm) << (g.c[z] * h);
      g.col[z] = (u64)B.colm << (16 * z);
    }
    g.cells = R.em & cm;
    g.nx = pack(R.next & cm, g);
    g.M.n = g.T.n = 0;
    g.ok = true;
    if (!fill(g.M, R.LO, g)) {
      g.ok = false;
      return g;
    }
    fill(g.T, R.LP, g);
    g.ok = solve(R, g, g.M, nullptr);
    return g;
  }
  struct Ln {
    U q;
    int d;
    unsigned t;
  };
  // the groups in gs cover all columns that need one: does it work?
  bool leaf(Run &R, const GT **gs, int n, string *out) const {
    R.n.leaves++;
    U used = 0;
    for (int a = 0; a < n; a++)
      for (int z = 0; z < gs[a]->k; z++) used |= U(B.colm) << (gs[a]->c[z] * h);
    U Es = R.E & ~used, ep = R.em & used;
    // the lines that have an empty cell in a group, or in no group: then p has to be faster
    int li[640];
    int nl = 0;
    const Lines &L = R.LO;
    if (!L.inside(Es | ep, [&](int x) -> bool {
          if ((L.e[x] & ep) != 0) {
            li[nl++] = x;
            return true;
          }
          return B.four(R.mine | ((Es & B.under(L.q[x])) << 1));
        }))
      return false;
    GSet Q[6];
    for (int a = 0; a < n; a++) Q[a].copy(gs[a]->M);
    bool grown[6] = {};
    Ln cr[96];
    int nc = 0;
    for (int y = 0; y < nl; y++) {
      int x = li[y];
      U q = L.q[x];
      unsigned t = 0;
      int at = -1;
      for (int a = 0; a < n; a++)
        if ((q & gs[a]->cells) != 0) {
          t |= 1u << a;
          at = a;
        }
      if ((t & (t - 1)) == 0) {
        u64 p = pack(q & gs[at]->cells, *gs[at]);
        if (!Q[at].in(p)) {
          grown[at] = true;
          if (!Q[at].add(p)) return false;
        }
      } else {
        if (nc >= 96) return false;
        cr[nc++] = {q, L.d[x], t};
      }
    }
    for (int a = 0; a < n; a++)
      if (grown[a] && !solve(R, *gs[a], Q[a], nullptr)) return false;
    U ours = R.mine | ((Es << 1) & B.nb);
    bool cert = !R.win || B.four(ours);
    GSet E[6];
    if (!cert) {
      bool any = false;
      for (int a = 0; a < n; a++) {
        E[a].n = 0;
        U ow = ours | gs[a]->cells;
        R.LP.inside(ow, [&](int x) {
          E[a].add(pack(R.LP.q[x] & ~ours, *gs[a]));
          return true;
        });
        if (E[a].n && solve(R, *gs[a], Q[a], &E[a])) any = true;
        else E[a].n = 0;
      }
      if (!any) return false;
    }
    // the lines through several groups: the groups come in an order, and each takes what it can have in a direction (with a mark), or leaves what a later one can have
    if (nc && n == 2) {
      for (int k = 1; k < 4; k++) {
        GSet S;
        bool any = false, okd = false;
        for (int a = 0; a < 2 && !okd; a++) {
          S.copy(Q[a]);
          bool ch = false, fits = true;
          for (int i = 0; i < nc && fits; i++)
            if (cr[i].d == k) {
              any = true;
              u64 p = pack(cr[i].q & gs[a]->cells, *gs[a]);
              if (!S.in(p)) {
                ch = true;
                fits = S.add(p);
              }
            }
          if (!any) {
            okd = true;
            break;
          }
          okd = fits && (!ch || solve(R, *gs[a], S, nullptr));
        }
        if (!okd) return false;
      }
    } else if (nc)
      for (int i = 0; i < nc; i++) {
        bool okd = false;
        for (int a = 0; a < n && !okd; a++) {
          if (!(cr[i].t >> a & 1)) continue;
          u64 p = pack(cr[i].q & gs[a]->cells, *gs[a]);
          if (Q[a].in(p)) {
            okd = true;
            break;
          }
          GSet S;
          S.copy(Q[a]);
          okd = S.add(p) && solve(R, *gs[a], S, nullptr);
        }
        if (!okd) return false;
      }
    int pos[6];
    for (int a = 0; a < n; a++) pos[a] = a;
    int tries = 0;
    unsigned dirs = 0;
    for (int i = 0; i < nc; i++) dirs |= 1u << cr[i].d;
    do {
      unsigned mk[4] = {0, 0, 0, 0};
      struct Lv {
        GSet Q[6];
      };
      struct LvH {
        Lv *p;
        LvH() { p = (Lv *)aligned_alloc(64, sizeof(Lv) * 5); }
        ~LvH() { free(p); }
      };
      static thread_local LvH lvh;
      Lv *lv = lvh.p;
      for (int a = 0; a < n; a++) lv[0].Q[a].copy(Q[a]);
      function<bool(int, int)> go = [&](int k, int dep) -> bool {
        if (k == 4) {
          int nw = -1;
          if (!cert) {
            for (int a = 0; a < n && nw < 0; a++)
              if (E[a].n && solve(R, *gs[a], lv[dep].Q[a], &E[a])) nw = a;
            if (nw < 0) return false;
          }
          bool ren[6];
          int all = 0;
          for (int z = 0; z < n; z++) {
            int a = pos[z];
            const GSet *e = a == nw ? &E[a] : nullptr;
            ren[a] = !solve(R, *gs[a], lv[dep].Q[a], e, false);
            Gm G{gs[a], &lv[dep].Q[a], e, ren[a], winsNow(gs[a]->T, 0)};
            int c = size(R, G, 0, 0, gs[a]->nx, most - all);
            if (c == 0) return false;
            all += c;
          }
          if (out) {
            out->clear();
            for (int z = 0; z < n; z++) {
              int a = pos[z];
              if (z) *out += ',';
              for (int y = 0; y < gs[a]->k; y++) *out += "0123456789abcdefghijklmnopqrstu"[gs[a]->c[y]];
              if (n > 1) {
                if (mk[1] >> z & 1) *out += '_';
                if (mk[2] >> z & 1) *out += '/';
                if (mk[3] >> z & 1) *out += '\\';
              }
              if (a == nw) *out += '!';
              if (ren[a]) *out += '*';
            }
            *out += '.';
          }
          return true;
        }
        if (!(dirs >> k & 1)) return go(k + 1, dep);
        for (unsigned m = 0; m < (1u << (n - 1)); m++) {
          if (++tries > 40 || R.budget < 0) return false;
          mk[k] = m;
          bool ch[6] = {}, ok = true;
          for (int a = 0; a < n; a++) lv[dep + 1].Q[a].copy(lv[dep].Q[a]);
          for (int i = 0; i < nc && ok; i++) {
            if (cr[i].d != k) continue;
            int g = -1;
            for (int z = 0; z < n && g < 0; z++) {
              int a = pos[z];
              if (!(cr[i].t >> a & 1)) continue;
              if (m >> z & 1) {
                g = a;
                break;
              }
              bool later = false;
              for (int y = z + 1; y < n; y++)
                if (cr[i].t >> pos[y] & 1) later = true;
              if (!later) g = a;
            }
            GSet &S = lv[dep + 1].Q[g];
            u64 p = pack(cr[i].q & gs[g]->cells, *gs[g]);
            if (!S.in(p)) {
              ch[g] = true;
              ok = S.add(p);
            }
          }
          for (int a = 0; a < n && ok; a++)
            if (ch[a]) ok = solve(R, *gs[a], lv[dep + 1].Q[a], nullptr);
          if (ok && go(k + 1, dep + 1)) return true;
        }
        mk[k] = 0;
        return false;
      };
      if (go(1, 0)) return true;
      if (tries > 40 || R.budget < 0 || nc == 0) return false;
    } while (n > 2 && next_permutation(pos, pos + n));
    return false;
  }
  bool rec(Run &R, const GT **gs, int n, unsigned used, int ev, int tri, string *out) const {
    if (R.leaves <= 0 || R.budget < 0) return false;
    int a = 0;
    while (a < w && (!R.odd[a] || (used >> a & 1))) a++;
    auto free = [&](int c) { return !(used >> c & 1) && !R.full[c]; };
    if (n >= 5) return false;
    if (a == w) {
      R.leaves--;
      if (leaf(R, gs, n, out)) return true;
      if (ev > 0)
        for (int i = 0; i < w; i++)
          if (free(i))
            for (int j = i + 1; j < w; j++)
              if (free(j)) {
                const GT &g = group(R, i, j, -1);
                if (!g.ok) continue;
                gs[n] = &g;
                if (rec(R, gs, n + 1, used | 1u << i | 1u << j, ev - 1, tri, out)) return true;
              }
      return false;
    }
    for (int b = 0; b < w; b++)
      if (b != a && free(b)) {
        const GT &g = group(R, min(a, b), max(a, b), -1);
        if (!g.ok) continue;
        gs[n] = &g;
        if (rec(R, gs, n + 1, used | 1u << a | 1u << b, ev, tri, out)) return true;
      }
    if (tri > 0)
      for (int b = a + 1; b < w; b++)
        if (R.odd[b] && free(b))
          for (int c = 0; c < w; c++)
            if (!R.odd[c] && free(c)) {
              int s[3] = {a, b, c};
              sort(s, s + 3);
              const GT &g = group(R, s[0], s[1], s[2]);
              if (!g.ok) continue;
              gs[n] = &g;
              if (rec(R, gs, n + 1, used | 1u << a | 1u << b | 1u << c, ev, tri - 1, out)) return true;
            }
    return false;
  }
  // tri: how many groups of three; work: how many steps at most
  bool operator()(bool win, U mine, U opp, U next, int tri, int work, string *out = nullptr) const {
    Run &R = ws();
    R.n.calls++;
    R.gen++;
    R.mine = mine;
    R.opp = opp;
    R.next = next;
    R.win = win;
    R.em = B.board & ~(mine | opp);
    R.W = B.winning(mine);
    R.E = B.lowers(B.low & ~(R.W >> 1), next);
    R.budget = work;
    collect(R.LO, B.board & ~mine, R.em);
    collect(R.LP, B.board & ~opp, R.em);
    R.leaves = 200;
    for (int c = 0; c < w; c++) {
      U col = U(B.colm) << (c * h);
      R.full[c] = (next & col) == 0;
      R.odd[c] = (R.E & B.top & col) != 0;
    }
    const GT *gs[8];
    bool r = rec(R, gs, 0, 0, 1, tri, out);
    if (!r && out && R.budget < 0) {}
    R.n.yes += r;
    return r;
  }
};
