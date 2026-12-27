// Does a player win, or never lose, on all boards with K + 2, K + 4, K + 6 and so on rows at once? See towers.h for the game that is played here, and tools/README.md.
//
//   search W K FIRST MOVES THREADS GB SECONDS
//
// FIRST is the first disc of p, or -1 if p is the second player. MOVES go on from there ("35": the opponent in column 3, p in column 5), or "". WRITE=file writes the
// strategy for `by connect4 "file"` (Search/TallWins.lean and Search/Tall.lean read it).
//
//   WIN=0     p only wants not to lose
//   TOWER=O   the middle column has more than K discs in the beginning, and an odd number of empty cells
//   TOWER=D   the middle column is full in the beginning
#include "../common/choose.h"
#include "../common/samples.h"
#include "towers.h"
using namespace towers;
static int INIT = 1; // first guesses (0: always 1 and 1)
static vector<Part> parts() { return {{"table.bin", (void *)tt, clusters * 64}, {"proved.bin", (void *)KP.k, (KP.mask + 1) * 8}}; }
// What a position looks like, in numbers, and the weights for the first guesses of new positions (weights.txt).
static const int NFE = 40;
static float LW[NFE];
static int LEARN = 0;
template <class U> static void feats(const Lowest<U> &B, U mine, U opp, U next, float *f) {
  int i = 0;
  U X = B.mineX(mine, opp, next), wp = B.winning(X), hi = B.pot(opp, next), wo = B.winning(opp | hi);
  U go = B.low & ~(wp >> 1), x = next & B.low, E = x;
  while ((x = (x & go & ~(B.top | (B.top >> 1))) << 2) != 0) E |= x;
  U T = (E << 1) & (B.low | B.rk), fr = 0;
  for (U a = next & B.low; a != 0; a &= a - 1) {
    U m = B.lo1(a);
    fr |= B.colOf(m) & B.low & ~(m - 1);
  }
  f[i++] = 1;
  f[i++] = pcn(fr) * 0.05f;
  f[i++] = pcn(U(E & B.top));
  f[i++] = pcn(U(next & B.low));
  f[i++] = pcn(U(next & (B.rk << 1)));
  f[i++] = pcn(U(next & (B.rk << 2)));
  f[i++] = pcn(U(next & B.rk));
  f[i++] = pcn(U((opp & B.top) << 1 & next));
  f[i++] = min(pcn(U(wp & T)), 6);
  f[i++] = min(pcn(U(wp & E)), 6);
  f[i++] = min(pcn(U(wo & E & fr)), 6);
  f[i++] = min(pcn(U(wo & T & fr)), 6);
  f[i++] = min(pcn(U(wp & fr & ~T & ~E)), 6);
  f[i++] = min(pcn(U(wo & fr & ~T & ~E)), 6);
  U a = opp | E | hi, m = X | T, v = B.unsup(opp) | (E & ~((X | T) << 1));
  bool own = false;
  int bad = 0;
  for (int d : {B.S, B.S + 1, B.S - 1}) {
    U y = m & (m >> d);
    int c = pcn(U(y & (y >> (2 * d))));
    own |= c > 0;
    f[i++] = min(c, 8);
    U z = a & (a >> d);
    z &= z >> (2 * d);
    U w = v | (v >> d);
    w |= w >> (2 * d);
    c = pcn(U(z & w));
    bad += c;
    f[i++] = min(c, 8);
  }
  f[i++] = own;
  f[i++] = bad == 0;
  f[i++] = own && bad == 0;
  U np = (X | fr | (next & B.rk << 1)), no = opp | fr | hi;
  for (int d : {1, B.S, B.S + 1, B.S - 1}) {
    U y = np & (np >> d);
    y &= y >> (2 * d);
    f[i++] = pcn(y) * 0.1f;
    U z = no & (no >> d);
    z &= z >> (2 * d);
    f[i++] = pcn(z) * 0.1f;
    auto two = [&](U t) {
      U p = t >> d, q = t >> (2 * d), r = t >> (3 * d);
      return U((t & (p | q | r)) | (p & (q | r)) | (q & r));
    };
    f[i++] = pcn(U(y & two(X))) * 0.3f;
    f[i++] = pcn(U(z & two(opp))) * 0.3f;
  }
  while (i < NFE) f[i++] = 0;
}
template <class U> struct TS {
  Lowest<U> B;
  Rules<U> O{B};
  TS(int w, int K) : B(w, K) {}
  struct Rep {
    U mine, next;
    K2 k;
    u32 pn, dn;
  };
  struct Mv {
    U opp;
    int n;
    Rep r[24];
  };
  static const int MM = 24;
  struct Th {
    u64 stopAt = ~0ULL;
    u64 nodes = 0;
    K2 path[160];
    int abortTo = 1000;
    u64 tick = 0;
    Mv *st;
  };
  inline K2 key(U mine, U next) const { return hk(B.key(mine, next), U(0)); }
  int classify(U mine, U opp, U next) const {
    if (LEAN_DRAW()) return O.good(mine, opp, next) ? 1 : (B.winning(opp) & next & B.low) != 0 ? 0 : 2;
    if ((B.winning(opp) & next & B.low) != 0 || !O.quiet(mine, opp)) return 0;
    if (O.good(mine, opp, next)) return 1;
    if ((next & (B.low | (B.rk << 1))) == 0) return WIN ? 0 : 1; // all columns are full
    return 2;
  }
  void guess(U mine, U opp, U next, Rep &R) const {
    R.pn = R.dn = 1;
    sample(mine, opp, next);
    if (!INIT) return;
    if (LEARN) {
      float f[NFE];
      feats(B, mine, opp, next, f);
      float s = 0;
      for (int i = 0; i < NFE; i++) s += f[i] * LW[i];
      R.pn = (u32)(1.5f + min(exp2f(LA - LB * s), LMAX));
      R.dn = (u32)(1.5f + min(exp2f(LC + LD * s), LMAX));
      return;
    }
    U th = B.winning(B.mineX(mine, opp, next));
    int c = 0;
    for (U r = next & B.low; r != 0; r &= r - 1) {
      U m = B.lo1(r);
      if ((th & (m << 1)) == 0) c++;
    }
    c += pcn(U(next & (B.rk << 1)));
    R.pn = max(1, c);
  }
  // q's move m, and what p can do: the positions after it, with the column of p's disc (-1: on top, above row K). 0: nothing to do, because p wins at once or can't
  // lose any more. -1: q wins. Else the number of answers.
  // For draws a move in row K-1 comes in two parts: if there are rows above, p answers on top (part 1), and if not, somewhere else (part 0).
  struct A3 {
    U a, b, c;
    int d;
  };
  int inParts(U m) const { return LEAN_DRAW() && (m & B.top) != 0 ? 2 : 1; }
  int answers(U mine, U opp, U next, U m, int part, A3 *r) const {
    U W = B.winning(mine) & B.low;
    if (LEAN_DRAW()) {
      U o = opp | (m & B.low), nx = (m & B.low) != 0 ? U((next ^ m) | (m << 1)) : U((next ^ m) | (m >> 1));
      if ((m & B.low) != 0 && !O.quiet(mine, o)) return -1;
      if ((W & nx) != 0) return 0;
      if (part) {
        r[0] = {mine, o, U((next ^ m) | (m << 2)), -1};
        return 1;
      }
      return O.good(mine, o, nx) ? 0 : rest(mine, o, nx, W, r);
    }
    if ((m & B.low) != 0) {
      U o = opp | m;
      if (!O.quiet(mine, o)) return -1;
      if ((m & B.top) != 0) {
        if ((W & (next ^ m)) != 0) return 0;
        r[0] = {mine, o, U((next ^ m) | (m << 2)), -1};
        return 1;
      }
      U nx = (next ^ m) | (m << 1);
      return rest(mine, o, nx, W, r);
    }
    return rest(mine, opp, U((next ^ m) | (m << 1)), W, r);
  }
  int rest(U mine, U o, U nx, U W, A3 *r) const {
    if ((W & nx) != 0) return 0;
    U t = B.winning(o) & B.low & nx;
    if ((t & (t - 1)) != 0) return -1;
    int n = 0;
    for (int d = 0; d < B.w; d++) {
      U y = nx & (B.wide << (d * B.S)) & (t != 0 ? t : U(B.low | (B.rk << 1)));
      if (y == 0) continue;
      if ((y & B.low) != 0) r[n++] = {U(mine | y), o, U((nx ^ y) | (y << 1)), d};
      else r[n++] = {mine, o, U((nx ^ y) | (y >> 1)), d};
    }
    return n == 0 ? -1 : n;
  }
  int expand(U mine, U opp, U next, Mv *ms) const {
    int n = 0;
    U room = next & (B.low | (B.rk << 1));
    if (room == 0) return WIN ? -1 : 0;
    for (; room != 0; room &= room - 1)
      for (int part = inParts(B.lo1(room)); part-- > 0;) {
        A3 a[24];
        int z = answers(mine, opp, next, B.lo1(room), part, a);
        if (z == 0) continue;
        if (z < 0) return -1;
        Mv &M = ms[n];
        M.opp = a[0].b;
        M.n = 0;
        bool ok = false;
        for (int j = 0; j < z; j++) {
          K2 kk = key(a[j].a, a[j].c);
          V x;
          u32 pn = 0, dn = 0;
          if (look(kk, x)) {
            if (x.pn == 0) {
              ok = true;
              break;
            }
            if (x.dn == 0) continue;
            pn = x.pn;
            dn = x.dn;
          } else if (KP.has(kk)) {
            ok = true;
            break;
          } else {
            int cl = classify(a[j].a, a[j].b, a[j].c);
            if (cl == 1) {
              ok = true;
              break;
            }
            if (cl == 0) continue;
          }
          Rep &R = M.r[M.n++];
          R.mine = a[j].a;
          R.next = a[j].c;
          R.k = kk;
          if (dn != 0) {
            R.pn = pn;
            R.dn = dn;
          } else guess(R.mine, M.opp, R.next, R);
        }
        if (ok) continue;
        if (M.n == 0) return -1;
        n++;
      }
    return n;
  }
  double search(Th &t, int dep, U mine, U opp, U next, K2 key, u32 tp, u32 td) {
    t.nodes++;
    t.path[dep] = key;
    Mv *ms = t.st + dep * MM;
    double base = 0;
    {
      V x;
      if (look(key, x)) {
        if (x.pn == 0 || x.dn == 0) return 1;
        base = exp2(x.work / 16.0);
      } else if (KP.has(key)) {
        store(key, 0, NEV, 16);
        return 1;
      }
    }
    double my = 1;
    int n = expand(mine, opp, next, ms);
    if (n < 0) {
      store(key, NEV, 0, base + my);
      return my;
    }
    for (;;) {
      if (n == 0) {
        store(key, 0, NEV, base + my);
        KP.add(key);
        return my;
      }
      u32 pn = 0, dn = NEV, di[24], pi[24];
      int ci[24];
      for (int i = 0; i < n; i++) {
        u64 d = 0;
        u32 p = NEV;
        int c = 0;
        for (int j = 0; j < ms[i].n; j++) {
          Rep &R = ms[i].r[j];
          d += R.dn;
          p = min(p, R.pn);
          c += vc[(R.k.ix >> 7) & VCM].load(memory_order_relaxed);
        }
        di[i] = d >= NEV ? NEV - 1 : (u32)d;
        pi[i] = p;
        ci[i] = c;
        pn = min<u64>(NEV - 1, (u64)pn + p);
        dn = min(dn, di[i]);
      }
      if (dep == 0) {
        rpn.store(pn, memory_order_relaxed);
        rdn.store(dn, memory_order_relaxed);
      }
      if (pn >= tp || dn >= td || t.nodes >= t.stopAt || done.load(memory_order_relaxed)) {
        store(key, pn, dn, base + my);
        return my;
      }
      int bi = 0;
      double be = 1e30;
      for (int i = 0; i < n; i++) {
        double e = di[i] * (1 + ci[i] * 0.5) + ci[i];
        if (e < be) {
          be = e;
          bi = i;
        }
      }
      u32 d2 = NEV;
      for (int i = 0; i < n; i++)
        if (i != bi) d2 = min(d2, di[i]);
      Mv &M = ms[bi];
      int bj = 0;
      be = 1e30;
      for (int j = 0; j < M.n; j++) {
        int c = vc[(M.r[j].k.ix >> 7) & VCM].load(memory_order_relaxed);
        double e = M.r[j].pn * (1 + c * 0.125) + c * 0.5;
        if (e < be) {
          be = e;
          bj = j;
        }
      }
      u32 p2 = NEV;
      for (int j = 0; j < M.n; j++)
        if (j != bj) p2 = min(p2, M.r[j].pn);
      Rep &R = M.r[bj];
      u64 T = min<u64>(td, (u64)d2 + 1 + d2 / 4);
      T = max<u64>(T, (u64)di[bi] + 1 + di[bi] / 8);
      T = min<u64>(NEV, T - (di[bi] - min(R.dn, di[bi])));
      u64 P = min<u64>((u64)tp - (pn - min(pn, pi[bi])), (u64)p2 + 1 + p2 / 4);
      P = max<u64>(P, (u64)R.pn + 1 + R.pn / 8);
      P = min<u64>(P, NEV);
      auto &cnt = vc[(R.k.ix >> 7) & VCM];
      cnt.fetch_add(1, memory_order_relaxed);
      my += search(t, dep + 1, R.mine, M.opp, R.next, R.k, (u32)P, (u32)T);
      cnt.fetch_sub(1, memory_order_relaxed);
      if (t.abortTo < dep) return my;
      t.abortTo = 1000;
      if ((++t.tick & 63) == 0)
        for (int l = 0; l < dep; l++) {
          V x;
          if (look(t.path[l], x) && (x.pn == 0 || x.dn == 0)) {
            t.abortTo = l;
            return my;
          }
        }
      {
        V x;
        if (look(key, x) && (x.pn == 0 || x.dn == 0)) return my;
      }
      int k = 0;
      bool dead = false;
      for (int i = 0; i < n; i++) {
        Mv &Q = ms[i];
        bool ok = false;
        int m = 0;
        for (int j = 0; j < Q.n; j++) {
          V x;
          if (look(Q.r[j].k, x)) {
            if (x.pn == 0) {
              ok = true;
              break;
            }
            if (x.dn == 0) continue;
            Q.r[j].pn = x.pn;
            Q.r[j].dn = x.dn;
          }
          if (m != j) Q.r[m] = Q.r[j];
          m++;
        }
        if (ok) continue;
        Q.n = m;
        if (m == 0) {
          dead = true;
          break;
        }
        if (k != i) memcpy((void *)&ms[k], (void *)&Q, sizeof(Mv));
        k++;
      }
      if (dead) {
        store(key, NEV, 0, base + my);
        return my;
      }
      n = k;
    }
  }
  int solve(U mine, U opp, U next, int threads, double limit, bool verbose) {
    int c = classify(mine, opp, next);
    if (c != 2) return c;
    K2 k = key(mine, next);
    double t0 = now();
    vector<thread> ts;
    vector<Th> th(threads);
    for (auto &t : th) t.st = (Mv *)aligned_alloc(64, (sizeof(Mv) * MM * 160 + 63) / 64 * 64);
    auto over = [&](V &x) { return look(k, x) && (x.pn == 0 || x.dn == 0); };
    V x;
    double last = t0;
    for (;;) {
      done = false;
      ts.clear();
      for (int i = 0; i < threads; i++)
        ts.emplace_back([&, i] {
          for (;;) {
            V y;
            if (over(y) || done.load(memory_order_relaxed)) break;
            th[i].abortTo = 1000;
            search(th[i], 0, mine, opp, next, k, NEV, NEV);
          }
          done = true;
          handIn();
        });
      while (!done) {
        usleep(verbose ? 20000 : 1000);
        if (now() - t0 > limit) done = true;
        if (verbose) saveIfAsked(parts());
        if (verbose && now() - last >= 60) {
          last = now();
          u64 n = 0;
          for (auto &t : th) n += t.nodes;
          printf("  %.0fs nodes %.3fG root pn %u dn %u\n", now() - t0, n * 1e-9, rpn.load(), rdn.load());
          fflush(stdout);
        }
      }
      for (auto &t : ts) t.join();
      if (over(x) || now() - t0 > limit) break;
    }
    u64 n = 0;
    for (auto &t : th) {
      n += t.nodes;
      free(t.st);
    }
    int r = over(x) ? (x.pn == 0 ? 1 : 0) : -1;
    if (verbose) printf("  %s %.1fs, %.2fM nodes\n", r == 1 ? "yes" : r == 0 ? "no" : "?", now() - t0, n * 1e-6);
    fflush(stdout);
    if (verbose)
      writeSamples(
          NFE,
          [&](const Sample &x) {
            V v;
            return !look(key((U)x.a, (U)x.c), v) || (v.pn != 0 && v.dn != 0) ? -1 : v.pn == 0;
          },
          [&](const Sample &x, float *f) { feats(B, (U)x.a, (U)x.b, (U)x.c, f); });
    return r;
  }
  struct P3 {
    U a, b, c;
  };
  template <class F> static void par(size_t n, F f) {
    if (n < 3 || PL.T == 1) {
      for (size_t i = 0; i < n; i++) f(i, 0);
      return;
    }
    atomic<size_t> ix{0};
    PL.run([&](int k) {
      for (;;) {
        size_t i = ix++;
        if (i >= n) return;
        f(i, k);
      }
    });
  }
  typedef array<u64, 2> PK;
  struct PH {
    size_t operator()(const PK &x) const { return x[0] ^ mix(x[1]); }
  };
  PK pk(P3 x) const {
    u128 k = (u128)B.key(x.a, x.c);
    return {mix((u64)k), (u64)(k >> 64)};
  }
  // the strategy: all positions that can come up with proved answers (at most `cap` with a choice), then few of them, then the text in the order in which Lean reads it
  size_t smaller(U mine, U opp, U next, const char *file, int first, size_t cap) {
    done = false;
    double t0 = now();
    vector<Th> th(PL.T);
    for (auto &t : th) t.st = (Mv *)aligned_alloc(64, (sizeof(Mv) * MM * 160 + 63) / 64 * 64);
    struct Nd {
      P3 p;
      vector<vector<u32>> need;
    };
    vector<Nd> G;
    unordered_map<PK, u32, PH> at;
    auto add = [&](P3 x) {
      auto r = at.emplace(pk(x), (u32)G.size());
      if (r.second) G.push_back({x, {}});
      return r.first->second;
    };
    auto proved = [&](P3 x) {
      V v;
      K2 k = key(x.a, x.c);
      return (look(k, v) && v.pn == 0) || KP.has(k);
    };
    atomic<size_t> lost{0}, hardN{0};
    add({mine, opp, next});
    double last = t0;
    struct Rs {
      vector<vector<P3>> need;
    };
    struct Hd {
      size_t i, n;
      vector<P3> c;
    };
    for (size_t lo = 0; lo < G.size();) {
      size_t hi = min(G.size(), lo + 200000);
      vector<Rs> rs(hi - lo);
      vector<vector<Hd>> hd(PL.T);
      bool wide = G.size() < cap;
      par((hi - lo + 15) / 16, [&](size_t c, int kk) {
        for (size_t i = lo + c * 16; i < min(hi, lo + (c + 1) * 16); i++) {
          P3 e = G[i].p;
          for (U room = e.c & (B.low | (B.rk << 1)); room != 0; room &= room - 1)
            for (int part = inParts(B.lo1(room)); part-- > 0;) {
              A3 a[24];
              int z = answers(e.a, e.b, e.c, B.lo1(room), part, a);
              if (z == 0) continue;
              if (z < 0) {
                printf("q wins\n");
                exit(1);
              }
              bool easy = false;
              for (int j = 0; j < z && !easy; j++) easy = O.good(a[j].a, a[j].b, a[j].c);
              if (easy) continue;
              vector<P3> r;
              for (int j = 0; j < z; j++) {
                P3 x{a[j].a, a[j].b, a[j].c};
                if (proved(x)) r.push_back(x);
              }
              if (r.empty()) {
                lost++;
                vector<P3> cd;
                for (int j = 0; j < z; j++) {
                  P3 x{a[j].a, a[j].b, a[j].c};
                  if (classify(x.a, x.b, x.c) == 2) cd.push_back(x);
                }
                Th &t = th[kk];
                for (u64 L : {(u64)20000, (u64)200000}) {
                  for (auto &x : cd) {
                    K2 k = key(x.a, x.c);
                    t.stopAt = t.nodes + L;
                    t.abortTo = 1000;
                    search(t, 0, x.a, x.b, x.c, k, NEV, NEV);
                    if (proved(x)) {
                      r.push_back(x);
                      break;
                    }
                  }
                  if (!r.empty()) break;
                }
                t.stopAt = ~0ULL;
                if (r.empty()) hd[kk].push_back({i, rs[i - lo].need.size(), cd});
              }
              rs[i - lo].need.push_back(r);
            }
        }
      });
      for (auto &v : hd)
        for (auto &h : v) {
          hardN++;
          bool ok = false;
          for (double lim = 0.1; !ok; lim *= 4) {
            for (auto &x : h.c)
              if (solve(x.a, x.b, x.c, PL.T, lim, false) == 1 || proved(x)) {
                rs[h.i - lo].need[h.n].push_back(x);
                ok = true;
                break;
              }
            done = false;
            if (lim > 1e5) {
              printf("no answer\n");
              return 0;
            }
          }
          done = false;
          if (now() - last > 30) {
            last = now();
            printf("  %zu positions looked at, %zu known, %zu lost, %zu of them hard, %.0fs\n", lo, G.size(), (size_t)lost, (size_t)hardN,
                   now() - t0);
            fflush(stdout);
          }
        }
      for (size_t i = lo; i < hi; i++)
        for (auto &r : rs[i - lo].need) {
          vector<u32> v;
          for (auto &x : r)
            if (wide || at.count(pk(x))) {
              u32 y = add(x);
              bool twice = false;
              for (u32 q : v) twice |= q == y;
              if (!twice) v.push_back(y);
            }
          if (v.empty()) v.push_back(add(r[0]));
          G[i].need.push_back(v);
        }
      lo = hi;
      if (now() - last > 30) {
        last = now();
        printf("  %zu positions looked at, %zu known, %zu lost, %zu of them hard, %.0fs\n", lo, G.size(), (size_t)lost, (size_t)hardN,
               now() - t0);
        fflush(stdout);
      }
    }
    size_t n = G.size();
    printf("  %zu positions can come up, %zu lost, %zu of them hard, %.0fs\n", n, (size_t)lost, (size_t)hardN, now() - t0);
    fflush(stdout);
    vector<float> cost(n, 1), ref(n, 1);
    vector<u32> ord(n);
    for (size_t i = 0; i < n; i++) ord[i] = i;
    auto dep = [&](u32 i) { return pcn(U(G[i].p.a | G[i].p.b)) * 4 + pcn(U(G[i].p.c & (B.rk | (B.rk << 2)))); };
    stable_sort(ord.begin(), ord.end(), [&](u32 a, u32 b) { return dep(a) > dep(b); });
    size_t best = ~0ULL;
    vector<uint8_t> keep;
    for (int it = 0; it < 12; it++) {
      for (u32 i : ord) {
        float c = 1;
        for (auto &w : G[i].need) {
          float b = 1e30f;
          for (u32 x : w) b = min(b, cost[x]);
          c += b;
        }
        cost[i] = c / max(1.0f, ref[i]);
      }
      vector<uint8_t> sel(n, 0);
      vector<u32> q{0};
      sel[0] = 1;
      vector<float> uses(n, 0);
      for (size_t z = 0; z < q.size(); z++) {
        u32 i = q[z];
        for (auto &w : G[i].need) {
          u32 bx = 0;
          float b = 1e30f;
          bool have = false;
          for (u32 x : w)
            if (sel[x] && (!have || cost[x] < b)) {
              b = cost[x];
              bx = x;
              have = true;
            }
          if (!have)
            for (u32 x : w)
              if (cost[x] < b) {
                b = cost[x];
                bx = x;
              }
          uses[bx]++;
          if (!sel[bx]) {
            sel[bx] = 1;
            q.push_back(bx);
          }
        }
      }
      if (q.size() < best) {
        best = q.size();
        keep = sel;
      }
      for (size_t i = 0; i < n; i++) ref[i] = (ref[i] + 2 * uses[i]) / 3;
    }
    printf("  chosen %zu, %.0fs\n", best, now() - t0);
    fflush(stdout);
    // the local search of the shrinker
    if (PSEC > 0) {
      Graph P;
      P.N = n;
      P.no.push_back(0);
      P.ao.push_back(0);
      for (size_t i = 0; i < n; i++) {
        for (auto &w : G[i].need) {
          for (u32 x : w) P.al.push_back(x);
          P.ao.push_back(P.al.size());
          P.own.push_back((u32)i);
        }
        P.no.push_back(P.own.size());
      }
      P.M = P.own.size();
      P.ro.assign(n + 2, 0);
      for (u32 x : P.al) P.ro[x + 2]++;
      for (u64 i = 0; i < n; i++) P.ro[i + 2] += P.ro[i + 1];
      P.rv.resize(P.al.size());
      for (u64 m = 0; m < P.M; m++)
        for (u64 i = P.ao[m]; i < P.ao[m + 1]; i++) P.rv[P.ro[P.al[i] + 1]++] = (u32)m;
      SharedChoice Q(P);
      Q.sel = keep;
      Q.cnt.assign(P.M, 0);
      Q.lk.assign(P.M, 0);
      long tot = 0;
      for (u64 x = 0; x < n; x++)
        if (Q.sel[x]) {
          tot++;
          for (u64 i = P.ro[x]; i < P.ro[x + 1]; i++) Q.cnt[P.rv[i]]++;
        }
      SharedChoice::W w0;
      for (u64 x = n; x-- > 1;)
        if (Q.sel[x] && !Q.needed((u32)x)) {
          w0.delta = 0;
          Q.put(w0, (u32)x, 0);
          Q.cascade(w0, (u32)x);
          Q.rel(w0);
          tot += w0.delta;
        }
      Q.total = tot;
      Q.run([&](size_t c, auto f) { par(c, f); }, PSEC, PT, 1);
      for (u64 x = n; x-- > 1;)
        if (Q.sel[x] && !Q.needed((u32)x)) {
          w0.delta = 0;
          Q.put(w0, (u32)x, 0);
          Q.cascade(w0, (u32)x);
          Q.rel(w0);
        }
      size_t r = 0;
      for (u64 x = 0; x < n; x++) r += Q.sel[x];
      u64 gp = Q.gaps();
      printf("  local search: %ld -> %zu, %llu gaps\n", tot, r, (unsigned long long)gp);
      if (gp == 0 && r < best) {
        best = r;
        keep = Q.sel;
      }
    }
    vector<P3> q{{mine, opp, next}};
    unordered_map<PK, u32, PH> seen;
    seen[pk(q[0])] = 0;
    string out;
    const char *dg = "0123456789abcdefghijk";
    if (first >= 0) out.push_back(dg[first]);
    auto kept = [&](P3 x) {
      auto z = at.find(pk(x));
      return z != at.end() && keep[z->second];
    };
    for (size_t i = 0; i < q.size(); i++) {
      P3 e = q[i];
      for (U room = e.c & (B.low | (B.rk << 1)); room != 0; room &= room - 1)
        for (int part = inParts(B.lo1(room)); part-- > 0;) {
          A3 a[24];
          int z = answers(e.a, e.b, e.c, B.lo1(room), part, a);
          if (z == 0) continue;
          int bj = -1, bs = 9;
          for (int j = 0; j < z; j++) {
            P3 x{a[j].a, a[j].b, a[j].c};
            int s = O.good(x.a, x.b, x.c) ? 0 : seen.count(pk(x)) ? 1 : kept(x) ? 2 : 9;
            if (s < bs) {
              bs = s;
              bj = j;
            }
          }
          if (bj < 0) {
            printf("no answer in the choice\n");
            return 0;
          }
          if (a[bj].d >= 0) out.push_back(dg[a[bj].d]);
          if (bs == 2) {
            P3 x{a[bj].a, a[bj].b, a[bj].c};
            seen[pk(x)] = 1;
            q.push_back(x);
          }
        }
    }
    printf("  written: %zu positions, %zu answers, %.0fs\n", q.size(), out.size(), now() - t0);
    string wr;
    for (size_t i = 0; i < out.size(); i += 100) wr += out.substr(i, 100) + "\n";
    if (file) {
      FILE *f = fopen(file, "w");
      fwrite(wr.data(), 1, wr.size(), f);
      fclose(f);
    }
    for (auto &t : th) free(t.st);
    return q.size();
  }
  // q's and p's moves in turn (p's first disc in column `first` before that): "35" means q in column 3, p in column 5
  int run(int first, const char *moves, int threads, double limit) {
    U mine = 0, opp = 0, next = B.bottom;
    auto put = [&](U &who, int c) {
      U m = next & (B.colm << (c * B.S));
      who |= m;
      next = (next ^ m) | (m << 1);
    };
    if (const char *tw = getenv("TOWER")) {
      int c = B.w / 2;
      U col = B.wide << (c * B.S);
      next &= ~col;
      for (int r = 0; r < B.K; r++) (r % 2 ? opp : mine) |= U(1) << (c * B.S + r);
      next |= U(1) << (c * B.S + B.K + (tw[0] == 'O' ? 1 : 2));
    }
    if (first >= 0) put(mine, first);
    bool us = false;
    for (const char *p = moves; *p; p++) {
      put(us ? mine : opp, *p - '0');
      us = !us;
    }
    int r = solve(mine, opp, next, threads, limit, true);
    if (r == 1 && getenv("WRITE")) {
      if (WIN && (CALM || TOPW)) printf("Lean doesn't know the rule for diagonal lines in the highest rows, so there's no file\n");
      else if (!WIN && CALM) printf("Lean doesn't know this rule for draws, so there's no file\n");
      else smaller(mine, opp, next, getenv("WRITE"), first, (size_t)option("CAP", 3000000));
    }
    return r;
  }
};
int main(int argc, char **argv) {
  if (argc < 8) {
    printf("search W K FIRST MOVES THREADS GB SECONDS\n");
    return 1;
  }
  WIN = (int)option("WIN", 1);
  CALM = (int)option("CALM", 0);
  TOPW = (int)option("TOPW", 0);
  INIT = (int)option("INIT", 1);
  SAMPLE = (int)option("SAMPLE", 0);
  PSEC = option("PSEC", 10);
  PT = option("PT", 3);
  learnOptions("2,1.5,4,1.5,10000");
  learnOptions(getenv("LP"));
  if (WIN && !getenv("PLAIN")) {
    string name = getenv("LEARN") ? getenv("LEARN") : beside("weights.txt");
    FILE *f = fopen(name.c_str(), "r");
    for (int i = 0; i < NFE; i++)
      if (!f || fscanf(f, "%f", &LW[i]) != 1) {
        printf("bad weights in %s\n", name.c_str());
        return 1;
      }
    fclose(f);
    LEARN = 1;
  }
  int w = atoi(argv[1]), K = atoi(argv[2]), first = atoi(argv[3]), threads = atoi(argv[5]);
  double seconds = atof(argv[7]);
  clusters = (u64)(atof(argv[6]) * 1e9 / 64);
  tt = bigTable(clusters);
  vc = (atomic<uint8_t> *)calloc(VCM + 1, 1);
  PL.start(threads);
  u64 cap = 1;
  while (cap < option("KEEP", 0.125) * (1ULL << 30)) cap <<= 1;
  KP.init(cap);
  resume(parts());
  int r = w * (K + 4) <= 64 ? TS<u64>(w, K).run(first, argv[4], threads, seconds) : TS<u128>(w, K).run(first, argv[4], threads, seconds);
  printf("%d columns, %d exact rows, %s player %s, moves %s: %s\n", w, K, first < 0 ? "second" : "first", WIN ? "wins" : "doesn't lose",
         argv[4],
         r == 1   ? "PROVED"
         : r == 0 ? "no"
                  : "?");
  fflush(stdout);
  _exit(0); // the threads of the pool are still waiting
}
