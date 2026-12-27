// Does a player win on a board, or never lose, and with which strategy? A parallel proof-number search for boards of any size.
//
//   search W H first|second win|draw COLUMN THREADS GB FILE
//   search pos W H win|draw MOVES THREADS GB [FILE]
//
// COLUMN is the first disc of the first player, or -1 for the middle (for `second` it doesn't matter). GB is the size of the table. FILE gets the strategy, in the format
// that Search/Strategy.lean reads. MOVES are like p3q3p3: p has moved last. The options are environment variables, see README.md.
#include "../common/samples.h"
#include "features.h"
#include "groups.h"
static int INIT = 1;  // first guesses for new positions (0: always 1 and 1)
static int ONLY = -1; // only this column for the first disc of the opponent
static int ORD = 1;   // which of several equal answers comes first: 1 is on top, or else not far away
static K2 ROOT{0, 0};
// The rule with groups costs as much as several nodes. So it's asked once for each position, when the search has spent S1 (is it a yes?) or S2 (a no?) nodes on it.
static double S1 = -1, S2 = -1;
static int TRI = 0, TRI2 = 0, WORK = 3000; // groups of three (0: only two), for a yes and for a no; the most steps in one small game
static atomic<u64> *seenBits[2];
static u64 seenMask;
static inline bool once(int w, K2 k) {
  u64 b = (k.ix ^ (k.fp >> 7)) & seenMask;
  auto &x = seenBits[w][b >> 6];
  u64 m = 1ULL << (b & 63);
  if (x.load(memory_order_relaxed) & m) return false;
  return !(x.fetch_or(m, memory_order_relaxed) & m);
}
static atomic<u64> SC[2], SY[2]; // how often it was asked, and how often it said yes
static vector<Part> parts() {
  return {{"table.bin", (void *)tt, clusters * 64},
          {"proved.bin", (void *)KP.k, (KP.mask + 1) * 8},
          {"asked0.bin", (void *)seenBits[0], (seenMask + 1) / 8},
          {"asked1.bin", (void *)seenBits[1], (seenMask + 1) / 8}};
}
// The table of a search for the other player that has just ended with a no: it knows an answer to each move of ours.
static E *ttOld = nullptr;
static u64 clustersOld = 0;
static inline bool lookOld(K2 k, V &r) { return lookAt(ttOld + CL * (u64)(((u128)k.ix * clustersOld) >> 64), k, r); }
template <class U> struct Solver {
  bool useOld = false;
  Cg<U> B;
  bool win;
  Strong<U> ST;
  Solver(int w, int h, bool wi) : B(w, h), win(wi), ST(B) {}
  struct Rep {
    U mine, next;
    K2 k;
    u32 pn, dn;
    float pr;
  };
  struct Mv {
    U opp;
    int n;
    int mc;
    Rep r[20];
  };
  struct Th {
    u64 nodes = 0, evals = 0;
    K2 path[96];
    int abortTo = 1000;
    u64 tick = 0;
    u64 stopAt = ~0ULL;
    Mv *st;
  };
  static const int DEP = 96;
  static Mv *stack() { return (Mv *)aligned_alloc(64, (sizeof(Mv) * 20 * DEP + 63) / 64 * 64); }
  inline K2 key(U mine, U next) const {
    U a = B.mirror(mine), b = B.mirror(next);
    bool f = a < mine || (a == mine && b < next);
    return hk(f ? a : mine, f ? b : next);
  }
  static const int CB = 17;
  struct Cc {
    u64 e[1 << CB];
  };
  struct Hold {
    Cc *c;
    Hold() { c = (Cc *)calloc(1, sizeof(Cc)); }
    ~Hold() { free(c); }
  };
  static Cc &cache() {
    static thread_local Hold h;
    return *h.c;
  }
  inline bool settledC(bool wi, U mine, U opp, U next, K2 h, int who) const {
    u64 t = (h.fp & ~7ULL) | who | 4;
    auto &e = cache().e[(h.ix >> 9) & ((1 << CB) - 1)];
    if ((e & ~1ULL) == t) return e & 1;
    bool r = B.settled(wi, mine, opp, next) || (wi ? B.waitA(mine, opp, next) : B.safeA(mine, opp, next)) != -2;
    e = t | r;
    return r;
  }
  inline bool plainC(U mine, U opp, U next) const { return B.settled(win, mine, opp, next); }
  // between equal answers: on top, or else not far away
  inline float prior(int m, int d) const {
    int a = B.co[m], c = B.co[d];
    return d == m + 1 && a == c ? 0.3f : 0.2f / (1 + abs(a - c));
  }
  // the older search was for the other player: has it shown that each of their moves fails? The work that took, or -1
  double old(U mine, U opp, U next) const {
    double w = 0;
    U wq = B.winning(mine);
    for (U r = next; r != 0; r &= r - 1) {
      U d = B.lo1(r), nx = B.up(next, d);
      if ((wq & nx) != 0) continue;
      if (nx == 0) {
        if (win) return -1;
        continue;
      }
      K2 k = key(opp | d, nx);
      V x;
      if (!lookOld(k, x) || x.dn != 0) return -1;
      w += exp2(x.work / 16.0);
    }
    return w;
  }
  int classify(U mine, U opp, U next, U ow, K2 k) const {
    if (next == 0) return win ? 0 : 1;
    if ((ow & next) != 0) return 0;
    if (settledC(win, mine, opp, next, k, 0)) return 1;
    return useOld && old(mine, opp, next) >= 0 ? 1 : 2;
  }
  int classify(U mine, U opp, U next) const { return classify(mine, opp, next, B.winning(opp), key(mine, next)); }
  static inline U repl(U th, U next, U bottom) {
    U must = th & next;
    U t = must == 0 ? next : (must & (must - 1)) != 0 ? U(0) : must;
    return t & ~((th & ~bottom) >> 1);
  }
  // a first guess for a new position, with the opponent to move
  inline void guess(U mine, U opp, U next, Rep &R) const {
    R.pn = R.dn = 1;
    sample(mine, opp, next);
    if (!INIT) return;
    if (LEARN) {
      float s = score(B, mine, opp, next);
      float a = exp2f(LA - LB * s), b = exp2f(LC + LD * s);
      R.pn = (u32)(1.5f + min(a, LMAX));
      R.dn = (u32)(1.5f + min(b, LMAX));
      return;
    }
    U w = B.winning(mine);
    int c = (w & next) != 0 ? 1 : max(1, pcn(U(next & ~((w & ~B.bottom) >> 1))));
    R.pn = c;
  }
  inline U rooms(U next, K2 k) const { return ONLY >= 0 && k == ROOT ? U(next & (B.colm << (ONLY * B.h))) : next; }
  int expand(Th &t, U mine, U opp, U next, Mv *ms, U room) const {
    U wins = B.winning(mine);
    int n = 0;
    for (; room != 0; room &= room - 1) {
      U m = B.lo1(room), o = opp | m, nx = B.up(next, m);
      if ((wins & nx) != 0) continue;
      if (nx == 0) {
        if (win) return -1;
        continue;
      }
      U ow = B.winning(o), r = repl(ow, nx, B.bottom);
      if (r == 0) return -1;
      if ((ow & nx) == 0 && settledC(!win, o, mine, nx, hk(o, nx), 2)) return -1;
      Mv &M = ms[n];
      M.opp = o;
      M.n = 0;
      M.mc = cz(m);
      bool ok = false;
      for (U q = r; q != 0; q &= q - 1) {
        U d = B.lo1(q);
        Rep &R = M.r[M.n];
        R.pr = ORD ? prior(M.mc, cz(d)) : 0;
        R.mine = mine | d;
        R.next = B.up(nx, d);
        R.k = key(R.mine, R.next);
        __builtin_prefetch(cl(R.k.ix));
        M.n++;
      }
      int k = 0;
      for (int j = 0; j < M.n; j++) {
        V x;
        if (look(M.r[j].k, x)) {
          if (x.pn == 0) {
            ok = true;
            break;
          }
          if (x.dn == 0) continue;
          M.r[k] = M.r[j];
          M.r[k].pn = x.pn;
          M.r[k].dn = x.dn;
          k++;
        } else {
          M.r[k] = M.r[j];
          M.r[k].pn = 0;
          k++;
        }
      }
      if (ok) continue;
      M.n = k;
      k = 0;
      for (int j = 0; j < M.n; j++) {
        if (M.r[j].pn == 0) {
          t.evals++;
          int c = classify(M.r[j].mine, o, M.r[j].next, ow, M.r[j].k);
          if (c == 1) {
            ok = true;
            break;
          }
          if (c == 0) continue;
          M.r[k] = M.r[j];
          guess(M.r[k].mine, o, M.r[k].next, M.r[k]);
          k++;
        } else {
          M.r[k] = M.r[j];
          k++;
        }
      }
      if (ok) continue;
      M.n = k;
      if (k == 0) return -1;
      n++;
    }
    return n;
  }
  double search(Th &t, int dep, U mine, U opp, U next, K2 key, u32 tp, u32 td) {
    t.nodes++;
    t.path[dep] = key;
    Mv *ms = t.st + dep * 20;
    V own;
    double base = 0;
    if (look(key, own)) {
      if (own.pn == 0 || own.dn == 0) return 1;
      base = exp2(own.work / 16.0);
    } else if (KP.has(key)) {
      store(key, 0, NEV, 16);
      return 1;
    }
    double my = 1;
    if (S1 >= 0 && base >= S1 && once(0, key)) {
      SC[0].fetch_add(1, memory_order_relaxed);
      my += 8;
      if (ST(win, mine, opp, next, TRI, WORK)) {
        SY[0].fetch_add(1, memory_order_relaxed);
        store(key, 0, NEV, base + my);
        KP.add(key);
        return my;
      }
    }
    if (S2 >= 0 && base >= S2 && !(ONLY >= 0 && key == ROOT) && once(1, key)) {
      SC[1].fetch_add(1, memory_order_relaxed);
      my += 8;
      U wn = B.winning(mine);
      for (U r = next; r != 0; r &= r - 1) {
        U m = B.lo1(r), nx = B.up(next, m);
        if ((wn & nx) != 0 || nx == 0) continue;
        if (ST(!win, opp | m, mine, nx, TRI2, WORK)) {
          SY[1].fetch_add(1, memory_order_relaxed);
          store(key, NEV, 0, base + my);
          return my;
        }
      }
    }
    int n = expand(t, mine, opp, next, ms, rooms(next, key));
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
      u32 pn = 0, dn = NEV, di[20], pi[20];
      int ci[20];
      u64 ps = 0;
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
        ps += p;
        dn = min(dn, di[i]);
      }
      pn = min<u64>(NEV - 1, ps);
      if (dep == 0) {
        rpn.store(pn, memory_order_relaxed);
        rdn.store(dn, memory_order_relaxed);
      }
      if (pn >= tp || dn >= td || done.load(memory_order_relaxed) || t.nodes >= t.stopAt) {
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
        double e = M.r[j].pn * (1 + c * 0.125) + c * 0.5 - M.r[j].pr;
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
      for (int i = 0; i < n; i++)
        for (int j = 0; j < ms[i].n; j++) __builtin_prefetch(cl(ms[i].r[j].k.ix));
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
  int solve(U mine, U opp, U next, int threads, bool verbose) {
    int c = classify(mine, opp, next);
    if (c != 2) return c;
    K2 k = key(mine, next);
    if (ONLY >= 0) {
      k.fp = (k.fp ^ 0xABCDEF0123456789ULL) | 1;
      k.ix = mix(k.ix + ONLY + 1);
      ROOT = k;
    }
    auto over = [&](V &x) { return look(k, x) && (x.pn == 0 || x.dn == 0); };
    V x;
    if (over(x)) return x.pn == 0;
    double t0 = now();
    vector<thread> ts;
    vector<Th> th(threads);
    for (auto &t : th) t.st = stack();
    double last = t0;
    // now and then the table loses the first position, and then the threads just start again
    do {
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
        usleep(verbose ? 100000 : 1000);
        saveIfAsked(parts());
        if (verbose && now() - last >= (now() - t0 > 600 ? 300 : 60)) {
          last = now();
          u64 n = 0, e = 0, f = 0;
          for (auto &t : th) {
            n += t.nodes;
            e += t.evals;
          }
          for (u64 q = 0; q < 100000; q++)
            if (tt[(mix(q + 1) % clusters) * CL + (q & 7)].x.load(memory_order_relaxed)) f++;
          printf("%.0fs nodes %.3fG (%.1fM/s) evals %.2fG root pn %u dn %u table %.1f%%\n", now() - t0, n * 1e-9, n * 1e-6 / (now() - t0),
                 e * 1e-9, rpn.load(), rdn.load(), f / 1000.0);
          fflush(stdout);
        }
      }
      for (auto &t : ts) t.join();
    } while (!over(x));
    u64 n = 0, e = 0;
    for (auto &t : th) {
      n += t.nodes;
      e += t.evals;
      free(t.st);
    }
    over(x);
    if (verbose) {
      if (S1 >= 0 || S2 >= 0)
        printf("  strong: %llu asked, %.2f%% yes; no: %llu asked, %.2f%% yes\n", (unsigned long long)SC[0],
               100.0 * SY[0] / max<u64>(1, SC[0]), (unsigned long long)SC[1], 100.0 * SY[1] / max<u64>(1, SC[1]));
      printf("%s: %.1fs, %llu nodes, %.2fM/s, %.2fG evals\n", x.pn == 0 ? "yes" : "no", now() - t0, (unsigned long long)n,
             n * 1e-6 / (now() - t0), e * 1e-9);
      fflush(stdout);
    }
    return x.pn == 0;
  }
  // --- the strategy
  atomic<u64> lost{0};
  int nth = 1;
  // the opponent has moved, and there's an answer that wins, but the table has lost it: find it again, with some of the threads
  // limit: how many nodes one thread may take; if that's not enough, gave = true
  U again(Th *th, int T, U mine, U o, U nx, u64 limit, bool &gave) {
    gave = false;
    th[0].stopAt = limit ? th[0].nodes + limit : ~0ULL;
    struct R {
      U mi, n2, d;
      K2 k;
    };
    vector<R> rs;
    for (U q = B.replies(o, nx); q != 0; q &= q - 1) {
      U d = B.lo1(q), mi = mine | d, n2 = B.up(nx, d);
      int c = classify(mi, o, n2);
      if (c == 1) return d;
      if (c == 2) rs.push_back({mi, n2, d, key(mi, n2)});
    }
    if (rs.empty()) return 0;
    atomic<int> found{-1};
    vector<atomic<int>> cnt(rs.size());
    for (auto &x : cnt) x = 0;
    if (T > 1) done = false;
    auto work = [&](Th &t) {
      while (found < 0) {
        int bj = -1;
        double be = 1e30;
        u32 p1 = NEV, p2 = NEV;
        for (size_t j = 0; j < rs.size(); j++) {
          V x{1, 1, 0};
          if (look(rs[j].k, x)) {
            if (x.pn == 0) {
              found = (int)j;
              if (T > 1) done = true;
              return;
            }
            if (x.dn == 0) continue;
          }
          int c = cnt[j];
          double e = x.pn * (1 + c * 0.125) + c * 0.5;
          if (e < be) {
            if (bj >= 0) p2 = min(p2, p1);
            be = e;
            bj = (int)j;
            p1 = x.pn;
          } else p2 = min(p2, x.pn);
        }
        if (bj < 0) {
          found = -2 + 0 * T;
          return;
        }
        cnt[bj]++;
        t.abortTo = 1000;
        u64 P = max<u64>((u64)p2 + 1 + p2 / 4, (u64)p1 + 1 + p1 / 4);
        search(t, 0, rs[bj].mi, o, rs[bj].n2, rs[bj].k, (u32)min<u64>(P, NEV), NEV);
        cnt[bj]--;
        if (found == -2) return;
        if (t.nodes >= t.stopAt) {
          found = -3;
          return;
        }
      }
    };
    if (T == 1) work(th[0]);
    else {
      vector<thread> ts;
      for (int i = 0; i < T; i++) ts.emplace_back([&, i] { work(th[i]); });
      for (auto &x : ts) x.join();
      done = false;
    }
    th[0].stopAt = ~0ULL;
    gave = found == -3;
    return found >= 0 ? rs[found].d : U(0);
  }
  struct P3 {
    U mine, opp, next;
  };
  struct SetU {
    atomic<u64> *k = nullptr;
    u64 mask = 0;
    atomic<u64> n{0};
    void init(u64 cap) {
      mask = cap - 1;
      k = (atomic<u64> *)mmap(0, cap * 8, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    }
    bool has(K2 h) const {
      for (u64 i = h.ix;; i++) {
        u64 y = k[i & mask].load(memory_order_relaxed);
        if (!y) return false;
        if (y == h.fp) return true;
      }
    }
    bool add(K2 h) {
      for (u64 i = h.ix;; i++) {
        auto &e = k[i & mask];
        u64 y = e.load(memory_order_relaxed);
        if (!y) {
          if (e.compare_exchange_strong(y, h.fp)) {
            if (++n > mask / 8 * 7) {
              printf("the set is full\n");
              exit(1);
            }
            return true;
          }
        }
        if (y == h.fp) return false;
      }
    }
  };
  int WT = 1, WW = 20000;
  typedef array<u64, 2> PK;
  PK pk(U mine, U opp, U next) const {
    K2 a = hk(mine, next), b = hk(opp, next);
    return {a.fp ^ mix(b.ix), a.ix ^ mix(b.fp)};
  }
  struct PH {
    size_t operator()(const PK &x) const { return x[0] ^ x[1]; }
  };
  typedef pair<int8_t, string> Pl;
  pair<mutex, unordered_map<PK, Pl, PH>> plans[256];
  // a position and its mirror image share a plan
  bool flips(U mine, U next) const {
    U a = B.mirror(mine), b = B.mirror(next);
    return a < mine || (a == mine && b < next);
  }
  Pl flipped(const Pl &p) const {
    static const char *dg = "0123456789abcdefghijklmnopqrstu";
    Pl r;
    r.first = (int8_t)(B.w - 1 - p.first);
    for (char c : p.second) {
      const char *q = c ? strchr(dg, c) : nullptr;
      r.second += q ? dg[B.w - 1 - (q - dg)] : c == '/' ? '\\' : c == '\\' ? '/' : c;
    }
    return r;
  }
  void putPlan(U mine, U o, U n1, const Pl &p) {
    bool f = flips(mine, n1);
    PK k = f ? pk(B.mirror(mine), B.mirror(o), B.mirror(n1)) : pk(mine, o, n1);
    auto &P = plans[k[0] & 255];
    Pl v = f ? flipped(p) : p;
    lock_guard<mutex> l(P.first);
    P.second.emplace(k, v);
  }
  bool planAt(U mine, U o, U n1, Pl &r) {
    bool f = flips(mine, n1);
    PK k = f ? pk(B.mirror(mine), B.mirror(o), B.mirror(n1)) : pk(mine, o, n1);
    auto &P = plans[k[0] & 255].second;
    auto it = P.find(k);
    if (it == P.end()) return false;
    r = f ? flipped(it->second) : it->second;
    return true;
  }
  size_t write(U mine, U opp, U next, string &out) {
    double t0 = now(), last = t0;
    u64 cap = 1;
    while (cap < option("CT", 0.25) * (1ULL << 30)) cap <<= 1;
    SetU met;
    met.init(cap);
    met.add(key(mine, next));
    vector<P3> cur{{mine, opp, next}};
    vector<Th> th(nth);
    for (auto &t : th) t.st = stack();
    done = false;
    int round = 0;
    atomic<u64> total{0};
    // T threads for one position
    struct Hd {
      P3 e;
      U m;
    };
    const u64 LIM = (u64)option("LIM", 1000000);
    atomic<u64> hardN{0};
    auto step = [&](P3 e, Th *t, int T, vector<P3> &nxt, vector<Hd> *hard, U only) {
      if (only == 0) total++;
      U wins = B.winning(e.mine);
      for (U room = only != 0                 ? only
                    : round == 1 && ONLY >= 0 ? U(e.next & (B.colm << (ONLY * B.h)))
                                              : e.next;
           room != 0; room &= room - 1) {
        U m = B.lo1(room), o = e.opp | m, n1 = B.up(e.next, m);
        if ((wins & n1) != 0 || n1 == 0) continue;
        U pick = 0;
        int bw = 1 << 30;
        U best = 0;
        for (U q = B.replies(o, n1); q != 0 && pick == 0; q &= q - 1) {
          U d = B.lo1(q), n2 = B.up(n1, d);
          K2 k = key(e.mine | d, n2);
          if (met.has(k) || plainC(e.mine | d, o, n2)) {
            pick = d;
            break;
          }
          V x;
          if (look(k, x) && x.pn == 0) {
            if (x.work < bw) {
              bw = x.work;
              best = d;
            }
          } else if (useOld && (B.winning(o) & n2) == 0) {
            double z = old(e.mine | d, o, n2);
            if (z >= 0) {
              int y = (int)(16 * log2(z + 1));
              if (y < bw) {
                bw = y;
                best = d;
              }
            }
          } else if (bw == (1 << 30) && KP.has(k)) {
            bw = (1 << 30) - 1;
            best = d;
          }
        }
        if (pick == 0) pick = best;
        if (pick == 0) {
          bool gave;
          pick = again(t, T, e.mine, o, n1, hard ? LIM : 0, gave);
          if (gave) {
            hard->push_back({e, m});
            continue;
          }
          lost++;
          if (pick == 0) {
            printf("no answer\n");
            exit(1);
          }
        }
        U mi = e.mine | pick, n2 = B.up(n1, pick);
        K2 k = key(mi, n2);
        if (plainC(mi, o, n2)) continue;
        {
          U wd = 0;
          int an = -2;
          for (U q = B.replies(o, n1); q != 0; q &= q - 1) {
            U d = B.lo1(q), n3 = B.up(n1, d);
            if ((B.winning(o) & n3) != 0) continue;
            an = win ? B.waitA(e.mine | d, o, n3) : B.safeA(e.mine | d, o, n3);
            if (an != -2) {
              wd = d;
              break;
            }
          }
          if (wd != 0) {
            string t2 = "~";
            putPlan(e.mine, o, n1, {(int8_t)B.co[cz(wd)], t2});
            continue;
          }
        }
        if (S1 >= 0) {
          string t2;
          U wd = 0;
          for (int ps = 0; ps < 2 && wd == 0; ps++)
            for (U q = B.replies(o, n1); q != 0; q &= q - 1) {
              U d = B.lo1(q);
              if ((d == pick) != (ps == 0)) continue;
              U n3 = B.up(n1, d);
              if ((B.winning(o) & n3) != 0) continue;
              if (ST(win, e.mine | d, o, n3, WT, WW, &t2)) {
                wd = d;
                break;
              }
            }
          if (wd != 0) {
            putPlan(e.mine, o, n1, {(int8_t)B.co[cz(wd)], t2});
            continue;
          }
        }
        if (met.add(k)) nxt.push_back({mi, o, n2});
      }
    };
    while (!cur.empty()) {
      round++;
      vector<vector<P3>> nx(nth);
      {
        vector<vector<Hd>> hd(nth);
        atomic<size_t> ix{0};
        vector<thread> ts;
        for (int i = 0; i < nth; i++)
          ts.emplace_back([&, i] {
            for (;;) {
              size_t j = ix++;
              if (j >= cur.size()) return;
              step(cur[j], &th[i], 1, nx[i], nth > 1 ? &hd[i] : nullptr, U(0));
            }
          });
        for (auto &t : ts) t.join();
        size_t H = 0;
        for (auto &v : hd) H += v.size();
        size_t z = 0;
        for (auto &v : hd)
          for (auto &x : v) {
            double b0 = now();
            step(x.e, th.data(), nth, nx[0], nullptr, x.m);
            hardN++;
            z++;
            if (now() - b0 > 60 || now() - last > 60) {
              last = now();
              printf("  round %d: %.2fM positions, hard one %zu of %zu took %.0fs, %.0fs\n", round, total * 1e-6, z, H, now() - b0,
                     now() - t0);
              fflush(stdout);
            }
          }
      }
      cur.clear();
      for (auto &v : nx) cur.insert(cur.end(), v.begin(), v.end());
      if (now() - last > 20) {
        last = now();
        printf("  round %d: %.2fM positions so far, %zu new, %llu searched again, %.0fs\n", round, total * 1e-6, cur.size(),
               (unsigned long long)lost, now() - t0);
        fflush(stdout);
      }
    }
    double t1 = now();
    printf("  chosen: %.1fM positions, %llu searched again, %llu of them hard, %.1fs; %.1fM proved positions kept%s\n", total * 1e-6,
           (unsigned long long)lost, (unsigned long long)hardN, t1 - t0, KP.n * 1e-6, KP.full ? " (full)" : "");
    fflush(stdout);
    // in the order of the file: all threads look at the answers, and one puts them down
    struct Id {
      U a, b;
      bool operator==(const Id &o) const { return a == o.a && b == o.b; }
    };
    struct Hs {
      size_t operator()(const Id &x) const { return hk(x.a, x.b).ix; }
    };
    vector<P3> q;
    unordered_set<Id, Hs> seen;
    auto canon = [&](U a, U b) {
      U c = B.mirror(a), d = B.mirror(b);
      bool f = c < a || (c == a && d < b);
      return f ? Id{c, d} : Id{a, b};
    };
    q.push_back({mine, opp, next});
    seen.insert(canon(mine, next));
    const char *dg = "0123456789abcdefghijk";
    struct Cd {
      Id id;
      P3 p;
      int8_t col, s;
      string t;
    };
    struct Rs {
      vector<Cd> c;
      vector<int> e;
    };
    for (size_t lo = 0; lo < q.size();) {
      size_t hi = min(q.size(), lo + 50000);
      vector<Rs> rs(hi - lo);
      atomic<size_t> ix{lo};
      auto work = [&] {
        for (;;) {
          size_t i = ix++;
          if (i >= hi) return;
          P3 e = q[i];
          Rs &r = rs[i - lo];
          U wins = B.winning(e.mine);
          for (U room = i == 0 && ONLY >= 0 ? U(e.next & (B.colm << (ONLY * B.h))) : e.next; room != 0; room &= room - 1) {
            U m = B.lo1(room), o = e.opp | m, nx = B.up(e.next, m);
            if ((wins & nx) != 0 || nx == 0) continue;
            Pl pl;
            if (planAt(e.mine, o, nx, pl)) r.c.push_back({canon(o, nx), {mine, o, nx}, pl.first, 3, pl.second});
            else
              for (U t = B.replies(o, nx); t != 0; t &= t - 1) {
                U d = B.lo1(t), mi = e.mine | d, n2 = B.up(nx, d);
                int z = B.settled(win, mi, o, n2) ? 1 : met.has(key(mi, n2)) ? 2 : 9;
                if (z < 9) r.c.push_back({canon(mi, n2), {mi, o, n2}, (int8_t)B.co[cz(d)], (int8_t)z, string()});
              }
            r.e.push_back((int)r.c.size());
          }
        }
      };
      if (hi - lo < 200 || nth == 1) work();
      else {
        vector<thread> ts;
        for (int i = 0; i < nth; i++) ts.emplace_back(work);
        for (auto &t : ts) t.join();
      }
      for (size_t i = lo; i < hi; i++) {
        Rs &r = rs[i - lo];
        int b = 0;
        for (int e : r.e) {
          int bj = -1, bs = 99;
          for (int j = b; j < e; j++) {
            int z = r.c[j].s != 3 && seen.count(r.c[j].id) ? 0 : r.c[j].s;
            if (z < bs) {
              bs = z;
              bj = j;
            }
          }
          if (bj < 0) {
            printf("no answer\n");
            exit(1);
          }
          if (bs == 3) {
            out.push_back((char)('A' + r.c[bj].col));
            out += r.c[bj].t;
          } else out.push_back(dg[r.c[bj].col]);
          if (bs == 2) {
            seen.insert(r.c[bj].id);
            q.push_back(r.c[bj].p);
          }
          b = e;
        }
      }
      lo = hi;
    }
    printf("  in order: %.1fs\n", now() - t1);
    for (auto &t : th) free(t.st);
    munmap((void *)met.k, cap * 8);
    return q.size();
  }
  int flip(int first, int threads, const char *file) {
    ttOld = tt;
    clustersOld = clusters;
    clusters = (u64)(atof(getenv("FLIP")) * 1e9 / 64);
    tt = bigTable(clusters);
    if (KP.k) madvise((void *)KP.k, (KP.mask + 1) * 8, MADV_DONTNEED);
    KP.n = 0;
    KP.full = false;
    for (int y = 0; y < 2; y++) {
      madvise((void *)seenBits[y], (seenMask + 1) / 8, MADV_DONTNEED);
      SC[y] = SY[y] = 0;
    }
    rpn = 1;
    rdn = 1;
    return flipOn(first, threads, file);
  }
  int flipOn(int first, int threads, const char *file) {
    auto *q = new Solver<U>(B.w, B.h, !win);
    q->useOld = true;
    int f = -1;
    if (first >= 0) ONLY = first;
    else if (ONLY >= 0) {
      f = ONLY;
      ONLY = -1;
    } else {
      double b = 1e300;
      for (int c = 0; c <= (B.w - 1) / 2; c++) {
        U m = B.bottom & (B.colm << (c * B.h));
        double z = q->old(m, 0, B.up(B.bottom, m));
        if (z >= 0 && z < b) {
          b = z;
          f = c;
        }
      }
      if (f < 0) {
        printf("the first move got lost\n");
        return 2;
      }
    }
    ROOT = {0, 0};
    printf("--- the other player: %s, %s%s\n", f >= 0 ? "first" : "second", !win ? "win" : "draw", f >= 0 ? "" : " after this first disc");
    string fn = string(file) + ".flip";
    return q->run(f, threads, fn.c_str(), nullptr);
  }
  int run(int first, int threads, const char *file, const char *moves) {
    U mine = 0, opp = 0, next = B.bottom;
    string out;
    if (moves) {
      const char *p = moves;
      while (*p) {
        bool us = *p == 'p';
        p++;
        int c = strtol(p, (char **)&p, 10);
        if (*p == ',') p++;
        U m = next & (B.colm << (c * B.h));
        if (m == 0) {
          printf("full\n");
          return 1;
        }
        if (us) mine |= m;
        else opp |= m;
        next = B.up(next, m);
      }
      if (B.four(opp) || B.four(mine)) {
        printf("over\n");
        return 1;
      }
    }
    if (first >= 0) {
      U m = B.bottom & (B.colm << (first * B.h));
      mine = m;
      next = B.up(next, m);
      out.push_back("0123456789abcdefghijk"[first]);
    }
    nth = threads;
    int r = solve(mine, opp, next, threads, true);
    writeSamples(
        NF,
        [&](const Sample &x) {
          V v;
          return !look(key((U)x.a, (U)x.c), v) || (v.pn != 0 && v.dn != 0) ? -1 : v.pn == 0;
        },
        [&](const Sample &x, float *f) { features(B, (U)x.a, (U)x.b, (U)x.c, f); });
    if (r == 0 && getenv("FLIP") && !useOld) return flip(first, threads, file);
    if (r != 1) return 2;
    if (getenv("NOWRITE")) return 0;
    double t1 = now();
    size_t n = write(mine, opp, next, out);
    printf("%zu positions, %zu answers (%.1fs), %llu searched again\n", n, out.size(), now() - t1, (unsigned long long)lost);
    string wr;
    for (size_t i = 0; i < out.size(); i += 100) wr += out.substr(i, 100) + "\n";
    FILE *f = fopen(file, "w");
    fwrite(wr.data(), 1, wr.size(), f);
    fclose(f);
    printf("written to %s\n", file);
    return 0;
  }
};
// What we used for the large boards. An option that's already set stays as it is, and PLAIN=1 leaves all of them out.
static void defaults(bool win, double gb) {
  if (getenv("PLAIN")) return;
  auto set = [](const char *n, const string &v) { setenv(n, v.c_str(), 0); };
  // first guesses, learned from solved positions, and how the odds become the two numbers
  set("LEARN", beside(win ? "weights-wins.txt" : "weights-draws.txt"));
  set("LP", "3,1.5,3,1.5,10000");
  // ask the rule with groups after 2 nodes (is it won?) and after 64 (is it lost, for the other player?), for at most 1500 steps
  set("S1", "2");
  set("S2", "64");
  set("WORK", "1500");
  // room for 2^30 proved positions that are never thrown out (8 GB), and less if the table is small. The same for the other tables.
  double part = min(1.0, gb / 16);
  set("KEEP", to_string(part));
  set("CT", to_string(part / 4));
  set("SB", gb < 16 ? "30" : "33");
  // after a no: write the other player's strategy, with a table of 20 GB at most
  set("FLIP", to_string(min(20.0, gb)));
  // how many nodes one thread may look for a lost answer, before all of them do it together
  set("LIM", "300000");
}
int main(int argc, char **argv) {
  if (argc < 8) {
    printf("search W H first|second win|draw COLUMN THREADS GB FILE\n");
    printf("search pos W H win|draw MOVES THREADS GB [FILE]\n");
    return 1;
  }
  const char *moves = nullptr, *file = argc > 8 ? argv[8] : "/dev/null";
  int w, h, col = -1, threads = atoi(argv[6]);
  bool first = false, win;
  if (!strcmp(argv[1], "pos")) {
    w = atoi(argv[2]), h = atoi(argv[3]), win = !strcmp(argv[4], "win"), moves = argv[5];
  } else {
    w = atoi(argv[1]), h = atoi(argv[2]), first = !strcmp(argv[3], "first"), win = !strcmp(argv[4], "win");
    if (first) col = atoi(argv[5]) < 0 ? (w - 1) / 2 : atoi(argv[5]);
  }
  defaults(win, atof(argv[7]));
  if (getenv("LEARN") && !(LEARN = loadLearned(getenv("LEARN")))) {
    printf("bad weights\n");
    return 1;
  }
  learnOptions(getenv("LP"));
  SAMPLE = (int)option("SAMPLE", 0);
  S1 = option("S1", -1);
  S2 = option("S2", -1);
  TRI = (int)option("TRI", 0);
  TRI2 = (int)option("TRI2", 0);
  WORK = (int)option("WORK", 3000);
  INIT = (int)option("INIT", 1);
  ONLY = (int)option("ONLY", -1);
  ORD = (int)option("ORD", 1);
  u64 bits = 1ULL << (int)option("SB", 33);
  seenMask = bits - 1;
  for (int z = 0; z < 2; z++)
    seenBits[z] = (atomic<u64> *)mmap(0, bits / 8, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (double kp = option("KEEP", 0.0625); kp > 0) {
    u64 cap = 1;
    while (cap < kp * (1ULL << 30)) cap <<= 1;
    KP.init(cap);
  }
  vc = (atomic<uint8_t> *)calloc(VCM + 1, 1);
  clusters = (u64)(atof(argv[7]) * 1e9 / 64);
  tt = bigTable(clusters);
  resume(parts());
  if (w * h <= 64) return Solver<u64>(w, h, win).run(col, threads, file, moves);
  return Solver<u128>(w, h, win).run(col, threads, file, moves);
}
