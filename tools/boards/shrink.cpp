// Makes strategies smaller. See tools/README.md.
//
//   shrink LIST THREADS GB SECONDS PASSES
//
// Each line of LIST has W H first|second win|draw FILE. A file is replaced when there's a smaller strategy, so it can be stopped at any time.
#include "../common/choose.h"
#include "groups.h"
static u64 SEED = 0;          // another order of the answers, and other random choices
static int INIT = 1, ORD = 1; // as in search.cpp
// Choosing from scratch: how often with new costs, and how many rounds that takes.
static int ITER = 4, RR = 6;
// The local search: at most PTH side by side, and from TOGETHER positions on all threads work on one.
static double PTH = 64, TOGETHER = 20000;
// Looking for other answers: if one costs c positions, it's worth SF * c nodes, but at most SMAX. SHARE is the part of the time that goes there.
static double SF = 4, SHARE = 0.34;
static u64 SMAX = 100000;
// The strong rule is only asked for positions that come up while shrinking, and each answer is kept: 0 not asked yet, 1 no, 2 yes.
static int TRI = 1, WORK = 3000;
static atomic<u64> *AK;
static u64 akm;
static atomic<u64> SA{0}, SY{0}, akn{0};
static double S1 = 4, ASKALL = 2e6;
static int STILL = 6;
static inline int known(K2 k) {
  u64 t = k.fp >> 2 << 2;
  for (u64 i = k.ix;; i++) {
    u64 y = AK[i & akm].load(memory_order_relaxed);
    if (!y) return 0;
    if ((y & ~3ULL) == t) return y & 3;
  }
}
static inline void learn(K2 k, int v) {
  if (akn.load(memory_order_relaxed) > akm / 8 * 7) return;
  u64 t = (k.fp >> 2 << 2) | v;
  for (u64 i = k.ix;; i++) {
    auto &e = AK[i & akm];
    u64 y = e.load(memory_order_relaxed);
    if (!y && e.compare_exchange_strong(y, t)) {
      akn.fetch_add(1, memory_order_relaxed);
      return;
    }
    if ((y & ~3ULL) == (t & ~3ULL)) return;
  }
}
template <class U> struct Solver {
  Cg<U> B;
  bool win;
  Strong<U> ST;
  Solver(int w, int h, bool wi) : B(w, h), win(wi), ST(B) {}
  // the plan as text: found in the same orientation as before, or in the other one
  bool planText(U mine, U opp, U next, string &t) const {
    if ((win ? B.waitA(mine, opp, next) : B.safeA(mine, opp, next)) != -2) {
      t = "~";
      return true;
    }
    U a = B.mirror(mine), b = B.mirror(next), c = B.mirror(opp);
    bool f = a < mine || (a == mine && b < next);
    static const char *dg = "0123456789abcdefghijklmnopqrstu";
    for (int z = 0; z < 3 * (TRI + 1); z++) {
      int tr = z % (TRI + 1), y = z / (TRI + 1), wk = y == 0 ? WORK : max(WORK, 20000);
      bool g = y == 2 ? !f : f;
      if (!(g ? ST(win, a, c, b, tr, wk, &t) : ST(win, mine, opp, next, tr, wk, &t))) continue;
      if (g)
        for (char &x : t) {
          const char *q = x ? strchr(dg, x) : nullptr;
          if (q) x = dg[B.w - 1 - (q - dg)];
          else if (x == '/') x = '\\';
          else if (x == '\\') x = '/';
        }
      return true;
    }
    return false;
  }
  bool askAll = true;
  bool strongC(U mine, U opp, U next, K2 k, int work = 0) {
    if (!work) work = WORK;
    int v = known(k);
    if (v) return v == 2;
    SA.fetch_add(1, memory_order_relaxed);
    if ((win ? B.waitA(mine, opp, next) : B.safeA(mine, opp, next)) != -2) {
      SY.fetch_add(1, memory_order_relaxed);
      learn(k, 2);
      return true;
    }
    U a = B.mirror(mine), b = B.mirror(next);
    bool f = a < mine || (a == mine && b < next);
    bool r = false;
    U mo = B.mirror(opp);
    for (int tr = 0; tr <= TRI && !r; tr++) {
      r = f ? ST(win, a, mo, b, tr, work) : ST(win, mine, opp, next, tr, work);
      if (!r && work > WORK) r = f ? ST(win, mine, opp, next, tr, work) : ST(win, a, mo, b, tr, work);
    }
    if (r) SY.fetch_add(1, memory_order_relaxed);
    learn(k, r ? 2 : 1);
    return r;
  }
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
    u64 nodes = 0, lim = ~0ULL;
    K2 path[96];
    int abortTo = 1000;
    u64 tick = 0;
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
  static Cc &cache() {
    static thread_local Cc *c = (Cc *)calloc(1, sizeof(Cc));
    return *c;
  }
  inline bool settledC(bool wi, U mine, U opp, U next, K2 h, int who) const {
    u64 t = (h.fp & ~7ULL) | who | 4;
    auto &e = cache().e[(h.ix >> 9) & ((1 << CB) - 1)];
    if ((e & ~1ULL) == t) return e & 1;
    bool r = B.settled(wi, mine, opp, next);
    e = t | r;
    return r;
  }
  // between equal answers: on top, or else not far away
  inline float prior(int m, int d) const {
    int a = B.co[m], c = B.co[d];
    return d == m + 1 && a == c ? 0.3f : 0.2f / (1 + abs(a - c));
  }
  int classify(U mine, U opp, U next, U ow, K2 k) const {
    if (next == 0) return win ? 0 : 1;
    if ((ow & next) != 0) return 0;
    return settledC(win, mine, opp, next, k, 0) ? 1 : 2;
  }
  int classify(U mine, U opp, U next) const { return classify(mine, opp, next, B.winning(opp), key(mine, next)); }
  static inline U repl(U th, U next, U bottom) {
    U must = th & next;
    U t = must == 0 ? next : (must & (must - 1)) != 0 ? U(0) : must;
    return t & ~((th & ~bottom) >> 1);
  }
  // a first guess for a new position, with the opponent to move
  inline void guess(U mine, U next, Rep &R) const {
    R.pn = R.dn = 1;
    if (!INIT) return;
    U w = B.winning(mine);
    int c = (w & next) != 0 ? 1 : max(1, pcn(U(next & ~((w & ~B.bottom) >> 1))));
    R.pn = c;
  }
  int expand(U mine, U opp, U next, Mv *ms, U room) const {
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
        R.mine = mine | d;
        R.next = B.up(nx, d);
        R.k = key(R.mine, R.next);
        R.pr = (ORD ? prior(M.mc, cz(d)) : 0) + (SEED ? (float)(mix(R.k.fp ^ SEED * 0x9E3779B97F4A7C15ULL) & 1023) * (0.45f / 1023) : 0);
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
        } else if (KP.has(M.r[j].k)) {
          ok = true;
          break;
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
          int c = classify(M.r[j].mine, o, M.r[j].next, ow, M.r[j].k);
          if (c == 1) {
            ok = true;
            break;
          }
          if (c == 0) continue;
          M.r[k] = M.r[j];
          guess(M.r[k].mine, M.r[k].next, M.r[k]);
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
    if (S1 >= 0 && base >= S1) {
      if (known(key) == 0) {
        my += 8;
        strongC(mine, opp, next, key);
      }
      if (known(key) == 2) {
        store(key, 0, NEV, base + my);
        return my;
      }
    }
    int n = expand(mine, opp, next, ms, next);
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
      if (pn >= tp || dn >= td || t.nodes >= t.lim || done.load(memory_order_relaxed)) {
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
  // --- the strategy
  atomic<u64> lost{0};
  int nth = 1;
  // the opponent has moved, and there's an answer that wins, but the table has lost it: find it again, with some of the threads
  U again(Th *th, int T, U mine, U o, U nx) {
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
      }
    };
    if (T == 1) work(th[0]);
    else {
      vector<thread> ts;
      for (int i = 0; i < T; i++) ts.emplace_back([&, i] { work(th[i]); });
      for (auto &x : ts) x.join();
      done = false;
    }
    return found >= 0 ? rs[found].d : U(0);
  }
  struct P3 {
    U mine, opp, next;
  };
  // ---- making a strategy smaller
  // the empty cells: from the next cell of each column up
  U low_[5];
  void initLow() {
    for (int e = 0; e < 5; e++) {
      U m = 0;
      int i = 1 << e;
      for (int c = 0; c < B.w; c++)
        for (int r = 0; r + i < B.h; r++) m |= U(1) << (c * B.h + r);
      low_[e] = m;
    }
  }
  inline U upto(U next) const {
    U x = next;
    for (int e = 0; (1 << e) < B.h; e++) x |= (x & low_[e]) << (1 << e);
    return x;
  }
  struct Slots {
    atomic<u64> *k = nullptr;
    u64 mask = 0;
    atomic<u64> n{0};
    void init(u64 cap) {
      mask = cap - 1;
      n = 0;
      k = (atomic<u64> *)mmap(0, cap * 8, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    }
    u64 find(K2 h) const {
      for (u64 i = h.ix & mask;; i = (i + 1) & mask) {
        u64 y = k[i].load(memory_order_relaxed);
        if (!y) return ~0ULL;
        if (y == h.fp) return i;
      }
    }
    pair<u64, bool> put(K2 h) {
      for (u64 i = h.ix & mask;; i = (i + 1) & mask) {
        u64 y = k[i].load(memory_order_relaxed);
        if (!y) {
          if (k[i].compare_exchange_strong(y, h.fp)) {
            if (++n > mask / 16 * 15) {
              printf("the set is full\n");
              exit(1);
            }
            return {i, true};
          }
        }
        if (y == h.fp) return {i, false};
      }
    }
  };
  struct Q {
    U mine, next;
    u32 s;
  };
  struct Kid {
    U mine, next;
    K2 k;
  };
  struct Need {
    int n;
    Kid c[20];
  };
  struct Chunk {
    vector<u32> off, a;
    vector<Q> nx;
  };
  struct Lv {
    vector<Q> q;
    vector<Chunk> ch;
  };
  static const int CH = 256;
  static const u32 END = 0x80000000u;
  struct Arrs {
    Slots S;
    float *cost, *ref;
    atomic<u32> *cn, *vo;
    atomic<uint8_t> *sel;
    uint8_t *best;
    u64 cap;
    static void *mem(u64 n) {
      void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
      if (p == MAP_FAILED) {
        printf("no memory\n");
        exit(1);
      }
      return p;
    }
    void init(u64 c) {
      cap = c;
      S.init(c);
      cost = (float *)mem(c * 4);
      ref = (float *)mem(c * 4);
      cn = (atomic<u32> *)mem(c * 4);
      vo = (atomic<u32> *)mem(c * 4);
      sel = (atomic<uint8_t> *)mem(c);
      best = (uint8_t *)mem(c);
    }
    void drop() {
      munmap((void *)S.k, cap * 8);
      munmap(cost, cap * 4);
      munmap(ref, cap * 4);
      munmap((void *)cn, cap * 4);
      munmap((void *)vo, cap * 4);
      munmap((void *)sel, cap);
      munmap(best, cap);
    }
  };
  template <class F> void par(size_t n, F f) {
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
  static int let(char c) { return c >= 'A' && c <= 'Z' ? c - 'A' : -1; }
  static int dig(char c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'z' ? c - 'a' + 10 : -1; }
  inline U cell(U next, int c) const { return next & (B.colm << (c * B.h)); }
  // the moves of the opponent that need a position as an answer, with all answers that are proved
  int needs(const Q &q, Need *nd, Th &t) {
    U opp = B.board & ~upto(q.next) & ~q.mine, wins = B.winning(q.mine);
    int n = 0;
    for (U room = q.next; room != 0; room &= room - 1) {
      U m = B.lo1(room), o = opp | m, n1 = B.up(q.next, m);
      if ((wins & n1) != 0 || n1 == 0) continue;
      Need &N = nd[n];
      N.n = 0;
      bool ok = false;
      for (U a = B.replies(o, n1); a != 0; a &= a - 1) {
        U d = B.lo1(a), mi = q.mine | d, n2 = B.up(n1, d);
        K2 k = key(mi, n2);
        if (settledC(win, mi, o, n2, k, 0)) {
          ok = true;
          break;
        }
        if (KP.has(k)) N.c[N.n++] = {mi, n2, k};
      }
      if (!ok)
        for (U a = B.replies(o, n1); a != 0; a &= a - 1) {
          U d = B.lo1(a), mi = q.mine | d, n2 = B.up(n1, d);
          if ((B.winning(o) & n2) != 0) continue;
          K2 k = key(mi, n2);
          int v = known(k);
          if (v == 2 || (v == 0 && askAll && strongC(mi, o, n2, k))) {
            ok = true;
            break;
          }
        }
      if (ok) continue;
      if (N.n == 0) {
        lost++;
        t.lim = ~0ULL;
        U d = again(&t, 1, q.mine, o, n1);
        if (d == 0) {
          printf("no answer\n");
          exit(1);
        }
        U mi = q.mine | d, n2 = B.up(n1, d);
        K2 k = key(mi, n2);
        if (settledC(win, mi, o, n2, k, 0)) continue;
        KP.add(k);
        N.c[N.n++] = {mi, n2, k};
      }
      n++;
    }
    return n;
  }
  bool read(const char *f, int first, vector<P3> &q, int only = -1) {
    vector<P3> pl;
    FILE *fp = fopen(f, "r");
    if (!fp) {
      printf("no file %s\n", f);
      return false;
    }
    string t;
    static char buf[1 << 20];
    size_t n;
    bool in = false;
    while ((n = fread(buf, 1, sizeof buf, fp)) > 0)
      for (size_t i = 0; i < n; i++) {
        char c = buf[i];
        if (in) {
          if (c == '.' || c == '~') in = false;
        } else if (let(c) >= 0) {
          t.push_back(c);
          in = true;
        } else if (dig(c) >= 0) t.push_back(c);
      }
    fclose(fp);
    size_t i = 0;
    U mine = 0, next = B.bottom;
    if (first >= 0) {
      if (dig(t[i++]) != first) {
        printf("another first disc\n");
        return false;
      }
      mine = cell(next, first);
      next = B.up(next, mine);
    }
    u64 cap = 1 << 16;
    while (cap < t.size() * 2) cap <<= 1;
    Slots S;
    S.init(cap);
    S.put(key(mine, next));
    q.push_back({mine, 0, next});
    for (size_t j = 0; j < q.size(); j++) {
      P3 e = q[j];
      U wins = B.winning(e.mine);
      for (int c = 0; c < B.w; c++) {
        if (j == 0 && only >= 0 && c != only) continue;
        U m = cell(e.next, c);
        if (m == 0) continue;
        U o = e.opp | m, nx = B.up(e.next, m);
        if ((wins & nx) != 0 || nx == 0) continue;
        if (i >= t.size()) {
          printf("%s ends too early\n", f);
          return false;
        }
        char ch = t[i++];
        bool plan = let(ch) >= 0;
        U pm = cell(nx, plan ? let(ch) : dig(ch));
        if (pm == 0 || B.four(o)) {
          printf("%s: wrong\n", f);
          return false;
        }
        U mi = e.mine | pm, n2 = B.up(nx, pm);
        if (plan) {
          pl.push_back({mi, o, n2});
          continue;
        }
        if (B.settled(win, mi, o, n2)) continue;
        if (S.put(key(mi, n2)).second) q.push_back({mi, o, n2});
      }
    }
    munmap((void *)S.k, cap * 8);
    if (i != t.size()) printf("%s: there's more in the file\n", f);
    atomic<u64> no{0};
    par((pl.size() + 15) / 16, [&](size_t c, int) {
      for (size_t j = c * 16; j < min(pl.size(), (c + 1) * 16); j++)
        if (!B.settled(win, pl[j].mine, pl[j].opp, pl[j].next) &&
            !strongC(pl[j].mine, pl[j].opp, pl[j].next, key(pl[j].mine, pl[j].next), 20000))
          no++;
    });
    if (TALK && !pl.empty()) printf("  %zu plans in the file, %llu of them don't work any more\n", pl.size(), (unsigned long long)no);
    return i == t.size();
  }
  // everything that can come up if all proved answers are allowed
  u64 graph(U mine, U next, Arrs &A, vector<Lv> &lv, vector<Th> &th) {
    lv.clear();
    lv.reserve(200);
    lv.emplace_back();
    lv[0].q.push_back({mine, next, (u32)A.S.put(key(mine, next)).first});
    u64 total = 1;
    for (size_t l = 0; !lv[l].q.empty(); l++) {
      Lv &L = lv[l];
      size_t nc = (L.q.size() + CH - 1) / CH;
      L.ch.resize(nc);
      par(nc, [&](size_t c, int k) {
        Chunk &C = L.ch[c];
        size_t lo = c * CH, hi = min(L.q.size(), lo + CH);
        C.off.push_back(0);
        Need nd[20];
        for (size_t i = lo; i < hi; i++) {
          int n = needs(L.q[i], nd, th[k]);
          for (int a = 0; a < n; a++)
            for (int j = 0; j < nd[a].n; j++) {
              auto r = A.S.put(nd[a].c[j].k);
              C.a.push_back((u32)r.first | (j == nd[a].n - 1 ? END : 0));
              if (r.second) C.nx.push_back({nd[a].c[j].mine, nd[a].c[j].next, (u32)r.first});
            }
          C.off.push_back(C.a.size());
        }
      });
      size_t z = 0;
      for (auto &C : L.ch) z += C.nx.size();
      lv.emplace_back();
      auto &q = lv.back().q;
      q.reserve(z);
      for (auto &C : L.ch) {
        q.insert(q.end(), C.nx.begin(), C.nx.end());
        vector<Q>().swap(C.nx);
      }
      total += z;
    }
    return total;
  }
  // choose answers so that few positions are needed: a position's cost is shared between those that need it
  size_t choose(Arrs &A, vector<Lv> &lv, int it) {
    for (int l = (int)lv.size() - 1; l >= 0; l--) {
      Lv &L = lv[l];
      par(L.ch.size(), [&](size_t c, int) {
        Chunk &C = L.ch[c];
        for (size_t i = 0; i + 1 < C.off.size(); i++) {
          float s = 1, b = 1e30f;
          for (u32 x = C.off[i]; x < C.off[i + 1]; x++) {
            u32 y = C.a[x];
            b = min(b, A.cost[y & ~END]);
            if (y & END) {
              s += b;
              b = 1e30f;
            }
          }
          u32 me = L.q[c * CH + i].s;
          A.cost[me] = s / max(1.0f, A.ref[me]);
        }
      });
    }
    A.sel[lv[0].q[0].s] = it;
    size_t total = 0;
    for (size_t l = 0; l < lv.size(); l++) {
      Lv &L = lv[l];
      vector<vector<u32>> un(L.ch.size());
      atomic<size_t> cnt{0};
      auto on = [&](u32 y) { return A.sel[y & ~END].load(memory_order_relaxed) == it; };
      par(L.ch.size(), [&](size_t c, int) {
        Chunk &C = L.ch[c];
        size_t z = 0;
        for (size_t i = 0; i + 1 < C.off.size(); i++) {
          if (!on(L.q[c * CH + i].s)) continue;
          z++;
          u32 st = C.off[i];
          for (u32 x = st; x < C.off[i + 1]; x++)
            if (C.a[x] & END) {
              if (x == st) A.sel[C.a[x] & ~END].store(it, memory_order_relaxed);
              else un[c].push_back(st);
              st = x + 1;
            }
        }
        cnt += z;
      });
      if (cnt == 0) break;
      total += cnt;
      auto pick = [&](const Chunk &C, u32 st) {
        u32 bx = 0;
        float b = 1e38f;
        for (u32 x = st;; x++) {
          u32 y = C.a[x] & ~END;
          float v = A.cost[y] / A.cn[y].load(memory_order_relaxed);
          if (v < b) {
            b = v;
            bx = y;
          }
          if (C.a[x] & END) break;
        }
        return bx;
      };
      for (int r = 0; r < RR; r++) {
        atomic<size_t> left{0};
        par(un.size(), [&](size_t c, int) {
          Chunk &C = L.ch[c];
          auto &u = un[c];
          size_t z = 0;
          for (u32 st : u) {
            bool ok = false;
            for (u32 x = st; !ok; x++) {
              ok = on(C.a[x]);
              if (C.a[x] & END) break;
            }
            if (!ok) u[z++] = st;
          }
          u.resize(z);
          left += z;
          for (u32 st : u)
            for (u32 x = st;; x++) {
              A.cn[C.a[x] & ~END].fetch_add(1, memory_order_relaxed);
              if (C.a[x] & END) break;
            }
        });
        if (left == 0) break;
        par(un.size(), [&](size_t c, int) {
          for (u32 st : un[c]) A.vo[pick(L.ch[c], st)].fetch_add(1, memory_order_relaxed);
        });
        par(un.size(), [&](size_t c, int) {
          for (u32 st : un[c]) {
            u32 y = pick(L.ch[c], st);
            if (r == RR - 1 || A.vo[y].load(memory_order_relaxed) * 2 >= A.cn[y].load(memory_order_relaxed))
              A.sel[y].store(it, memory_order_relaxed);
          }
        });
        par(un.size(), [&](size_t c, int) {
          Chunk &C = L.ch[c];
          for (u32 st : un[c])
            for (u32 x = st;; x++) {
              A.cn[C.a[x] & ~END].store(0, memory_order_relaxed);
              A.vo[C.a[x] & ~END].store(0, memory_order_relaxed);
              if (C.a[x] & END) break;
            }
        });
      }
      // who needs what: each need counts for the cheapest of the answers that were chosen
      par(L.ch.size(), [&](size_t c, int) {
        Chunk &C = L.ch[c];
        for (size_t i = 0; i + 1 < C.off.size(); i++) {
          if (!on(L.q[c * CH + i].s)) continue;
          u32 bx = 0;
          float b = 1e38f;
          for (u32 x = C.off[i]; x < C.off[i + 1]; x++) {
            u32 y = C.a[x] & ~END;
            if (on(y) && A.cost[y] < b) {
              b = A.cost[y];
              bx = y;
            }
            if (C.a[x] & END) {
              A.vo[bx].fetch_add(1, memory_order_relaxed);
              b = 1e38f;
            }
          }
        }
      });
    }
    for (auto &L : lv)
      par(L.ch.size(), [&](size_t c, int) {
        size_t hi = min(L.q.size(), (c + 1) * (size_t)CH);
        for (size_t i = c * CH; i < hi; i++) {
          u32 x = L.q[i].s;
          float nr = A.vo[x].exchange(0, memory_order_relaxed);
          A.ref[x] = it == 1 ? nr : (A.ref[x] + 2 * nr) / 3;
        }
      });
    return total;
  }
  // from the levels to plain arrays, and back
  vector<u64> bestSet;
  size_t bestN = ~0ULL;
  size_t polish(Arrs &A, vector<Lv> &lv, double secs, double T, u64 seed) {
    Graph P;
    u64 N = 0;
    for (auto &L : lv) N += L.q.size();
    vector<u32> id(A.cap);
    {
      u64 b = 0;
      for (auto &L : lv) {
        for (size_t i = 0; i < L.q.size(); i++) id[L.q[i].s] = (u32)(b + i);
        b += L.q.size();
      }
    }
    vector<uint8_t> sel(N, 0), warm;
    P.N = N;
    P.no.reserve(N + 1);
    P.no.push_back(0);
    P.ao.push_back(0);
    u64 b = 0;
    for (auto &L : lv) {
      for (size_t c = 0; c < L.ch.size(); c++) {
        Chunk &C = L.ch[c];
        for (size_t i = 0; i + 1 < C.off.size(); i++) {
          u32 me = (u32)(b + c * CH + i);
          for (u32 x = C.off[i]; x < C.off[i + 1]; x++) {
            {
              u32 z = id[C.a[x] & ~END];
              bool twice = false;
              for (u64 q = P.ao.back(); q < P.al.size(); q++) twice |= P.al[q] == z;
              if (!twice) P.al.push_back(z);
            }
            if (C.a[x] & END) {
              P.ao.push_back(P.al.size());
              P.own.push_back(me);
            }
          }
          P.no.push_back(P.own.size());
          if (A.best[L.q[c * CH + i].s]) sel[me] = 1;
        }
      }
      b += L.q.size();
    }
    P.M = P.own.size();
    vector<u32>().swap(id);
    P.ro.assign(N + 2, 0);
    for (u32 x : P.al) P.ro[x + 2]++;
    for (u64 i = 0; i < N; i++) P.ro[i + 2] += P.ro[i + 1];
    P.rv.resize(P.al.size());
    for (u64 n = 0; n < P.M; n++)
      for (u64 i = P.ao[n]; i < P.ao[n + 1]; i++) P.rv[P.ro[P.al[i] + 1]++] = (u32)n;
    if (!bestSet.empty()) {
      warm.assign(N, 0);
      u64 b2 = 0;
      for (auto &L : lv) {
        par((L.q.size() + 4095) / 4096, [&](size_t c, int) {
          for (size_t i = c * 4096; i < min(L.q.size(), (c + 1) * 4096); i++)
            warm[b2 + i] = binary_search(bestSet.begin(), bestSet.end(), A.S.k[L.q[i].s].load(memory_order_relaxed));
        });
        b2 += L.q.size();
      }
      // a need without an answer, because the plan or the rule for it has changed: the best start is not complete then
      u64 miss = 0;
      for (u64 n = 0; n < P.M; n++) {
        if (!warm[P.own[n]]) continue;
        bool ok = false;
        for (u64 i = P.ao[n]; i < P.ao[n + 1] && !ok; i++) ok = warm[P.al[i]];
        miss += !ok;
      }
      if (miss) {
        if (TALK > 1) printf("    the best choice so far has %llu gaps\n", (unsigned long long)miss);
        warm.clear();
      }
    }
    {
      u64 z = 0;
      for (u64 i = 0; i < N; i++) z += sel[i];
      if (z >= (u64)TOGETHER) {
        auto pf = [&](size_t n, auto f) { par(n, f); };
        SharedChoice Q(P);
        bool w = !warm.empty();
        Q.sel = w ? warm : sel;
        Q.cnt.assign(P.M, 0);
        Q.lk.assign(P.M, 0);
        long tot = 0;
        for (u64 x = 0; x < N; x++)
          if (Q.sel[x]) {
            tot++;
            for (u64 i = P.ro[x]; i < P.ro[x + 1]; i++) Q.cnt[P.rv[i]]++;
          }
        SharedChoice::W w0;
        for (u64 x = N; x-- > 1;)
          if (Q.sel[x] && !Q.needed((u32)x)) {
            w0.delta = 0;
            Q.put(w0, (u32)x, 0);
            Q.cascade(w0, (u32)x);
            Q.rel(w0);
            tot += w0.delta;
          }
        Q.total = tot;
        double t0 = now();
        Q.run(pf, secs, w ? T * 0.3 : T, seed);
        u64 r = 0;
        for (u64 x = N; x-- > 1;)
          if (Q.sel[x] && !Q.needed((u32)x)) {
            w0.delta = 0;
            Q.put(w0, (u32)x, 0);
            Q.cascade(w0, (u32)x);
            Q.rel(w0);
          }
        for (u64 x = 0; x < N; x++) r += Q.sel[x];
        u64 g = TALK > 1 ? Q.gaps() : 0;
        if (TALK > 1)
          printf("    %.2fM positions, %.2fM needs: from %ld to %llu in %.0fs, %llu gaps\n", N * 1e-6, P.M * 1e-6, tot,
                 (unsigned long long)r, now() - t0, (unsigned long long)g);
        if (r <= bestN) {
          bestN = r;
          bestSet.clear();
        }
        b = 0;
        for (auto &L : lv) {
          for (size_t i = 0; i < L.q.size(); i++) {
            A.best[L.q[i].s] = Q.sel[b + i];
            if (bestN == r && Q.sel[b + i]) bestSet.push_back(A.S.k[L.q[i].s].load(memory_order_relaxed));
          }
          b += L.q.size();
        }
        if (bestN == r) sort(bestSet.begin(), bestSet.end());
        return r;
      }
    }
    // several searches side by side, each with its own temperature. The best one wins, and the next round starts from it.
    int K = max(1, min<int>(PL.T, (int)min<double>(PTH, 8e9 / (N + 2.0 * P.M + 1))));
    vector<unique_ptr<Choice>> ps(K);
    vector<u64> res(K, ~0ULL);
    double lo = 1e30, hi = 0;
    par(K, [&](size_t k, int) {
      ps[k] = make_unique<Choice>(P);
      Choice &Q = *ps[k];
      Q.rs = mix(seed * 7919 + k * 104729 + 1);
      Q.sel = !warm.empty() && (K < 2 || k % 4 != 0) ? warm : sel;
      Q.cnt.assign(P.M, 0);
      for (u64 x = 0; x < N; x++)
        if (Q.sel[x]) {
          Q.total++;
          for (u64 i = P.ro[x]; i < P.ro[x + 1]; i++) Q.cnt[P.rv[i]]++;
        }
      for (u64 x = N; x-- > 1;)
        if (Q.sel[x] && !Q.needed((u32)x)) {
          Q.off((u32)x);
          Q.cascade((u32)x);
        }
      Q.lg.clear();
      res[k] = Q.run(secs, (!warm.empty() && (K < 2 || k % 4 != 0) ? T * 0.3 : T) * pow(2.0, K > 1 ? (double)k / (K - 1) * 2 - 1 : 0));
    });
    size_t bk = 0;
    for (int k = 0; k < K; k++) {
      if (res[k] < res[bk]) bk = k;
      lo = min<double>(lo, res[k]);
      hi = max<double>(hi, res[k]);
    }
    if (TALK > 1) {
      printf("    local search, %d at once: %.0f to %.0f, by temperature:", K, lo, hi);
      for (int k = 0; k < K; k += max(1, K / 8))
        printf(" %.2f %llu", T * pow(2.0, K > 1 ? (double)k / (K - 1) * 2 - 1 : 0), (unsigned long long)res[k]);
      printf("\n");
    }
    auto &bs = ps[bk]->sel;
    if (res[bk] <= bestN) {
      bestN = res[bk];
      bestSet.clear();
    }
    b = 0;
    for (auto &L : lv) {
      for (size_t i = 0; i < L.q.size(); i++) {
        A.best[L.q[i].s] = bs[b + i];
        if (bestN == res[bk] && bs[b + i]) bestSet.push_back(A.S.k[L.q[i].s].load(memory_order_relaxed));
      }
      b += L.q.size();
    }
    if (bestN == res[bk]) { sort(bestSet.begin(), bestSet.end()); }
    return res[bk];
  }
  // try the other answers in the chosen positions, from the last moves to the first, each with an effort that fits what the present answer costs
  void sweep(Arrs &A, vector<Lv> &lv, vector<Th> &th, double sf, double until) {
    atomic<u64> tried{0}, good{0};
    for (int l = (int)lv.size() - 1; l >= 0; l--) {
      Lv &L = lv[l];
      if (now() > until) break;
      vector<u32> ids;
      for (size_t i = 0; i < L.q.size(); i++)
        if (A.best[L.q[i].s]) ids.push_back((u32)i);
      par((ids.size() + 3) / 4, [&](size_t c, int k) {
        Th &t = th[k];
        size_t hi = min(ids.size(), (c + 1) * 4);
        for (size_t y = c * 4; y < hi; y++) {
          const Q &q = L.q[ids[y]];
          if (now() > until) continue;
          U opp = B.board & ~upto(q.next) & ~q.mine, wins = B.winning(q.mine);
          for (U room = q.next; room != 0; room &= room - 1) {
            U m = B.lo1(room), o = opp | m, n1 = B.up(q.next, m);
            if ((wins & n1) != 0 || n1 == 0) continue;
            float cs = 1e30f;
            bool ok = false;
            Kid al[20];
            int n = 0;
            for (U a = B.replies(o, n1); a != 0; a &= a - 1) {
              U d = B.lo1(a), mi = q.mine | d, n2 = B.up(n1, d);
              K2 h = key(mi, n2);
              if (known(h) == 2) {
                ok = true;
                break;
              }
              if (KP.has(h)) {
                u64 s = A.S.find(h);
                if (s != ~0ULL) cs = min(cs, A.cost[s]);
                continue;
              }
              int z = classify(mi, o, n2);
              if (z == 1) {
                ok = true;
                break;
              }
              V x;
              if (z == 0 || (look(h, x) && x.dn == 0)) continue;
              al[n++] = {mi, n2, h};
            }
            if (!ok && cs > 1.01f)
              for (U a = B.replies(o, n1); a != 0; a &= a - 1) {
                U d = B.lo1(a), mi = q.mine | d, n2 = B.up(n1, d);
                if ((B.winning(o) & n2) != 0) continue;
                if (strongC(mi, o, n2, key(mi, n2))) {
                  ok = true;
                  break;
                }
              }
            if (ok || cs <= 1.01f || cs > 1e29f) continue;
            for (int j = 0; j < n; j++) {
              tried++;
              t.lim = t.nodes + (u64)min<double>(SMAX, max(30.0, sf * cs));
              t.abortTo = 1000;
              search(t, 0, al[j].mine, o, al[j].next, al[j].k, NEV, NEV);
              if (KP.has(al[j].k)) good++;
            }
          }
        }
      });
    }
    u64 n = 0;
    for (auto &t : th) n += t.nodes;
    if (TALK > 1)
      printf("    tried %.2fM other answers, %.2fM of them are good, %.2fG positions so far\n", tried * 1e-6, good * 1e-6, n * 1e-9);
    fflush(stdout);
  }
  size_t save(const char *file, int first, U mine, U next, const Arrs &A) {
    struct Cd {
      K2 id;
      P3 p;
      int8_t col, s;
      string t;
    };
    struct Rs {
      vector<Cd> c;
      vector<int> e;
    };
    string out;
    const char *dg = "0123456789abcdefghijk";
    if (first >= 0) out.push_back(dg[first]);
    vector<P3> q;
    Slots seen;
    u64 cap = 1 << 16;
    while (cap < A.S.n * 2) cap <<= 1;
    seen.init(cap);
    q.push_back({mine, 0, next});
    seen.put(key(mine, next));
    for (size_t lo = 0; lo < q.size();) {
      size_t hi = min(q.size(), lo + 50000);
      vector<Rs> rs(hi - lo);
      par((hi - lo + 63) / 64, [&](size_t g, int) {
        for (size_t x = g * 64; x < min(hi - lo, (g + 1) * 64); x++) {
          P3 e = q[lo + x];
          Rs &r = rs[x];
          U wins = B.winning(e.mine);
          for (U room = e.next; room != 0; room &= room - 1) {
            U m = B.lo1(room), o = e.opp | m, nx = B.up(e.next, m);
            if ((wins & nx) != 0 || nx == 0) continue;
            for (U t = B.replies(o, nx); t != 0; t &= t - 1) {
              U d = B.lo1(t), mi = e.mine | d, n2 = B.up(nx, d);
              K2 h = key(mi, n2);
              int z = 9;
              if (B.settled(win, mi, o, n2)) z = 1;
              else {
                u64 sl = A.S.find(h);
                if (sl != ~0ULL && A.best[sl]) z = 2;
              }
              if (z < 9) r.c.push_back({h, {mi, o, n2}, (int8_t)B.co[cz(d)], (int8_t)z, string()});
            }
            {
              bool easy = false;
              size_t b0 = r.e.empty() ? 0 : r.e.back();
              for (size_t y = b0; y < r.c.size(); y++) easy |= r.c[y].s == 1;
              if (!easy)
                for (int ps = 0; ps < 2; ps++) {
                  bool got = false;
                  for (U t = B.replies(o, nx); t != 0 && !got; t &= t - 1) {
                    U d = B.lo1(t), mi = e.mine | d, n2 = B.up(nx, d);
                    if ((B.winning(o) & n2) != 0) continue;
                    K2 h = key(mi, n2);
                    int v = known(h);
                    if (ps == 0 ? v != 2 : v != 0) continue;
                    string tx;
                    if (planText(mi, o, n2, tx)) {
                      r.c.push_back({h, {mi, o, n2}, (int8_t)B.co[cz(d)], 1, tx});
                      got = true;
                    }
                  }
                  if (got) break;
                  if (ps == 0 && r.c.size() > b0) break;
                }
            }
            r.e.push_back((int)r.c.size());
          }
        }
      });
      for (size_t i = lo; i < hi; i++) {
        Rs &r = rs[i - lo];
        int b = 0;
        for (int e : r.e) {
          int bj = -1, bs = 99;
          for (int j = b; j < e; j++) {
            int z = r.c[j].s == 2 && seen.find(r.c[j].id) != ~0ULL ? 0 : r.c[j].s;
            if (z < bs) {
              bs = z;
              bj = j;
            }
          }
          if (bj < 0) {
            printf("no answer\n");
            exit(1);
          }
          if (!r.c[bj].t.empty()) {
            out.push_back((char)('A' + r.c[bj].col));
            out += r.c[bj].t;
          } else out.push_back(dg[r.c[bj].col]);
          if (bs == 2) {
            seen.put(r.c[bj].id);
            q.push_back(r.c[bj].p);
          }
          b = e;
        }
      }
      lo = hi;
    }
    munmap((void *)seen.k, cap * 8);
    string wr;
    for (size_t i = 0; i < out.size(); i += 100) wr += out.substr(i, 100) + "\n";
    FILE *f = fopen(file, "w");
    fwrite(wr.data(), 1, wr.size(), f);
    fclose(f);
    return q.size();
  }
  size_t shrink(bool isf, const char *in, const char *file, double secs) {
    nth = PL.T;
    initLow();
    int first = -1;
    if (isf) {
      FILE *f = fopen(in, "r");
      if (!f) return 0;
      int c;
      while ((c = fgetc(f)) != EOF && dig(c) < 0);
      first = dig(c);
      fclose(f);
    }
    vector<P3> q;
    size_t start, least;
    if (!isf && access(in, F_OK)) {
      for (int c = 0; c <= (B.w - 1) / 2; c++) {
        vector<P3> x;
        string pf = string(in) + ".c" + to_string(c);
        if (!read(pf.c_str(), -1, x, c)) return 0;
        printf("  %s: %zu positions\n", pf.c_str(), x.size());
        q.insert(q.end(), x.begin() + (q.empty() ? 0 : 1), x.end());
      }
      start = q.size();
      least = ~0ULL;
    } else {
      if (!read(in, first, q)) return 0;
      start = q.size();
      least = start;
    }
    for (auto &e : q) KP.add(key(e.mine, e.next));
    P3 root = q[0];
    if (const char *al = getenv("ALSO")) {
      string l = string(al) + ",", f;
      for (char ch : l) {
        if (ch != ',') {
          f.push_back(ch);
          continue;
        }
        vector<P3> x;
        if (!f.empty() && read(f.c_str(), first, x)) {
          for (auto &e : x) KP.add(key(e.mine, e.next));
          printf("  also %s: %zu positions, %.2fM together\n", f.c_str(), x.size(), KP.n * 1e-6);
          fflush(stdout);
        }
        f.clear();
      }
    }
    vector<P3>().swap(q);
    vector<Th> th(nth);
    for (auto &t : th) t.st = stack();
    done = false;
    double t0 = now(), sf = SF;
    int still = 0;
    for (int r = 1;; r++) {
      u64 c = 1 << 16;
      while (c < KP.n * 3 / 2 + 20000000) c <<= 1;
      Arrs A;
      A.init(c);
      vector<Lv> lv;
      askAll = KP.n < ASKALL;
      double ta = now();
      u64 total = graph(root.mine, root.next, A, lv, th);
      double t1 = now();
      size_t bn = ~0ULL;
      for (int it = 1; it <= ITER; it++) {
        size_t n = choose(A, lv, it);
        if (n < bn) {
          bn = n;
          for (auto &L : lv)
            par(L.ch.size(), [&](size_t c, int) {
              size_t hi = min(L.q.size(), (c + 1) * (size_t)CH);
              for (size_t i = c * CH; i < hi; i++) A.best[L.q[i].s] = A.sel[L.q[i].s].load(memory_order_relaxed) == it;
            });
        }
      }
      size_t gr = bn;
      if (PSEC > 0) {
        size_t n = polish(A, lv, r == 1 ? min(PSEC, 10.0) : PSEC, PT, SEED * 1000 + r);
        bn = min(bn, n);
      }
      double t2 = now();
      size_t was = least;
      if (bn < least) least = min(least, save(file, first, root.mine, root.next, A));
      if (TALK)
        printf("  round %d, %.0fs: %.1fM asked, %.1f%% yes; %.2fM positions can come up, %.2fM are proved%s, chosen %zu -> %zu, least %zu "
               "(%.1fs + %.1fs)\n",
               r, now() - t0, SA * 1e-6, 100.0 * SY / max<u64>(1, SA), total * 1e-6, KP.n * 1e-6, KP.full ? " (full)" : "", gr, bn, least,
               t1 - ta, t2 - t1);
      fflush(stdout);
      still = least < was * 0.998 ? 0 : still + 1;
      if (now() - t0 > secs || KP.full || still >= STILL) {
        A.drop();
        break;
      }
      sweep(A, lv, th, sf, min(t0 + secs, now() + max(20.0, (t0 + secs - now()) * SHARE)));
      sf *= 1.6;
      A.drop();
    }
    for (auto &t : th) free(t.st);
    printf("%s: %zu -> %zu positions (%.1f%% less), %.0fs\n", in, start, least, 100.0 * (start - least) / start, now() - t0);
    fflush(stdout);
    return least;
  }
};
struct Job {
  int w, h;
  bool first, win;
  string f;
};
static size_t one(const Job &j, const string &out, double secs) {
  if (j.w * j.h <= 64) {
    Solver<u64> s(j.w, j.h, j.win);
    return s.shrink(j.first, j.f.c_str(), out.c_str(), secs);
  }
  Solver<u128> s(j.w, j.h, j.win);
  return s.shrink(j.first, j.f.c_str(), out.c_str(), secs);
}
int main(int argc, char **argv) {
  if (argc < 6) {
    printf("shrink LIST THREADS GB SECONDS PASSES\n");
    return 1;
  }
  INIT = (int)option("INIT", 1);
  ORD = (int)option("ORD", 1);
  ITER = (int)option("ITER", 4);
  RR = (int)option("RR", 6);
  SF = option("SF", 4);
  SMAX = (u64)option("SMAX", 100000);
  TALK = (int)option("TALK", 1);
  TRI = (int)option("TRI", 1);
  WORK = (int)option("WORK", 3000);
  S1 = option("S1", 4);
  ASKALL = option("ASKALL", 2e6);
  STILL = (int)option("STILL", 6);
  PSEC = option("PSEC", 10);
  PT = option("PT", 3);
  PTH = option("PTH", 64);
  TOGETHER = option("TOGETHER", 20000);
  PMAX = (int)option("PMAX", 400);
  u64 asked = 1, cap = 1;
  while (asked < option("ASK", 0.0625) * (1ULL << 30)) asked <<= 1;
  while (cap < option("KEEP", 0.0625) * (1ULL << 30)) cap <<= 1;
  akm = asked - 1;
  PL.start(atoi(argv[2]));
  double seconds = atof(argv[4]);
  int passes = atoi(argv[5]);
  vector<Job> js;
  {
    FILE *f = fopen(argv[1], "r");
    if (!f) {
      printf("no file %s\n", argv[1]);
      return 1;
    }
    char a[16], b[16], c[1000];
    int w, h;
    while (fscanf(f, "%d %d %15s %15s %999s", &w, &h, a, b, c) == 5) js.push_back({w, h, !strcmp(a, "first"), !strcmp(b, "win"), c});
    fclose(f);
  }
  clusters = (u64)(atof(argv[3]) * 1e9 / 64);
  vc = (atomic<uint8_t> *)calloc(VCM + 1, 1);
  for (int p = 1; p <= passes; p++)
    for (auto &j : js) {
      SEED = p - 1 + (u64)option("SEED", 0);
      SA = SY = akn = 0;
      AK = (atomic<u64> *)mmap(0, asked * 8, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
      tt = bigTable(clusters);
      KP.n = 0;
      KP.full = false;
      KP.init(cap);
      string o = j.f + ".new";
      unlink(o.c_str());
      size_t n = one(j, o, seconds);
      if (n && !access(o.c_str(), F_OK)) rename(o.c_str(), j.f.c_str());
      munmap((void *)AK, asked * 8);
      munmap((void *)tt, clusters * 64);
      munmap((void *)KP.k, cap * 8);
    }
  fflush(stdout);
  _exit(0); // the threads of the pool are still waiting
}
