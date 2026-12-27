// An experiment, and nothing here has been checked by Lean: all heights at once, with exact rows at the bottom and at the top of the board. See "Exact rows at the bottom and at the top" in the README of the repository.
//
//   two-ended W K T POSITION THREADS GB SECONDS
//
// The lowest K rows and the highest T rows are exact (K and T even), and between them is an even number of rows, at least 4. There p answers on top, and also has "free
// moves": p may drop a disc somewhere in the middle of a column, without saying where. p is the first player and has moved, and it's q's turn.
//
// The model has 4 rows for the middle, and two views of them: from below (rows 0..K+3) and from above (rows K..K+T+3). A column in the middle is in one of these states.
// "Below" is its disc in row K-1.
//   next = row K,   p below:            q gets K, K+2, ..            next = row K+1, p below, p in K:  q gets K+1, K+3, .. (p moved right away)
//   next = row K+1, p below, not in K:  p moved further up, on one of its answers: K+1 is p's (from below) and K+2 (from above)
//   next = row K+1, q below, p in K:    q gets K+1, K+3, ..          next = row K,   q below, p in K:  p moved further up: K+3 is p's (from above)
//   next = row K,   q below, not in K:  p hasn't answered: q gets K (a loose cell), K+2, ..; next = row K+1: p moved further up
//
// The rules have switches, because a proof in Lean gets shorter with each one that isn't needed. These defaults were enough for all cases that got a yes:
//   LE=1, FL=1   free moves of p in an even or in an odd row of the middle        FR=1     p doesn't have to answer q's disc in row K-1 on top
//   INNER=1      a line of p inside the middle rows (WMK=5: two of three kinds)   MP=1     free moves count for lines there in columns that have got further up, too
//   TEMPO=1      taking turns, as in Connect4/Turns.lean                          SUBS, STK, MW, PZ, HAS=0: sharper versions of these rules, which weren't needed
//
//   TAIL=1       above the highest exact rows there's an even number of further rows, where p answers on top
//   PAIR=1       with a stack in the middle column that p doesn't touch: if q goes on there, p answers on top, and it's the same position with two more discs. This is
//                wugang6812's idea. It leaves positions unproved: PAIRS=file writes them, and then POSITION "list" with FILE and CENTRE looks at them for a stack near the top.
//   REPLAY=s     after a yes with TAIL=1, play the strategy with the rules that Lean knows (towers.h), for at most s seconds. Never believe a yes without it.
#include "../common/samples.h"
#include "towers.h"
#include <fstream>
#include <map>
#include <sstream>
static int INIT = 1, PAIR = 0;
static u128 PA = 0, PO = 0, PN = 0; // the stack
static int STK = 0, LASTC = 1, FLK = 3, WMK = 5, TAIL = 0, MW = 0, STACK = 1, MP = 1, PZ = 0, HAS = 0, SUBS = 0, INNER = 1, TEMPO = 1,
           KK = 6, FL = 1, LE = 1, FR = 1;
template <class U> struct Top {
  int w, k, t, K, S;
  U mk = 0, lo = 0, rk = 0, mid = 0, tp = 0, zone = 0, last = 0, r0 = 0, r1 = 0, rl = 0, stripe = 0, wide, all = 0, dn = 0, up = 0, tk = 0,
    mv = 0, cl = 0, upT = 0, allT = 0;
  Top(int w_, int T_) : w(w_), k(KK), t(T_), K(k + 4 + t), S(K + (TAIL ? 4 : 2)) {
    for (int c = 0; c < w; c++) {
      int s = c * S;
      auto b = [&](int r) { return U(1) << (s + r); };
      for (int r = 0; r < K; r++) {
        all |= b(r);
        if (r < k) lo |= b(r);
        else if (r < k + 4) mid |= b(r);
        else tp |= b(r);
      }
      rk |= b(k);
      r0 |= b(k + 4);
      r1 |= b(k + 5);
      rl |= b(k - 1);
      last |= b(K - 1);
      for (int r = K - 1; r >= 0; r -= 2) stripe |= b(r);
      tk |= b(K);
      if (TAIL) stripe |= b(K + 1);
    }
    if (STACK) mk = U(1) << ((w / 2) * S + K + 1);
    zone = lo | tp;
    dn = lo | mid;
    up = mid | tp;
    mv = all;
    cl = last;
    upT = up;
    allT = all;
    if (TAIL) {
      mv |= tk << 1;
      cl = tk << 1;
      upT |= tk | (tk << 1) | (tk << 2);
      allT |= tk | (tk << 1) | (tk << 2);
    }
    wide = (U(1) << S) - 1;
  }
  static inline U lo1(U x) { return x & (~x + 1); }
  static inline bool hit(int d, U x) {
    U y = x & (x >> d);
    return (y & (y >> (2 * d))) != 0;
  }
  inline bool four(U x) const { return hit(1, x) || hit(S, x) || hit(S + 1, x) || hit(S - 1, x); }
  static inline U comp(int d, U x) {
    U r = x >> d, l = x << d;
    return (r & (x >> (2 * d)) & ((x >> (3 * d)) | l)) | (l & (x << (2 * d)) & ((x << (3 * d)) | r));
  }
  inline U winning(U x) const { return (((x << 1) & (x << 2) & (x << 3)) | comp(S, x) | comp(S + 1, x) | comp(S - 1, x)) & all; }
  static inline bool through(int d, U n, U v) {
    n &= n >> d;
    n &= n >> (2 * d);
    if (n == 0) return false;
    v |= v >> d;
    return (n & (v | (v >> (2 * d)))) != 0;
  }
  inline bool cross(U n, U v) const { return v != 0 && (through(S, n, v) || through(S + 1, n, v) || through(S - 1, n, v)); }
  inline U colOf(U b) const { return wide << (cz(b) / S * S); }
  // a set of cells in row k, one for each column that's in the middle or above it
  struct In {
    U at, E, O, an, pl, ql, pass, flE, flO, pf1, pf2, fresh, sl, st, ml, mt, x4;
  };
  In look(U a, U o, U nx) const {
    In x;
    U in = nx & (rk | (rk << 1)), tpn = (a | o) & r0;
    x.pass = tpn >> 4;
    x.E = in & rk;
    x.O = (in >> 1) & rk;
    x.at = x.E | x.O | x.pass;
    x.an = a & rk;
    x.pl = (a & rl) << 1;
    x.ql = (o & rl) << 1;
    x.flE = x.E & (x.an | (a >> 1));
    x.flO = x.O & ~x.an;
    U exact = ((o >> 1) | (o >> 2) | o | (o >> 3)) & rk & x.pass, pf = x.pass & ~exact;
    x.x4 = exact | (exact << 1) | (exact << 2) | (exact << 3);
    x.pf1 = pf & (a >> 4);
    x.pf2 = pf & (o >> 4);
    x.fresh = x.ql & ~x.an & x.at;
    // sure discs of p that aren't written down, from below and from above
    x.sl = (x.flO | x.pf1) << 1;
    x.st = (x.pf1 << 2) | (x.pf2 << 3);
    // cells that q may have in the middle, from below and from above
    U e = x.E & ~x.flE, od = x.O & x.an, f1 = x.flO | x.pf1, f2 = x.flE | x.pf2, w2 = f2 & ~x.an & (a >> 1);
    x.ml = e | (e << 2) | (od << 1) | (od << 3) | f1 | (f1 << 2) | (f1 << 3) | ((f2 & ~w2) << 1) | w2 | (f2 << 2) | (f2 << 3) | x.fresh;
    x.mt = e | (e << 2) | (od << 1) | (od << 3) | f1 | (f1 << 1) | (f1 << 3) | f2 | (f2 << 1) | (f2 << 2);
    if (PZ) {
      U wl, wt;
      wins2(a, x, wl, wt);
      U zl = ((wl >> 1) & e) << 2, zt = (((wl | wt) >> 1) & e) << 2;
      zl |= ((wl >> 2) & od) << 3;
      zt |= (((wl | wt) >> 2) & od) << 3;
      x.ml &= ~zl;
      x.mt &= ~zt;
    }
    return x;
  }
  inline U Pl(U a, const In &x) const { return (a & dn) | x.sl; }
  inline U Pt(U a, const In &x) const { return (a & (tp | x.x4)) | x.st; }
  inline U loose(U a, U o, const In &x) const { return ((o & lo) & ~(a << 1)) | x.fresh; }
  inline U looseT(U a, U o) const { return o & tp & ~(a << 1) & ~r0; }
  inline U above(U a, U o) const {
    if (!TAIL) return U(0);
    U x = a & last, y = o & last;
    return (x << 1) | (x << 3) | (y << 2) | (y << 3);
  }
  inline bool quiet(U a, U o, U nx) const {
    In x = look(a, o, nx);
    if (hit(1, U((o & lo) | x.fresh)) || hit(1, U(o & tp))) return false;
    return !cross((o & dn) | x.ml, loose(a, o, x)) && !cross((o & (tp | x.x4)) | x.mt | above(a, o), looseT(a, o));
  }
  inline U mirror(U x) const {
    U y = 0;
    for (int c = 0; c < w; c++) {
      y = (y << S) | (x & wide);
      x >>= S;
    }
    return y;
  }
  inline void key2(U mine, U next, U pd, U &A, U &C) const {
    U n = next | (pd << 2), m1 = mirror(mine), m2 = mirror(n);
    bool f = (m1 < mine || (m1 == mine && m2 < n)) && !(STACK && w % 2 == 0);
    A = f ? m1 : mine;
    C = f ? m2 : n;
  }
  U cells(unsigned c) const {
    U r = 0;
    for (int x = 0; x < w; x++)
      if (c >> x & 1) r |= wide << (x * S);
    return r;
  }
  // where p completes a line. In a column where p has moved in the middle, only the rows count of which we know that they're p's
  inline void wins2(U a, const In &x, U &wl, U &wt) const {
    U fl = x.flE | x.flO, m4 = fl | (fl << 1) | (fl << 2) | (fl << 3), ok = (x.flO << 2) | (x.flE << 3);
    wl = winning(Pl(a, x)) & dn & ~m4;
    wt = winning(Pt(a, x)) & up & (~m4 | ok);
  }
  inline U wmid(U a, const In &x) const {
    if (!INNER) return U(0);
    U r = 0, p = a & x.x4, fl = x.flE | x.flO, m4 = fl | (fl << 1) | (fl << 2) | (fl << 3);
    const U oc = MP ? U(x.flO | x.pf1) : x.flO, ec = MP ? U(x.flE | x.pf2) : x.flE;
    if (WMK & 1)
      for (U c = oc; c != 0; c &= c - 1) r |= winning(U(p | (lo1(c) << 2)));
    for (U c = ec; c != 0; c &= c - 1) {
      if (WMK & 2) r |= comp(S, U(p | (lo1(c) << 1)));
      if ((WMK & 4) && (a & lo1(c)) == 0) r |= winning(U(p | (lo1(c) << 2)));
    }
    const U pf = x.pf1 | x.pf2;
    return r & mid & ~m4 & ~x.x4 & ~(pf | (pf << 1) | (pf << 2) | (pf << 3));
  }
  // columns that q can't leave the middle rows of
  U stuck(U E, U wm) const {
    U r = 0;
    for (U b = E & mid & (wm >> 1); b != 0;) {
      U cw = colOf(lo1(b));
      r |= cw;
      b &= ~cw;
    }
    return r;
  }
  inline U wins(U a, U o, const In &x) const {
    (void)o;
    U wl, wt;
    wins2(a, x, wl, wt);
    return wl | wt;
  }
  inline U wins(U a, U o, U nx) const { return wins(a, o, look(a, o, nx)); }
  U lows(U W, U next) const {
    U go = (TAIL ? U(all | tk) : all) & ~(W >> 1), E = next & all, x = E;
    while ((x = ((x & go) << 2) & allT) != 0) E |= x;
    return E;
  }
  struct Ck {
    const Top &T;
    U ql, qt, E, Eb, F, vl, vt, md, has;
    bool one(U L, U G) const {
      U f = F & G & ~(TAIL || !LASTC ? U(0) : T.last), g = md & G, yb = (((L & T.tp) | (Eb & T.dn)) & ~G) | f, y = (L & ~G) | f;
      return !T.cross(ql | (yb & T.dn & ~md) | (g & ~has), vl) && !T.cross(qt | (y & T.upT & ~md) | g, vt);
    }
    // the columns G lose their order completely: q may get any free cell there, the last one, too
    bool all(U A, U G) const {
      U f = F & G, g = md & G;
      return !T.cross(ql | (((Eb & A) | f) & T.dn & ~md) | (g & ~has), vl) && !T.cross(qt | (((E & A) | f) & T.upT & ~md) | g, vt);
    }
    bool tempo(unsigned N, unsigned st, U L, U G) const {
      for (unsigned a = N & ~st; a; a &= a - 1) {
        int w = __builtin_ctz(a);
        U cw = T.wide << (w * T.S), L2 = L | (E & cw);
        if (!one(L2, G)) return false;
        unsigned r = N & ~(1u << w);
        bool ok = false;
        for (unsigned b = r; b && !ok; b &= b - 1) {
          int f = __builtin_ctz(b);
          U G2 = G | (T.wide << (f * T.S));
          if (one(L2, G2) && tempo(r & ~(1u << f), st, L2, G2)) ok = true;
        }
        if (!ok) return false;
      }
      return true;
    }
  };
  bool steady(U a, U o, U next, const In &x, U E, U Eb, U sk, unsigned c) const {
    U A = cells(c);
    if (pcn(U(next & stripe & ~A)) & 1) return false;
    U L = E & A;
    if (((TAIL ? U(L | (next & A)) : L) & cl) != 0) return false;
    U in = x.E | x.O, md = in | (in << 1) | (in << 2) | (in << 3), fl = x.flE | x.flO, fm = fl | (fl << 1) | (fl << 2) | (fl << 3),
      up1 = (L << 1) & ~fm, ub = ((Eb & A) << 1) & ~fm;
    if (!four(U((Pl(a, x) | ub) & dn)) && !four(U((Pt(a, x) | up1 | (((x.flO << 2) | (x.flE << 3)) & A)) & up)) && (sk & A) == 0 &&
        !(TAIL && hit(S, U((L | (next & A)) & tk))))
      return false;
    U room = (next & zone) | (x.fresh & next);
    if ((room & (o << 1) & (o << 2) & (o << 3)) != 0) return false;
    Ck k{*this,
         U((o & dn) | x.ml),
         U((o & (tp | x.x4)) | x.mt | above(a, o)),
         E,
         Eb,
         U(allT & ~(a | o) & ~(TAIL ? U((o & last) << 1) : U(0))),
         U(loose(a, o, x) | (next & lo & ~(a << 1))),
         U(looseT(a, o) | (next & tp & ~(a << 1) & ~r0)),
         md,
         U(HAS ? Pl(a, x) : U(0))};
    unsigned N = 0, st = 0;
    for (int y = 0; y < w; y++)
      if (!(c >> y & 1) && ((next & stripe) >> (y * S) & wide) != 0) {
        N |= 1u << y;
        if ((((TAIL ? U(E | next) : E) & cl) >> (y * S) & wide) == 0) st |= 1u << y;
      }
    if (!TEMPO) return k.all(A, U(~A));
    U L0 = TAIL || !LASTC ? E : U(E & ~last);
    return k.one(L0, U(0)) && k.tempo(N, st, L0, U(0));
  }
  int steadySet(U mine, U opp, U next) const {
    In x = look(mine, opp, next);
    U wl, wt;
    wins2(mine, x, wl, wt);
    if (!MW) {
      wl &= ~mid;
      wt &= ~mid;
    }
    U E = lows(U(wl | wt), next), Eb = (wt & ~wl & mid) != 0 ? lows(wl, next) : E, wm = wmid(mine, x),
      sk = wm != 0 && STK ? stuck(E, wm) : U(0);
    E &= ~(sk & tp);
    Eb &= ~(sk & tp);
    unsigned q = 0, odd = 0;
    for (int y = 0; y < w; y++) {
      U cw = wide << (y * S);
      if (((TAIL ? U(E | next) : E) & cl & cw) == 0) q |= 1u << y;
      if ((next & stripe & cw) != 0) odd |= 1u << y;
    }
    if (__builtin_popcount(odd & ~q) % 2 == 0) {
      if (steady(mine, opp, next, x, E, Eb, sk, q)) return q;
    } else
      for (int y = 0; y < w; y++)
        if ((q & odd) >> y & 1)
          if (steady(mine, opp, next, x, E, Eb, sk, q & ~(1u << y))) return q & ~(1u << y);
    if (SUBS && TEMPO) {
      unsigned both = q & odd, fill = odd & ~q;
      int most = min(__builtin_popcount(fill), SUBS);
      for (unsigned z = both; z; z = (z - 1) & both) {
        int n = __builtin_popcount(z);
        if (n < 2 || n > most || ((n + __builtin_popcount(fill)) & 1)) continue;
        if (steady(mine, opp, next, x, E, Eb, sk, q & ~z)) return q & ~z;
      }
    }
    return -1;
  }
};

// What a position looks like, in numbers, and the weights for the first guesses of new positions (weights-two-ended.txt).
static const int NFE = 88;
static float LW[NFE];
static int LEARN = 0;
template <class U> static void feats(const Top<U> &B, U a, U o, U nx, U pd, float *f) {
  nx &= ~B.mk;
  if (TAIL) {
    U hi = nx & ((B.tk << 1) | (B.tk << 2));
    nx = (nx & ~hi) | ((hi >> 1) & B.tk) | ((hi >> 2) & B.tk);
  }
  int i = 0;
  typename Top<U>::In x = B.look(a, o, nx);
  U wl, wt;
  B.wins2(a, x, wl, wt);
  U fr = (B.last << 1) - nx, E = B.lows(U(wl | wt), nx), T = (E << 1) & B.all, E0 = B.lows(U(0), nx);
  U pl = B.Pl(a, x), pt = B.Pt(a, x), ol = (o & B.dn) | x.ml, ot = (o & (B.tp | x.x4)) | x.mt,
    vl = B.loose(a, o, x) | (nx & B.lo & ~(a << 1)), vt = B.looseT(a, o) | (nx & B.tp & ~(a << 1) & ~B.r0), nt = nx & B.tp;
  auto P = [&](U y) { f[i++] = pcn(y); };
  auto Q = [&](U y, float s) { f[i++] = pcn(y) * s; };
  auto M = [&](U y) { f[i++] = min(pcn(y), 6); };
  f[i++] = 1;
  Q(U(fr & B.lo), 0.05f);
  Q(U(fr & B.tp), 0.05f);
  P(U(nx & B.lo));
  P(x.E);
  P(x.O);
  P(nt);
  P(U(nx & (B.last << 1)));
  P(x.flE);
  P(x.flO);
  P(U(x.pf1 | x.pf2));
  P(x.fresh);
  P(U(x.an & ~x.pass));
  P(pd);
  P(U(E & B.last));
  P(U(E0 & B.last));
  P(U(nx & B.stripe));
  P(U((o & B.last)));
  U wm = B.wmid(a, x);
  M(wm);
  U ql = B.winning(ol) & B.dn & fr, qt = B.winning(ot) & B.up & fr;
  M(U(wl & T & fr & B.lo));
  M(U(wl & E & fr & B.lo));
  M(U(wl & fr & B.lo & ~T & ~E));
  M(U(wl & fr & B.mid));
  M(U(wt & T & fr & B.tp));
  M(U(wt & E & fr & B.tp));
  M(U(wt & fr & B.tp & ~T & ~E));
  M(U(wt & fr & B.mid));
  M(U(ql & T & B.lo));
  M(U(ql & E & B.lo));
  M(U(ql & B.lo & ~T & ~E));
  M(U(ql & B.mid));
  M(U(qt & T & B.tp));
  M(U(qt & E & B.tp));
  M(U(qt & B.tp & ~T & ~E));
  M(U(qt & B.mid));
  U ml = pl | (T & B.dn), mt = pt | (T & B.up), al = ol | (E & B.dn), at = ot | (E & B.up);
  bool own = false;
  int bad = 0;
  for (int d : {B.S, B.S + 1, B.S - 1}) {
    U y = ml & (ml >> d);
    y &= y >> (2 * d);
    U z = mt & (mt >> d);
    z &= z >> (2 * d);
    int c = pcn(y), c2 = pcn(z);
    own |= c + c2 > 0;
    f[i++] = min(c, 8);
    f[i++] = min(c2, 8);
    y = al & (al >> d);
    y &= y >> (2 * d);
    U w = vl | (vl >> d);
    w |= w >> (2 * d);
    c = pcn(U(y & w));
    z = at & (at >> d);
    z &= z >> (2 * d);
    w = vt | (vt >> d);
    w |= w >> (2 * d);
    c2 = pcn(U(z & w));
    bad += c + c2;
    f[i++] = min(c, 8);
    f[i++] = min(c2, 8);
  }
  f[i++] = own;
  f[i++] = bad == 0;
  f[i++] = own && bad == 0;
  for (int h = 0; h < 2; h++) {
    U z = h ? B.up : B.dn, p = h ? pt : pl, q = h ? ot : ol, np = p | (fr & z), nq = q | (fr & z);
    for (int d : {1, B.S, B.S + 1, B.S - 1}) {
      U y = np & (np >> d);
      y &= y >> (2 * d);
      f[i++] = pcn(y) * 0.1f;
      U e = nq & (nq >> d);
      e &= e >> (2 * d);
      f[i++] = pcn(e) * 0.1f;
      auto two = [&](U t) {
        U b = t >> d, c = t >> (2 * d), r = t >> (3 * d);
        return U((t & (b | c | r)) | (b & (c | r)) | (c & r));
      };
      f[i++] = pcn(U(y & two(p))) * 0.3f;
      f[i++] = pcn(U(e & two(q))) * 0.3f;
    }
  }
  if (i > NFE) {
    printf("too many\n");
    exit(1);
  }
  while (i < NFE) f[i++] = 0;
}
template <class U> struct TT {
  Top<U> B;
  TT(int w, int T) : B(w, T) {}
  struct Rep {
    U mine, next, pd;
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
  inline K2 key(U mine, U opp, U next, U pd) const {
    (void)opp;
    U a, c;
    B.key2(mine, next, pd, a, c);
    return hk(a, c);
  }
  int classify(U mine, U opp, U next, U pd) const {
    if (pd != 0) return 2;
    if ((next & B.mv) == 0 || !B.quiet(mine, opp, next)) return 0;
    if (B.steadySet(mine, opp, next) >= 0) return 1;
    return 2;
  }
  void guess(U mine, U opp, U next, U pd, Rep &R) const {
    R.pn = R.dn = 1;
    sample(mine, opp, next, pd);
    if (!INIT) return;
    if (LEARN) {
      float f[NFE];
      feats(B, mine, opp, next, pd, f);
      float s = 0;
      for (int i = 0; i < NFE; i++) s += f[i] * LW[i];
      R.pn = (u32)(1.5f + min(exp2f(LA - LB * s), LMAX));
      R.dn = (u32)(1.5f + min(exp2f(LC + LD * s), LMAX));
      return;
    }
    U W = B.wins(mine, opp, next);
    int c = 0;
    for (U r = next & B.all; r != 0; r &= r - 1) {
      U m = B.lo1(r);
      if ((W & (m << 1)) == 0) c++;
    }
    R.pn = max(1, c) + (pd != 0);
  }
  struct A3 {
    U a, b, c, pd;
    int d;
  };
  // the disc `m` stands for the next cell in the middle: the column climbs to the end of it
  void climb(U m, bool fl, U &a, U &o) const {
    if ((m & B.rk) != 0) {
      if (fl) return;
      a |= (m << 1) | (m << 3);
      o |= m | (m << 2);
    } else {
      U z = m >> 1;
      if (fl) {
        a |= (z << 1) | (z << 4);
        return;
      }
      a |= z | (z << 2) | (z << 4);
      o |= (z << 1) | (z << 3);
    }
  }
  int answers(U mine, U opp, U next, U m, A3 *r) const {
    typename Top<U>::In x = B.look(mine, opp, next);
    if (PAIR) {
      const U cw = B.wide << ((B.w / 2) * B.S);
      if ((m & cw) != 0 && (mine & cw) == (U)PA && (opp & cw) == (U)PO && (next & cw) == (U)PN && (x.pass & ~cw) == 0) return 0;
    }
    U wl0, wt0;
    B.wins2(mine, x, wl0, wt0);
    U W = wl0 | wt0, nx = next ^ m, a = mine, o = opp, wm = (m & (B.rk | (B.rk << 1))) != 0 ? B.wmid(mine, x) : U(0);
    if ((m & B.rl) != 0) {
      o |= m;
      U n1 = nx | (m << 1), a2 = a | (m << 1), n2 = nx | (m << 2) | ((m << (B.K + 1 - B.k + 1)) & B.mk);
      if ((W & nx & B.zone) != 0 || (wl0 & (m << 1)) != 0) return B.quiet(MP ? a : a2, o, MP ? nx : n2) ? 0 : -1;
      int n = 0;
      if (B.quiet(a2, o, n2)) r[n++] = {a2, o, n2, U(0), (int)(cz(m) / B.S)};
      if (FR && B.quiet(a, o, n1)) {
        int z = rest(a, o, n1, r + n, true);
        if (z > 0) n += z;
      }
      return n ? n : -1;
    }
    if ((m & (B.rk << 1)) != 0 && (next & B.mk) != 0 && (m << (B.K - B.k)) == B.mk) {
      U z = m >> 1;
      if ((wl0 & (z << 2)) != 0 && (mine & (z << 2)) == 0) return 0;
      if ((mine & (z << 2)) == 0) {
        r[0] = {U(a | (z << 2)), U(o | (z << 1)), next, U(0), (int)(cz(m) / B.S)};
      } else r[0] = {a, U(o | (z << 3)), U(next ^ B.mk), U(0), (int)(cz(m) / B.S)};
      return 1;
    }
    U qc = m;
    if (TAIL && (m & (B.tk << 1)) != 0) {
      nx |= m << 1;
      return rest(a, o, nx, r, false);
    }
    if ((m & (B.rk | (B.rk << 1))) != 0) {
      bool E = (m & B.rk) != 0;
      U z = E ? m : U(m >> 1);
      bool fl = E ? (x.flE & z) != 0 : (x.flO & z) != 0;
      U pw = E ? U((z << 1) | (z << 3)) : U((z << 2) | (z << 4));
      if (((W | wm) & pw) != 0) return 0;
      climb(m, fl, a, o);
      U q = E ? U(z << 4) : U(z << 5);
      o |= q;
      nx |= q << 1;
      qc = q;
    } else {
      o |= m;
      nx |= m << 1;
    }
    if (!B.quiet(a, o, nx)) return -1;
    if (TAIL && (qc & B.last) != 0) {
      typename Top<U>::In y = B.look(a, o, nx);
      U n0 = nx ^ (qc << 1);
      if ((B.wins(a, o, y) & n0 & B.zone) != 0) return 0;
      r[0] = {a, o, U(n0 | (qc << 2)), U(0), (int)(cz(qc) / B.S)};
      return 1;
    }
    return rest(a, o, nx, r, false);
  }
  int rest(U a, U o, U nx, A3 *r, bool fresh) const {
    typename Top<U>::In x = B.look(a, o, nx);
    if ((B.wins(a, o, x) & nx & B.zone) != 0) return 0;
    U t = B.winning(U((o & B.dn) | x.ml)) & nx & B.lo;
    t |= B.winning(U((o & (B.tp | x.x4)) | x.mt)) & nx & B.tp;
    if ((t & (t - 1)) != 0) {
      U t2 = B.winning(o) & nx & B.zone;
      if ((t2 & (t2 - 1)) != 0) return -1;
      t = t2;
    } else if (t != 0 && (B.winning(o) & t) == 0) t = 0;
    int n = 0;
    (void)fresh;
    for (int d = 0; d < B.w; d++) {
      U y = nx & (B.wide << (d * B.S)) & (t != 0 ? t : B.mv);
      if (y == 0) continue;
      if (TAIL && (y & (B.tk << 1)) != 0) {
        r[n++] = {a, o, U((nx ^ y) | (y >> 1)), U(0), d};
        continue;
      }
      if ((y & B.rk) != 0) {
        if (LE && (x.flE & y) == 0) r[n++] = {a, o, nx, y, d};
      } else if ((y & (B.rk << 1)) != 0) {
        if (FL && (FLK & ((a & (y >> 1)) != 0 ? 1 : 2))) r[n++] = {a, o, nx, y, d};
      } else r[n++] = {U(a | y), o, U((nx ^ y) | (y << 1)), U(0), d};
    }
    return n == 0 ? -1 : n;
  }
  // p's disc in the middle: where it lands depends on how far the column has climbed
  int outcomes(U mine, U opp, U next, U pd, A3 *r) const {
    U nx = next ^ pd;
    int n = 0;
    const U cw = B.colOf(pd), m4 = cw & B.mid;
    const bool st = (pd & (B.rk << 1)) != 0 && (cw & B.mk) != 0, low = st && (next & B.mk) != 0;
    if (st) {
      U z = pd >> 1;
      nx &= ~B.mk;
      if ((mine & z) != 0 && ((mine & (z << 2)) != 0 || low)) {
        U a0 = (mine & ~m4) | z, o0 = opp & ~m4;
        r[n++] = {a0, o0, U(nx | z), U(0), -1};
        if (!low) {
          U a = a0, o = o0;
          climb(pd, false, a, o);
          r[n++] = {U(a | (pd << 4)), o, U(nx | (pd << 5)), U(0), -1};
        }
        return n;
      }
    }
    if ((pd & B.rk) != 0) {
      r[n++] = {U(mine | pd), opp, U(nx | (pd << 1) | (cw & B.mk)), U(0), -1};
      r[n++] = {mine, opp, U(nx | (pd << 1)), U(0), -1};
      U a = mine, o = opp;
      climb(pd, false, a, o);
      r[n++] = {U(a | (pd << 4)), o, U(nx | (pd << 5)), U(0), -1};
    } else {
      bool f = (mine & (pd >> 1)) == 0;
      r[n++] = {f ? U(mine | pd) : mine, opp, U(nx | (pd >> 1)), U(0), -1};
      U a = mine, o = opp;
      climb(pd, f, a, o);
      r[n++] = {U(a | (pd << 4)), o, U(nx | (pd << 5)), U(0), -1};
    }
    return n;
  }
  int expand(U mine, U opp, U next, U pd, Mv *ms) const {
    int n = 0;
    auto one = [&](A3 *a, int z) {
      Mv &M = ms[n];
      M.opp = a[0].b;
      M.n = 0;
      for (int j = 0; j < z; j++) {
        K2 kk = key(a[j].a, a[j].b, a[j].c, a[j].pd);
        V x;
        u32 pn = 0, dn = 0;
        if (look(kk, x)) {
          if (x.pn == 0) return 1;
          if (x.dn == 0) continue;
          pn = x.pn;
          dn = x.dn;
        } else if (KP.has(kk)) return 1;
        else {
          int cl = classify(a[j].a, a[j].b, a[j].c, a[j].pd);
          if (cl == 1) return 1;
          if (cl == 0) continue;
        }
        Rep &R = M.r[M.n++];
        R.mine = a[j].a;
        R.next = a[j].c;
        R.pd = a[j].pd;
        R.k = kk;
        if (dn != 0) {
          R.pn = pn;
          R.dn = dn;
        } else guess(R.mine, M.opp, R.next, R.pd, R);
      }
      if (M.n == 0) return -1;
      n++;
      return 0;
    };
    A3 a[24];
    if (pd != 0) {
      int q = outcomes(mine, opp, next, pd, a);
      for (int i = 0; i < q; i++) {
        typename Top<U>::In x = B.look(a[i].a, a[i].b, a[i].c);
        if (B.four(B.Pl(a[i].a, x)) || B.four(B.Pt(a[i].a, x))) continue;
        if (one(a + i, 1) < 0) return -1;
      }
      return n;
    }
    U room = next & B.mv;
    if (room == 0) return -1;
    for (; room != 0; room &= room - 1) {
      int z = answers(mine, opp, next, B.lo1(room), a);
      if (z == 0) continue;
      if (z < 0) return -1;
      if (one(a, z) < 0) return -1;
    }
    return n;
  }
  double search(Th &t, int dep, U mine, U opp, U next, U pd, K2 key, u32 tp, u32 td) {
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
    int n = expand(mine, opp, next, pd, ms);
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
      my += search(t, dep + 1, R.mine, M.opp, R.next, R.pd, R.k, (u32)P, (u32)T);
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
    int c = classify(mine, opp, next, U(0));
    if (c != 2) return c;
    K2 k = key(mine, opp, next, U(0));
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
            search(th[i], 0, mine, opp, next, U(0), k, NEV, NEV);
          }
          done = true;
          handIn();
        });
      while (!done) {
        usleep(20000);
        if (now() - t0 > limit) done = true;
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
            return !look(key((U)x.a, (U)x.b, (U)x.c, (U)x.d), v) || (v.pn != 0 && v.dn != 0) ? -1 : v.pn == 0;
          },
          [&](const Sample &x, float *f) { feats(B, (U)x.a, (U)x.b, (U)x.c, (U)x.d, f); });
    return r;
  }

  // POSITION has a code for each column, with commas between them: the discs in the lowest rows from the bottom up ("p", "q"; "A" is a column that p and q have filled in
  // turn), and then, if the column is higher than that, one of these:
  //   E   it's in the middle rows, and it's q's turn there in an even row      O   the same in an odd row, because p has moved right away
  //   /   it has got through the middle rows without a free move of p, and the discs in the highest rows follow
  // "-" is an empty column. So "-,-,p,A/pqpq,-,-,-" has a full column in the middle, and p has moved in column 2 after that. (The other codes are for free moves of p.)
  bool parse(const string &code, U &mine, U &opp, U &next) {
    bool bad = false;
    mine = opp = next = 0;
    int c = 0;
    string cur;
    auto put = [&]() {
      U s = U(1) << (c * B.S);
      int r = 0;
      size_t i = 0;
      for (; i < cur.size() && (cur[i] == 'p' || cur[i] == 'q' || cur[i] == 'A'); i++) {
        if (cur[i] == 'A') {
          for (; r < B.k; r++) (r % 2 ? opp : mine) |= s << r;
        } else {
          (cur[i] == 'p' ? mine : opp) |= s << r;
          r++;
        }
      }
      char ch = i < cur.size() ? cur[i] : '-';
      U z = s << B.k;
      if (ch == 'E') next |= z;
      else if (ch == 'O') {
        mine |= z;
        next |= z << 1;
      } else if (ch == 'H') {
        mine |= z | (z << 2);
        opp |= (z << 1) | (z << 3);
        next |= z << 1;
      } else if (ch == 'F') {
        mine |= z | (z << 2);
        opp |= (z << 1) | (z << 3);
        next |= z << 4;
      } else if (ch == '1') {
        mine |= z;
        next |= (z << 1) | (s << (B.K + 1));
      } else if (ch == '3') {
        mine |= z | (z << 2);
        opp |= z << 1;
        next |= (z << 1) | (s << (B.K + 1));
      } else if (ch == 'e') {
        mine |= z;
        next |= z;
      } else if (ch == 'M') next |= z << 1;
      else if (ch == 'W') {
        mine |= z << 1;
        next |= z;
      } else if (ch == '+') {
        i++;
        opp |= z | (z << 2);
        mine |= (z << 1) | (z << 3);
        r = B.k + 4;
        int en = 0;
        for (; i < cur.size(); i++) {
          if (cur[i] == 'o') {
            en = 1;
            continue;
          }
          if (cur[i] == 'd') {
            en = 2;
            continue;
          }
          (cur[i] == 'p' ? mine : opp) |= s << r;
          r++;
        }
        if (en && (!TAIL || r != B.K)) return bad = true, void();
        if (TAIL && r == B.K && !en && (opp & (s << (r - 1))) != 0) return bad = true, void();
        next |= s << (r + en);
      } else if (ch == '/') {
        i++;
        bool fl = i < cur.size() && cur[i] == '/';
        if (fl) i++;
        bool f0 = i < cur.size() && cur[i] == 'p';
        if (!fl) {
          if (f0) {
            mine |= z | (z << 2);
            opp |= (z << 1) | (z << 3);
          } else {
            opp |= z | (z << 2);
            mine |= (z << 1) | (z << 3);
          }
        } else mine |= f0 ? U(z << 1) : z;
        r = B.k + 4;
        int en = 0;
        for (; i < cur.size(); i++) {
          if (cur[i] == 'o') {
            en = 1;
            continue;
          }
          if (cur[i] == 'd') {
            en = 2;
            continue;
          }
          (cur[i] == 'p' ? mine : opp) |= s << r;
          r++;
        }
        if (en && (!TAIL || r != B.K)) return bad = true, void();
        if (TAIL && r == B.K && !en && (opp & (s << (r - 1))) != 0) return bad = true, void();
        next |= s << (r + en);
      } else next |= s << r;
      c++;
      cur.clear();
    };
    for (char ch : code + ",") {
      if (ch == ',') put();
      else cur.push_back(ch);
    }
    return c == B.w && !bad;
  }
  bool isPair(U mine, U opp, U next, U m) const {
    const U cw = B.wide << ((B.w / 2) * B.S);
    typename Top<U>::In x = B.look(mine, opp, next);
    return (m & cw) != 0 && (mine & cw) == (U)PA && (opp & cw) == (U)PO && (next & cw) == (U)PN && (x.pass & ~cw) == 0;
  }
  int known(U a, U o, U n, U pd) const {
    int c = classify(a, o, n, pd);
    if (c != 2) return c;
    K2 k = key(a, o, n, pd);
    V v;
    if (look(k, v)) {
      if (v.pn == 0) return 1;
      if (v.dn == 0) return 0;
    }
    return KP.has(k) ? 1 : 2;
  }
  int prove(Th &t, U a, U o, U n, U pd, u64 lim) {
    int c = known(a, o, n, pd);
    if (c != 2) return c;
    K2 k = key(a, o, n, pd);
    t.stopAt = t.nodes + lim;
    V v;
    for (int i = 0; i < 400 && t.nodes < t.stopAt; i++) {
      t.abortTo = 1000;
      search(t, 0, a, o, n, pd, k, NEV, NEV);
      if (look(k, v) && (v.pn == 0 || v.dn == 0)) break;
    }
    t.stopAt = ~0ULL;
    return known(a, o, n, pd);
  }
  // PAIRS=file: play the proved strategy through and write down every position where the pair was used: 3 numbers per column, without the stack
  void pairs(const string &code, const char *file, int threads) {
    done = false;
    struct P {
      U a, o, n, pd;
    };
    U a, b, c;
    if (!parse(code, a, b, c)) return;
    vector<P> q{{a, b, c, U(0)}};
    unordered_set<string> seen, out;
    auto ks = [&](const P &e) {
      K2 k = key(e.a, e.o, e.n, e.pd);
      return string((const char *)&k, sizeof k);
    };
    seen.insert(ks(q[0]));
    vector<Th> th(threads);
    for (auto &t : th) t.st = (Mv *)aligned_alloc(64, (sizeof(Mv) * MM * 160 + 63) / 64 * 64);
    atomic<u64> bad{0}, lost{0};
    double t0 = now(), last = t0;
    mutex mx;
    for (size_t lo = 0; lo < q.size();) {
      size_t hi = min(q.size(), lo + 100000);
      vector<vector<vector<P>>> rs(hi - lo);
      vector<vector<string>> pr(hi - lo);
      atomic<size_t> ix{lo};
      vector<thread> ts;
      for (int k = 0; k < threads; k++)
        ts.emplace_back([&, k] {
          Th &t = th[k];
          auto pick = [&](vector<P> v, vector<vector<P>> &r) {
            for (auto &e : v)
              if (classify(e.a, e.o, e.n, e.pd) == 1) return;
            vector<P> yes, un;
            for (auto &e : v) {
              int c = known(e.a, e.o, e.n, e.pd);
              if (c == 1) yes.push_back(e);
              else if (c == 2) un.push_back(e);
            }
            if (yes.empty()) {
              lost++;
              for (u64 L : {(u64)20000, (u64)1000000, (u64)50000000}) {
                for (auto &e : un)
                  if (prove(t, e.a, e.o, e.n, e.pd, L) == 1) {
                    yes.push_back(e);
                    break;
                  }
                if (!yes.empty()) break;
              }
            }
            if (yes.empty()) {
              bad++;
              return;
            }
            r.push_back(yes);
          };
          for (;;) {
            size_t i = ix++;
            if (i >= hi) return;
            const P e = q[i];
            auto &R = rs[i - lo];
            A3 r[24];
            if (e.pd != 0) {
              int z = outcomes(e.a, e.o, e.n, e.pd, r);
              for (int j = 0; j < z; j++) {
                typename Top<U>::In x = B.look(r[j].a, r[j].b, r[j].c);
                if (B.four(B.Pl(r[j].a, x)) || B.four(B.Pt(r[j].a, x))) continue;
                pick({{r[j].a, r[j].b, r[j].c, r[j].pd}}, R);
              }
              continue;
            }
            for (U room = e.n & B.mv; room != 0; room &= room - 1) {
              U m = B.lo1(room);
              if (isPair(e.a, e.o, e.n, m)) {
                string l;
                for (int x = 0; x < B.w; x++)
                  if (x != B.w / 2) {
                    auto f = [&](U y) { return to_string((unsigned)((u64)(y >> (x * B.S)) & (((u64)1 << (B.k + 4)) - 1))); };
                    l += " " + to_string(x) + " " + f(e.a) + " " + f(e.o) + " " + f(e.n);
                  }
                pr[i - lo].push_back(l);
                continue;
              }
              int z = answers(e.a, e.o, e.n, m, r);
              if (z == 0) continue;
              if (z < 0) {
                bad++;
                continue;
              }
              vector<P> v;
              for (int j = 0; j < z; j++) v.push_back({r[j].a, r[j].b, r[j].c, r[j].pd});
              pick(v, R);
            }
          }
        });
      for (auto &t : ts) t.join();
      for (auto &v : pr)
        for (auto &l : v) out.insert(l);
      for (auto &v : rs)
        for (auto &o : v) {
          bool have = false;
          for (auto &e : o)
            if (seen.count(ks(e))) have = true;
          if (!have) {
            seen.insert(ks(o[0]));
            q.push_back(o[0]);
          }
        }
      lo = hi;
      if (now() - last > 30) {
        last = now();
        printf("  walk: %zu of %zu, %zu pairs, %llu lost, %llu bad\n", lo, q.size(), out.size(), (unsigned long long)lost,
               (unsigned long long)bad);
        fflush(stdout);
      }
    }
    FILE *f = fopen(file, "w");
    for (auto &l : out) fprintf(f, "%s\n", l.c_str());
    fclose(f);
    printf("  the strategy has %zu positions, %zu with a pair, %llu lost and found again, %llu bad, %.0fs\n", q.size(), out.size(),
           (unsigned long long)lost, (unsigned long long)bad, now() - t0);
    fflush(stdout);
  }
  // code "list": prove the positions of a file made by PAIRS, with the stack of the environment variable CENTRE (a code with empty columns beside it)
  void list(const char *file, int threads, u64 nodes) {
    U A, O, N;
    if (!parse(getenv("CENTRE"), A, O, N)) {
      printf("bad CENTRE\n");
      return;
    }
    const U cw = B.wide << ((B.w / 2) * B.S);
    A &= cw;
    O &= cw;
    N &= cw;
    struct P {
      U a, o, n;
      string l;
    };
    vector<P> q;
    {
      ifstream f(file);
      string l;
      while (getline(f, l)) {
        istringstream is(l);
        P e{A, O, N, l};
        unsigned x, a, o, n;
        while (is >> x >> a >> o >> n) {
          e.a |= U(a) << (x * B.S);
          e.o |= U(o) << (x * B.S);
          e.n |= U(n) << (x * B.S);
        }
        q.push_back(e);
      }
    }
    done = false;
    vector<Th> th(threads);
    for (auto &t : th) t.st = (Mv *)aligned_alloc(64, (sizeof(Mv) * MM * 160 + 63) / 64 * 64);
    vector<int> res(q.size(), 2);
    double t0 = now();
    size_t open = q.size();
    for (u64 L = nodes / 64; L <= nodes && open; L *= 8) {
      atomic<size_t> ix{0};
      vector<thread> ts;
      for (int k = 0; k < threads; k++)
        ts.emplace_back([&, k] {
          for (;;) {
            size_t i = ix++;
            if (i >= q.size()) return;
            if (res[i] == 2) res[i] = prove(th[k], q[i].a, q[i].o, q[i].n, U(0), L);
          }
        });
      for (auto &t : ts) t.join();
      size_t y = 0, n = 0;
      open = 0;
      for (int r : res) (r == 1 ? y : r == 0 ? n : open)++;
      printf("  list: %zu yes, %zu no, %zu open, %.0fs\n", y, n, open, now() - t0);
      fflush(stdout);
    }
    // the open ones, all threads together
    for (size_t i = 0; i < q.size(); i++)
      if (res[i] == 2) res[i] = solve(q[i].a, q[i].o, q[i].n, threads, 3000, false);
    size_t y = 0, n = 0, z = 0;
    for (size_t i = 0; i < q.size(); i++) {
      (res[i] == 1 ? y : res[i] == 0 ? n : z)++;
      if (res[i] != 1) printf("  not proved (%d):%s\n", res[i], q[i].l.c_str());
    }
    printf("  LIST: %zu yes, %zu no, %zu open of %zu, %.0fs\n", y, n, z, q.size(), now() - t0);
    fflush(stdout);
  }
  int run(const string &code, int threads, double limit) {
    U a, b, c;
    if (!parse(code, a, b, c)) {
      printf("bad code\n");
      return -1;
    }
    {
      const U cw = B.wide << ((B.w / 2) * B.S);
      PA = a & cw;
      PO = b & cw;
      PN = c & cw;
    }
    int r = solve(a, b, c, threads, limit, true);
    if (r == 1 && getenv("PAIRS")) pairs(code, getenv("PAIRS"), threads);
    return r;
  }
};
// Plays a strategy of the model with the rules of towers.h: the middle has four rows, all of them exact, and p plays as the model says.
struct XP {
  u128 a, o, n, A, O, N;
};
struct Walker {
  typedef u128 U;
  TT<U> &s;
  towers::Lowest<U> X;
  towers::Rules<U> R;
  int threads;
  vector<TT<U>::Th> th;
  atomic<u64> lost{0}, hard{0}, bad{0}, sets{0};
  int KM;
  Walker(TT<U> &s_, int T) : s(s_), X(s_.B.w, s_.B.K), R(X), threads(T), th(T), KM(s_.B.k) {
    if (X.S != s.B.S) {
      printf("a replay needs TAIL=1: the rules in Lean have rows above the last exact one\n");
      exit(1);
    }
    for (auto &t : th) t.st = (TT<U>::Mv *)aligned_alloc(64, (sizeof(TT<U>::Mv) * TT<U>::MM * 160 + 63) / 64 * 64);
  }
  int known(U a, U o, U n) {
    int c = s.classify(a, o, n, U(0));
    if (c != 2) return c;
    K2 k = s.key(a, o, n, U(0));
    V v;
    if (look(k, v)) {
      if (v.pn == 0) return 1;
      if (v.dn == 0) return 0;
    }
    return KP.has(k) ? 1 : 2;
  }
  int prove(TT<U>::Th &t, U a, U o, U n, u64 lim) {
    int c = known(a, o, n);
    if (c != 2) return c;
    K2 k = s.key(a, o, n, U(0));
    t.stopAt = t.nodes + lim;
    V v;
    for (int i = 0; i < 200 && t.nodes < t.stopAt; i++) {
      t.abortTo = 1000;
      s.search(t, 0, a, o, n, U(0), k, NEV, NEV);
      if (look(k, v) && (v.pn == 0 || v.dn == 0)) break;
    }
    t.stopAt = ~0ULL;
    return known(a, o, n);
  }
  int row(U m) const { return cz(m) % X.S; }
  // all answers to q's move in column x: the positions after them. 1: nothing to do, 0: there are some, -1: trouble
  int step(TT<U>::Th &t, const XP &e, int x, vector<XP> &out, bool all, string &why) {
    U cw = X.wide << (x * X.S), m = e.n & cw & (X.low | (X.rk << 1));
    if (m == 0) return 1;
    U W = X.winning(e.a) & X.low, o2 = e.o, nx;
    int r = row(m);
    if ((m & X.low) != 0) {
      o2 = e.o | m;
      if (!R.quiet(e.a, o2)) {
        why = "q has a line";
        return -1;
      }
    }
    if ((m & X.top) != 0) {
      if ((W & (e.n ^ m)) != 0) return 1;
      nx = (e.n ^ m) | (m << 2);
      if (R.good(e.a, o2, nx)) return 1;
      TT<U>::A3 a[24];
      U mb = e.N & cw;
      int z = s.answers(e.A, e.O, e.N, mb, a);
      if (z <= 0) {
        why = z == 0 ? "no line at once (last exact row)" : "the model gives up";
        return -1;
      }
      out.push_back({e.a, o2, nx, a[0].a, a[0].b, a[0].c});
      return 0;
    }
    nx = (e.n ^ m) | (m << 1);
    if ((W & nx) != 0) return 1;
    if ((m & X.low) != 0 && r >= KM && r < KM + 4) {
      U y = m << 1;
      U a2 = e.a | y, n2 = (nx ^ y) | (y << 1);
      if (R.good(a2, o2, n2)) return 1;
      out.push_back({a2, o2, n2, e.A, e.O, e.N});
      return 0;
    }
    TT<U>::A3 a[24];
    U mb = e.N & cw & s.B.mv;
    if (mb == 0) {
      why = "the model has no such move";
      return -1;
    }
    int z = s.answers(e.A, e.O, e.N, mb, a);
    if (z <= 0) {
      why = z == 0 ? "no line at once" : "the model gives up";
      return -1;
    }
    vector<XP> c;
    for (int j = 0; j < z; j++) {
      int d = a[j].d;
      if (d < 0) continue;
      U y = nx & (X.wide << (d * X.S)) & (X.low | (X.rk << 1));
      if (y == 0) continue;
      XP q;
      q.o = o2;
      if ((y & X.low) != 0) {
        q.a = e.a | y;
        q.n = (nx ^ y) | (y << 1);
      } else {
        q.a = e.a;
        q.n = (nx ^ y) | (y >> 1);
      }
      if (!R.quiet(q.a, q.o) || (X.winning(q.o) & q.n & X.low) != 0) continue;
      if (R.good(q.a, q.o, q.n)) return 1;
      if (a[j].pd != 0) {
        TT<U>::A3 u[4];
        int n = s.outcomes(a[j].a, a[j].b, a[j].c, a[j].pd, u), re = row(y);
        int k = (a[j].pd & s.B.rk) != 0 ? (re == KM ? 0 : re < KM + 4 ? 1 : 2) : (re < KM + 4 ? 0 : 1);
        if (k >= n) {
          why = "outcome";
          return -1;
        }
        q.A = u[k].a;
        q.O = u[k].b;
        q.N = u[k].c;
      } else {
        q.A = a[j].a;
        q.O = a[j].b;
        q.N = a[j].c;
      }
      c.push_back(q);
    }
    vector<XP> un;
    for (auto &q : c) {
      int k = known(q.A, q.O, q.N);
      if (k == 1) out.push_back(q);
      else if (k == 2) un.push_back(q);
    }
    if (out.empty()) {
      lost++;
      for (u64 L : {(u64)3000, (u64)60000, (u64)2000000}) {
        for (auto &q : un)
          if (prove(t, q.A, q.O, q.N, L) == 1) {
            out.push_back(q);
            break;
          }
        if (!out.empty()) break;
      }
    }
    if (out.empty()) {
      why = "no answer (" + to_string(z) + " of the model, " + to_string(c.size()) + " possible, " + to_string(un.size()) + " open)";
      return -1;
    }
    (void)all;
    return 0;
  }
  static u64 pk(K2 k) { return k.fp; }
  void run(const string &code, const char *file, size_t cap, double limit) {
    done = false;
    U A, O, N;
    if (!s.parse(code, A, O, N)) {
      printf("bad code\n");
      return;
    }
    vector<XP> q;
    Keep seen;
    {
      u64 c = 1;
      while (c < cap * 16) c <<= 1;
      seen.init(max<u64>(c, 1ULL << 28));
    }
    auto key = [&](const XP &e) { return hk(X.key(e.a, e.n), U(0)); };
    auto isnew = [&](const XP &e) {
      K2 k = key(e);
      if (seen.has(k)) return false;
      seen.add(k);
      return true;
    };
    q.push_back({A, O, N, A, O, N});
    isnew(q[0]);
    double t0 = now(), last = t0;
    mutex mx;
    int told = 0;
    for (size_t lo = 0; lo < q.size();) {
      size_t hi = min(q.size(), lo + 200000);
      bool wide = q.size() < cap;
      vector<vector<vector<XP>>> rs(hi - lo);
      atomic<size_t> ix{lo};
      vector<thread> ts;
      for (int k = 0; k < threads; k++)
        ts.emplace_back([&, k] {
          for (;;) {
            size_t i = ix.fetch_add(16);
            if (i >= hi) return;
            for (size_t j = i; j < min(hi, i + 16); j++) {
              const XP e = q[j];
              for (int x = 0; x < X.w; x++) {
                vector<XP> o;
                string why;
                int z = step(th[k], e, x, o, wide, why);
                if (z < 0) {
                  bad++;
                  lock_guard<mutex> l(mx);
                  if (told++ < 12) {
                    printf("%s, q in %d: exact ", why.c_str(), x);
                    show(e.a, e.o, e.n);
                    printf("  model ");
                    show(e.A, e.O, e.N);
                    printf("  steady in the model: %d\n", s.B.steadySet(e.A, e.O, e.N));
                    fflush(stdout);
                  }
                } else if (z == 0) rs[j - lo].push_back(o);
              }
            }
          }
        });
      for (auto &t : ts) t.join();
      for (auto &v : rs)
        for (auto &o : v) {
          if (wide) {
            for (auto &e : o)
              if (isnew(e)) q.push_back(e);
          } else {
            bool have = false;
            for (auto &e : o)
              if (seen.has(key(e))) have = true;
            if (!have && isnew(o[0])) q.push_back(o[0]);
          }
        }
      lo = hi;
      if (now() - last > 30) {
        last = now();
        printf("  %zu looked at, %zu known, %llu lost, %llu bad, %.0fs\n", lo, q.size(), (unsigned long long)lost, (unsigned long long)bad,
               now() - t0);
        fflush(stdout);
      }
      if (now() - t0 > limit) {
        printf("  stopped\n");
        return;
      }
    }
    printf("  exact positions: %zu, %llu lost and found again, %llu bad, %.0fs\n", q.size(), (unsigned long long)lost,
           (unsigned long long)bad, now() - t0);
    if (file && bad == 0) {
      FILE *f = fopen(file, "wb");
      for (auto &e : q) {
        K2 k = key(e);
        fwrite(&k, sizeof k, 1, f);
      }
      fclose(f);
      printf("  written to %s\n", file);
    }
    fflush(stdout);
  }
  void show(U a, U o, U n) {
    for (int c = 0; c < X.w; c++) {
      for (int i = 0; i <= X.K + 2; i++) {
        U b = U(1) << (c * X.S + i);
        putchar((a & b) != 0 ? ((n & b) != 0 ? 'P' : 'p') : (o & b) != 0 ? 'q' : (n & b) != 0 ? '*' : i >= X.K ? ' ' : '.');
        if (i == KM - 1 || i == KM + 3 || i == X.K - 1) putchar('|');
      }
      putchar(' ');
    }
  }
};
int main(int argc, char **argv) {
  if (argc < 8) {
    printf("two-ended W K T POSITION THREADS GB SECONDS\n");
    return 1;
  }
  auto number = [](const char *n, int &x) { x = (int)option(n, x); };
  number("PAIR", PAIR);
  number("STK", STK);
  number("LASTC", LASTC);
  number("FLK", FLK);
  number("WMK", WMK);
  number("FL", FL);
  number("TEMPO", TEMPO);
  number("LE", LE);
  number("FR", FR);
  number("INNER", INNER);
  number("PZ", PZ);
  number("STACK", STACK);
  number("TAIL", TAIL);
  if (TAIL) STACK = 0;
  number("MW", MW);
  number("MP", MP);
  number("HAS", HAS);
  number("SUBS", SUBS);
  number("INIT", INIT);
  number("SAMPLE", SAMPLE);
  learnOptions("2,1.5,4,1.5,10000");
  learnOptions(getenv("LP"));
  if (!getenv("PLAIN")) {
    string name = getenv("LEARN") ? getenv("LEARN") : beside("weights-two-ended.txt");
    FILE *f = fopen(name.c_str(), "r");
    for (int i = 0; i < NFE; i++)
      if (!f || fscanf(f, "%f", &LW[i]) != 1) {
        printf("bad weights in %s\n", name.c_str());
        return 1;
      }
    fclose(f);
    LEARN = 1;
  }
  int w = atoi(argv[1]), T = atoi(argv[3]), threads = atoi(argv[5]);
  KK = atoi(argv[2]);
  string code = argv[4];
  double seconds = atof(argv[7]);
  clusters = (u64)(atof(argv[6]) * 1e9 / 64);
  tt = bigTable(clusters);
  vc = (atomic<uint8_t> *)calloc(VCM + 1, 1);
  u64 cap = 1;
  while (cap < option("KEEP", 1) * (1ULL << 30)) cap <<= 1;
  KP.init(cap);
  TT<u128> s(w, T);
  if (code == "list") {
    s.list(getenv("FILE"), threads, (u64)(seconds * 1e6));
    return 0;
  }
  int r = s.run(code, threads, seconds);
  printf("%d columns, %d + %d exact rows, %s: %s\n", w, KK, T, code.c_str(), r == 1 ? "PROVED" : r == 0 ? "no" : "?");
  fflush(stdout);
  if (r == 1 && getenv("REPLAY")) {
    Walker W(s, threads);
    W.run(code, nullptr, (size_t)option("CAP", 3000000), option("REPLAY", 1e9));
  }
  return 0;
}
