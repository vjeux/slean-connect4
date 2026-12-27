// A board and the rules that don't need groups: answering on top, pairs, switching, blocking and steady columns (see "How it works" in the README of the repository).
// They say yes only if the checker in Connect4/Checker.lean does. p is the player whose strategy we look for, with the discs `mine`; `next` has the lowest empty
// cell of each column, and it's the opponent's turn.
//
// There are no spare bits: a set of cells is one word (w*h <= 64) or two, and column c has the bits c*h to c*h+h-1. Candidates for the rules are tested side by side (AVX-512).
#pragma once
#include "../common/table.h"
typedef u64 v8 __attribute__((vector_size(64)));
typedef u64 v4 __attribute__((vector_size(32)));
static inline unsigned nz(v8 x) { return _mm512_test_epi64_mask((__m512i)x, (__m512i)x); }
static inline unsigned nz(v4 x) { return _mm256_test_epi64_mask((__m256i)x, (__m256i)x); }
template <class V> struct W2 {
  V a, b;
};
template <class V> static inline W2<V> operator&(W2<V> x, W2<V> y) { return {x.a & y.a, x.b & y.b}; }
template <class V> static inline W2<V> operator|(W2<V> x, W2<V> y) { return {x.a | y.a, x.b | y.b}; }
template <class V> static inline W2<V> operator~(W2<V> x) { return {~x.a, ~x.b}; }
template <class V> static inline W2<V> operator&(W2<V> x, u128 y) { return {x.a & (u64)y, x.b & (u64)(y >> 64)}; }
template <class V> static inline W2<V> operator|(W2<V> x, u128 y) { return {x.a | (u64)y, x.b | (u64)(y >> 64)}; }
template <class V> static inline W2<V> operator>>(W2<V> x, int d) { return {(x.a >> d) | (x.b << (64 - d)), x.b >> d}; }
template <class V> static inline W2<V> operator<<(W2<V> x, int d) { return {x.a << d, (x.b << d) | (x.a >> (64 - d))}; }
template <class V> static inline unsigned nz(W2<V> x) { return nz(x.a | x.b); }
template <class U> struct VT;
template <> struct VT<u64> {
  typedef v8 V8;
  typedef v4 V4;
};
template <> struct VT<u128> {
  typedef W2<v8> V8;
  typedef W2<v4> V4;
};
template <class U> struct Arr;
template <> struct Arr<u64> {
  alignas(64) u64 x[304];
  inline void set(int i, u64 v) { x[i] = v; }
  inline u64 get(int i) const { return x[i]; }
  inline void load(int b, v8 &v) const { memcpy(&v, x + b, 64); }
  inline void load(int b, v4 &v) const { memcpy(&v, x + b, 32); }
};
template <> struct Arr<u128> {
  alignas(64) u64 x[304], y[304];
  inline void set(int i, u128 v) {
    x[i] = (u64)v;
    y[i] = (u64)(v >> 64);
  }
  inline u128 get(int i) const { return (u128)y[i] << 64 | x[i]; }
  template <class V> inline void load(int b, W2<V> &v) const {
    memcpy(&v.a, x + b, sizeof(V));
    memcpy(&v.b, y + b, sizeof(V));
  }
};
template <class U> struct Cg {
  int w, h;
  U board = 0, bottom = 0, top = 0, low = 0, nb = 0, colm;
  int D[4];
  U S[4] = {0, 0, 0, 0}, M[4][4] = {}, bel[128] = {};
  uint8_t mir[64] = {}, co[128] = {};
  int its;
  typedef typename VT<U>::V8 V8;
  typedef typename VT<U>::V4 V4;
  Cg(int w_, int h_) : w(w_), h(h_) {
    colm = (U(1) << h) - 1;
    D[0] = 1;
    D[1] = h;
    D[2] = h + 1;
    D[3] = h - 1;
    its = (h - 1) / 2;
    for (int c = 0; c < w; c++)
      for (int r = 0; r < h; r++) {
        int i = c * h + r;
        board |= U(1) << i;
        if (r == 0) bottom |= U(1) << i;
        if (r == h - 1) top |= U(1) << i;
        if (r < h - 2) low |= U(1) << i;
        bel[i] = ((U(1) << r) - 1) << (c * h);
        if (w * h <= 64) mir[i] = (w - 1 - c) * h + r;
        co[i] = c;
        auto L = [&](int k) {
          S[k] |= U(1) << i;
          for (int p = 0; p < 4; p++) M[k][p] |= U(1) << (i + p * D[k]);
        };
        if (r + 3 < h) L(0);
        if (c + 3 < w) {
          L(1);
          if (r + 3 < h) L(2);
          if (r >= 3) L(3);
        }
      }
    nb = board & ~bottom;
  }
  template <class V> static inline V run(V x, int d) {
    V y = x & (x >> d);
    return y & (y >> (2 * d));
  }
  template <class V> inline V fours(V x) const {
    return (run(x, 1) & S[0]) | (run(x, D[1]) & S[1]) | (run(x, D[2]) & S[2]) | (run(x, D[3]) & S[3]);
  }
  inline bool four(U x) const { return fours(x) != 0; }
  template <class V> static inline V two(V t, int d) {
    V a = t >> d, b = t >> (2 * d), c = t >> (3 * d);
    return (t & (a | b | c)) | (a & (b | c)) | (b & c);
  }
  template <class V> static inline V touch(V t, int d) {
    V y = t | (t >> d);
    return y | (y >> (2 * d));
  }
  inline U winning(U x) const {
    U r = (x << 1) & (x << 2) & (x << 3) & M[0][3];
    for (int k = 1; k < 4; k++) {
      int d = D[k];
      U a = x >> d, b = x >> (2 * d), c = x >> (3 * d), e = x << d, f = x << (2 * d), g = x << (3 * d);
      r |= (a & b & c & M[k][0]) | (e & a & b & M[k][1]) | (f & e & a & M[k][2]) | (g & f & e & M[k][3]);
    }
    return r;
  }
  inline U lowers(U go, U x) const {
    U l = x;
    for (int i = 0; i < its; i++) {
      x = (x & go) << 2;
      l |= x;
    }
    return l;
  }
  inline U up(U next, U m) const { return (next ^ m) | ((m << 1) & nb); }
  inline U mirror(U x) const {
    if constexpr (sizeof(U) == 8)
      return _cvtmask64_u64(_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(x), _mm512_loadu_si512(mir))) & board;
    else {
      U y = 0;
      for (int c = 0; c < w; c++) {
        y = (y << h) | (x & colm);
        x >>= h;
      }
      return y;
    }
  }
  inline U replies(U opp, U next) const {
    U th = winning(opp), must = th & next;
    U t = must == 0 ? next : (must & (must - 1)) != 0 ? U(0) : must;
    return t & ~((th & ~bottom) >> 1);
  }
  static inline U lo1(U x) { return x & (~x + 1); }
  struct PS {
    int n;
    U A[24];
    int px[12], py[12], np;
    U L[48];
    int nl;
    int budget;
  };
  // choose pairs so that each line in s.L has both cells of one
  static bool cover(PS &s, unsigned used, int np) {
    if (--s.budget < 0) return false;
    for (int l = 0; l < s.nl; l++) {
      U q = s.L[l];
      bool c = false;
      for (int k = 0; k < np && !c; k++)
        if (((s.A[s.px[k]] | s.A[s.py[k]]) & ~q) == 0) c = true;
      if (c) continue;
      for (int a = 0; a < s.n; a++) {
        if ((used >> a & 1) || (s.A[a] & q) == 0) continue;
        for (int b = a + 1; b < s.n; b++) {
          if ((used >> b & 1) || (s.A[b] & q) == 0) continue;
          s.px[np] = a;
          s.py[np] = b;
          if (cover(s, used | 1u << a | 1u << b, np + 1)) return true;
        }
      }
      return false;
    }
    s.np = np;
    return true;
  }
  inline U under(U q) const {
    U b = 0;
    while (q != 0) {
      int j = cz(q);
      q &= q - 1;
      b |= bel[j];
    }
    return b;
  }
  // the line q comes too late: when it could be completed, p has one already
  inline bool late(U q, U mine, U opp, U l) const {
    if ((q & ~opp) == 0) return false;
    return four(mine | ((l & under(q)) << 1));
  }
  static inline U lineAt(U b, int d) {
    U q = b | (b << d);
    return q | (q << (2 * d));
  }
  bool harmless(U t, U mine, U opp, U l, bool can) const {
    if ((run(t, 1) & S[0]) != 0) return false;
    U a[4];
    int n = 0;
    U any = 0;
    for (int k = 1; k < 4; k++) {
      a[k] = run(t, D[k]) & S[k];
      any |= a[k];
      n += pcn(a[k]);
    }
    if (any == 0) return true;
    if (!can || n > 48) return false;
    for (int k = 1; k < 4; k++)
      for (U x = a[k]; x != 0; x &= x - 1)
        if (!late(lineAt(lo1(x), D[k]), mine, opp, l)) return false;
    return true;
  }
  // not to lose: does every line the opponent could still get have both cells of a pair?
  bool pairsOnly(U t, U next) const {
    if ((run(t, 1) & S[0]) != 0) return false;
    U a[4];
    int n = 0;
    for (int k = 1; k < 4; k++) {
      a[k] = run(t, D[k]) & S[k];
      if ((a[k] & ~two(next, D[k])) != 0) return false;
      n += pcn(a[k]);
    }
    if (n > 48) return false;
    PS s;
    s.nl = 0;
    for (int k = 1; k < 4; k++)
      for (U x = a[k]; x != 0; x &= x - 1) s.L[s.nl++] = lineAt(lo1(x), D[k]);
    s.n = 0;
    for (U x = next; x != 0; x &= x - 1) s.A[s.n++] = lo1(x);
    s.budget = 400;
    return cover(s, 0, 0);
  }
  // `l`: what the opponent gets by answering on top. The next cells A are paired up, two by two.
  bool paired(bool win, U mine, U opp, U l, const U *A, int n) const {
    PS s;
    s.n = n;
    U all = opp | l;
    for (int i = 0; i < n; i++) {
      s.A[i] = A[i];
      all |= A[i];
    }
    U as = all & ~(opp | l);
    if ((run(all, 1) & S[0]) != 0) return false;
    U a[4];
    int nl = 0;
    for (int k = 1; k < 4; k++) {
      a[k] = run(all, D[k]) & S[k];
      nl += pcn(a[k]);
    }
    if (nl > 48) return false;
    s.nl = 0;
    for (int k = 1; k < 4; k++)
      for (U x = a[k]; x != 0; x &= x - 1) {
        U q = lineAt(lo1(x), D[k]);
        if (late(q, mine, opp, l)) continue;
        if (pcn(U(q & as)) < 2) return false;
        s.L[s.nl++] = q;
      }
    U ours = mine | (l << 1);
    s.budget = 400;
    if (!win || four(ours)) return cover(s, 0, 0);
    unsigned wi = 0;
    for (int i = 0; i < n; i++)
      if (four(ours | A[i])) wi |= 1u << i;
    if (__builtin_popcount(wi) < 2) return false;
    for (int i = 0; i < n; i++)
      if (wi >> i & 1)
        for (int j = i + 1; j < n; j++)
          if (wi >> j & 1) {
            s.px[0] = i;
            s.py[0] = j;
            if (cover(s, 1u << i | 1u << j, 1)) return true;
          }
    return false;
  }
  // the same with two columns that switch: Ei and Ej are the opponent's cells there until then, and Oi and Oj from then on
  bool flipped(bool win, U mine, U opp, U l, const U *A, int n, U Ei, U Ej) const {
    U Oi = (Ei << 1) & nb, Oj = (Ej << 1) & nb;
    PS s;
    s.n = n;
    U as = 0;
    for (int i = 0; i < n; i++) {
      s.A[i] = A[i];
      as |= A[i];
    }
    U all = opp | l | Ei | Ej | as;
    if ((run(all, 1) & S[0]) != 0) return false;
    all |= Oi | Oj;
    s.nl = 0;
    for (int k = 1; k < 4; k++)
      for (U x = run(all, D[k]) & S[k]; x != 0; x &= x - 1) {
        U q = lineAt(lo1(x), D[k]);
        bool qi = (q & Oi) != 0, qj = (q & Oj) != 0;
        if (qi && qj) continue;
        if ((q & ~opp) != 0) {
          U lo = l;
          if (!qi) lo |= Ei;
          if (!qj) lo |= Ej;
          U got = (lo & under(q)) << 1;
          if (qj) got |= Oi;
          if (qi) got |= Oj;
          if (four(mine | got)) continue;
        }
        if (pcn(U(q & as)) < 2 || s.nl >= 48) return false;
        s.L[s.nl++] = q;
      }
    s.budget = 400;
    if (!cover(s, 0, 0)) return false;
    if (!win) return true;
    U base = mine | (l << 1);
    if (four(base)) return true;
    for (int z = 0; z < 2; z++) {
      U a = z ? Oj : Oi, E = z ? Ei : Ej, O = z ? Oi : Oj;
      for (U x = E; x != 0; x &= x - 1) {
        U b = lo1(x);
        if (!four(base | a | (O & (b - 1)) | (E & ~(b - 1)))) return false;
      }
    }
    return true;
  }
  template <class V> unsigned pcan(bool win, U mine, U opp, const Arr<U> &pl, const Arr<U> &pa, int at) const {
    V l, A;
    pl.load(at, l);
    pa.load(at, A);
    V all = l | A | opp, ours = (l << 1) | mine;
    unsigned ok = ~nz(run(all, 1) & S[0]), f0 = nz(fours(ours));
    if (win) ok &= f0 | nz(fours(ours | A));
    V bad = (run(all, D[1]) & S[1] & ~two(A, D[1])) | (run(all, D[2]) & S[2] & ~two(A, D[2])) | (run(all, D[3]) & S[3] & ~two(A, D[3]));
    return ok & (~nz(bad) | f0);
  }
  template <class V>
  unsigned fcan(bool win, U mine, U opp, const Arr<U> &pl, const Arr<U> &pa, const Arr<U> &pi, const Arr<U> &pj, int at) const {
    V l, A, Ei, Ej;
    pl.load(at, l);
    pa.load(at, A);
    pi.load(at, Ei);
    pj.load(at, Ej);
    V Oi = (Ei << 1) & nb, Oj = (Ej << 1) & nb, all = l | A | Ei | Ej | opp, base = (l << 1) | mine;
    unsigned ok = ~nz(run(all, 1) & S[0]);
    all = all | Oi | Oj;
    if (win) { ok &= nz(fours(base)) | (nz(fours(base | Oi | Ej)) & nz(fours(base | Oj | Ei))); }
    unsigned bad = 0;
    for (int k = 1; k < 4; k++) bad |= nz(run(all, D[k]) & S[k] & ~two(A, D[k]) & ~(touch(Oi, D[k]) & touch(Oj, D[k])));
    return ok & (~bad | nz(fours(base | Oi | Oj)));
  }
  // p can't lose any more. It answers on top; if that's impossible, it moves elsewhere. In the columns `A` it never has to move out of turn: that's one
  // column with an odd number of free cells if the number of all free cells is odd, or else all columns with an even number. So the opponent gets every second
  // cell there, and anything in the other columns. A line of the opponent has to go through a loose cell: one that isn't on a disc of p.
  bool safeWith(U mine, U opp, U next, U fr, U E, U A) const {
    U n = opp | (E & A) | (fr & ~A), v = (opp | next) & ~((mine << 1) & nb);
    U r[4];
    int m = 0;
    for (int k = 1; k < 4; k++) {
      r[k] = run(n, D[k]) & S[k];
      if (r[k] != 0) {
        r[k] &= touch(v, D[k]);
        m += pcn(r[k]);
      }
    }
    return m == 0;
  }
  // -2: no; -1: with all columns that the opponent can't fill (an even number of free cells, or p completes a line there first); -10-c: with all of them but c; else only in column c
  int safeA(U mine, U opp, U next) const {
    if ((next & (opp << 1) & (opp << 2) & (opp << 3) & M[0][3]) != 0) return -2;
    U fr = board & ~(mine | opp), E = lowers(U(low & ~(winning(mine) >> 1)), next);
    U keep = 0;
    int odd = 0, out = 0;
    unsigned od = 0;
    for (int c = 0; c < w; c++) {
      U cw = colm << (c * h);
      int o = pcn(U(fr & cw)) & 1;
      odd += o;
      if ((E & cw & top) != 0) out += o;
      else {
        keep |= cw;
        if (o) od |= 1u << c;
      }
    }
    if (!(out & 1)) {
      if (safeWith(mine, opp, next, fr, E, keep)) return -1;
    } else
      for (; od; od &= od - 1) {
        int c = __builtin_ctz(od);
        if (safeWith(mine, opp, next, fr, E, keep & ~(colm << (c * h)))) return -10 - c;
      }
    if (!safeWith(mine, opp, next, fr, E, board)) return -2;
    for (int c = 0; c < w; c++) {
      U cw = colm << (c * h);
      if ((odd - (pcn(U(fr & cw)) & 1)) & 1) continue;
      if ((fr & cw) == 0 && c) continue;
      if (safeWith(mine, opp, next, fr, E, cw)) return c;
    }
    return -2;
  }
  // Waiting. In the columns A p always answers on top: the opponent can't fill them, because the number of free cells is even or p completes a line there first.
  // The free cells of all other columns are an even number, so p never has to move out of turn in A. p needs a line from what it gets in A.
  // -2: no; -1: A has all columns that can't be filled; -10-c: all of them but c; c: only the column c
  int waitA(U mine, U opp, U next) const {
    if ((next & (opp << 1) & (opp << 2) & (opp << 3) & M[0][3]) != 0) return -2;
    U fr = board & ~(mine | opp), E = lowers(low & ~(winning(mine) >> 1), next);
    if (!four(mine | ((E << 1) & nb))) return -2;
    U keep = 0;
    int odd = 0, out = 0;
    unsigned od = 0, all = 0;
    for (int c = 0; c < w; c++) {
      U cw = colm << (c * h);
      if ((fr & cw) == 0) continue;
      int o = pcn(U(fr & cw)) & 1;
      odd += o;
      all |= (unsigned)o << c;
      if ((E & cw & top) != 0) out += o;
      else {
        keep |= cw;
        if (o) od |= 1u << c;
      }
    }
    auto line = [&](U A) { return four(mine | (((E & A) << 1) & nb)); };
    if (!(out & 1)) {
      if (line(keep) && safeWith(mine, opp, next, fr, E, keep)) return -1;
    } else
      for (; od; od &= od - 1) {
        int c = __builtin_ctz(od);
        U A = keep & ~(colm << (c * h));
        if (line(A) && safeWith(mine, opp, next, fr, E, A)) return -10 - c;
      }
    if (odd & 1)
      for (; all; all &= all - 1) {
        int c = __builtin_ctz(all);
        U cw = colm << (c * h);
        if ((E & cw & top) != 0) continue;
        if (line(cw) && safeWith(mine, opp, next, fr, E, cw)) return c;
      }
    return -2;
  }
  // Can p answer on top from here on, with pairs or a switch where a column has an odd number of empty cells?
  bool settled(bool win, U mine, U opp, U next) const {
    if (!win) {
      U t = board & ~mine;
      if (!four(t)) return true;
      if (pairsOnly(t, next)) return true;
    }
    U go = low & ~(winning(mine) >> 1), E = lowers(go, next), odd = E & top;
    if (odd == 0) {
      bool f = four(mine | (E << 1));
      if ((f || !win) && harmless(opp | E, mine, opp, E, f)) return true;
    }
    U O = lowers(go, (next << 1) & nb);
    U mc = (odd >> (h - 1)) * colm, bo = ((O & top) >> (h - 1)) * colm;
    U mA = next & mc, yA = next & ~mc & ~bo;
    U l0 = E & ~mc, mO = O & mc;
    int nu = pcn(mA), ny = pcn(yA);
    if (nu == 0 && ny < 2) return false;
    if ((nu & 1) && ny == 0) return false;
    U Q[24], UE[24], UO[24], Y[24], YE[24], YO[24];
    {
      int i = 0;
      for (U x = mA; x != 0; x &= x - 1) {
        int j = cz(x);
        U c = colm << (co[j] * h);
        Q[i] = lo1(x);
        UE[i] = E & c;
        UO[i] = O & c;
        i++;
      }
      i = 0;
      for (U x = yA; x != 0; x &= x - 1) {
        int j = cz(x);
        U c = colm << (co[j] * h);
        Y[i] = lo1(x);
        YE[i] = E & c;
        YO[i] = O & c;
        i++;
      }
    }
    static thread_local Arr<U> cl, ca, ci, cj;
    uint8_t a1[304], a2[304], a3[304];
    int n = 0;
    const uint8_t NO = 255;
    U lp = l0 | mO;
    if (nu & 1) {
      for (int i = 0; i < ny; i++) {
        cl.set(n, lp ^ YE[i] ^ YO[i]);
        ca.set(n, mA | Y[i]);
        a1[n] = i;
        a2[n] = NO;
        n++;
      }
    } else {
      if (nu) {
        cl.set(n, lp);
        ca.set(n, mA);
        a1[n] = a2[n] = NO;
        n++;
      }
      if (nu <= 2)
        for (int i = 0; i < ny; i++)
          for (int j = i + 1; j < ny; j++) {
            cl.set(n, lp ^ YE[i] ^ YO[i] ^ YE[j] ^ YO[j]);
            ca.set(n, mA | Y[i] | Y[j]);
            a1[n] = i;
            a2[n] = j;
            n++;
          }
    }
    for (int b = 0; b < n;) {
      int left = n - b;
      unsigned k;
      int st;
      if (left <= 4) {
        st = 4;
        k = pcan<V4>(win, mine, opp, cl, ca, b);
      } else {
        st = 8;
        k = pcan<V8>(win, mine, opp, cl, ca, b);
      }
      k &= (1u << min(left, st)) - 1;
      for (; k; k &= k - 1) {
        int i = b + __builtin_ctz(k);
        U A[24];
        int m = nu;
        for (int q = 0; q < nu; q++) A[q] = Q[q];
        if (a1[i] != NO) A[m++] = Y[a1[i]];
        if (a2[i] != NO) A[m++] = Y[a2[i]];
        if (paired(win, mine, opp, cl.get(i), A, m)) return true;
      }
      b += st;
    }
    if (nu < 2 || nu > 5) return false;
    n = 0;
    for (int i = 0; i < nu; i++)
      for (int j = i + 1; j < nu; j++) {
        U l = l0 | (mO & ~UO[i] & ~UO[j]), a = mA & ~Q[i] & ~Q[j];
        if (!(nu & 1)) {
          cl.set(n, l);
          ca.set(n, a);
          ci.set(n, UE[i]);
          cj.set(n, UE[j]);
          a1[n] = i;
          a2[n] = j;
          a3[n] = NO;
          n++;
        } else
          for (int y = 0; y < ny; y++) {
            cl.set(n, (l & ~YE[y]) | YO[y]);
            ca.set(n, a | Y[y]);
            ci.set(n, UE[i]);
            cj.set(n, UE[j]);
            a1[n] = i;
            a2[n] = j;
            a3[n] = y;
            n++;
          }
      }
    for (int b = 0; b < n;) {
      int left = n - b;
      unsigned k;
      int st;
      if (left <= 4) {
        st = 4;
        k = fcan<V4>(win, mine, opp, cl, ca, ci, cj, b);
      } else {
        st = 8;
        k = fcan<V8>(win, mine, opp, cl, ca, ci, cj, b);
      }
      k &= (1u << min(left, st)) - 1;
      for (; k; k &= k - 1) {
        int i = b + __builtin_ctz(k);
        U A[24];
        int m = 0;
        for (int q = 0; q < nu; q++)
          if (q != a1[i] && q != a2[i]) A[m++] = Q[q];
        if (a3[i] != NO) A[m++] = Y[a3[i]];
        if (flipped(win, mine, opp, cl.get(i), A, m, ci.get(i), cj.get(i))) return true;
      }
      b += st;
    }
    return false;
  }
};
