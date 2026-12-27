// Boards with K + 2, K + 4, K + 6 or any such number of rows, all at once. The lowest K rows are exact. In a column that has got to row K, p answers on top, and only
// one thing is kept of it, in `next`:
//
//   row K:     an even number of cells is empty, and p has the top disc.
//   row K + 1: an odd number is empty, and p has the top disc.
//   row K + 2: the column is full, and q (the opponent) has the top disc.
//
// Above row K each disc of q is on one of p. So a line of q in which all discs are like that comes too late: p has the line right below it.
#pragma once
#include "../common/table.h"
namespace towers {
// What p wants. WIN=1: to win, with the rule that Connect4/TallWins.lean checks. WIN=0: not to lose, as in Connect4/TallChecker.lean. There the number of rows can also be
// K, and a column has only the first two states.
// Without a proof in Lean: WIN=0 CALM=1 is a sharper rule for not losing, and TOPW=1 also counts diagonal lines of p in the highest rows.
static int WIN = 1, CALM = 0, TOPW = 0;
static inline bool LEAN_DRAW() { return !WIN && !CALM; }
template <class U> struct Lowest {
  int w, K, S;
  U low = 0, bottom = 0, top = 0, rk = 0, colm, wide;
  Lowest(int w_, int K_) : w(w_), K(K_), S(K_ + 4) {
    for (int c = 0; c < w; c++) {
      int s = c * S;
      low |= ((U(1) << K) - 1) << s;
      bottom |= U(1) << s;
      top |= U(1) << (s + K - 1);
      rk |= U(1) << (s + K);
    }
    colm = (U(1) << K) - 1;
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
  inline U winning(U x) const { return ((x << 1) & (x << 2) & (x << 3)) | comp(S, x) | comp(S + 1, x) | comp(S - 1, x); }
  static inline bool through(int d, U n, U v) {
    n &= n >> d;
    n &= n >> (2 * d);
    if (n == 0) return false;
    v |= v >> d;
    return (n & (v | (v >> (2 * d)))) != 0;
  }
  inline U colOf(U b) const { return wide << (cz(b) / S * S); }
  // the cells above row K that q can get: never two of p's answers on each other, except where p made a move of its own (E on a disc of q in row K-1)
  inline U pot(U opp, U next) const {
    U qt = (opp & top) << 1, e = next & rk, od = ((next >> 1) | (next >> 2)) & rk, e1 = e & ~qt, e2 = e & qt;
    return e1 | (e1 << 2) | (e2 << 1) | (e2 << 2) | (od << 1);
  }
  // p's discs, with those above row K that are surely there: row K on a disc of q, and row K+2 too if the column is full
  inline U mineX(U mine, U opp, U next) const {
    U d = (next >> 2) & rk, t = (next | (next >> 1) | (next >> 2)) & rk;
    return mine | (((opp & top) << 1) & t) | (d << 2);
  }
  inline U unsup(U opp) const { return opp & ((opp << 1) | bottom); }
  inline U mirror(U x) const {
    U y = 0;
    for (int c = 0; c < w; c++) {
      y = (y << S) | (x & wide);
      x >>= S;
    }
    return y;
  }
  inline U key(U mine, U next) const {
    U k = mine | next, m = mirror(k);
    return k < m ? k : m;
  }
};
template <class U> struct Rules {
  const Lowest<U> &B;
  U all, stripe = 0;
  Rules(const Lowest<U> &b) : B(b) {
    all = cells((1u << B.w) - 1);
    for (int r = B.K + 1; r >= 0; r -= 2)
      for (int c = 0; c < B.w; c++) stripe |= U(1) << (c * B.S + r);
  }
  U cells(unsigned c) const {
    U r = 0;
    for (int x = 0; x < B.w; x++)
      if (c >> x & 1) r |= (((U(1) << (B.K + 3)) - 1) << (x * B.S));
    return r;
  }
  // what q may have above row K in the columns that have got there. On a disc of p in row K-1: rows K and K+2. On one of q there's one of p in row K, and then rows K+1 and K+2
  inline U above(U mine, U opp) const {
    U a = mine & B.top, b = opp & B.top;
    return (a << 1) | (a << 3) | (b << 2) | (b << 3);
  }
  inline bool cross(U n, U v) const { return B.through(B.S, n, v) || B.through(B.S + 1, n, v) || B.through(B.S - 1, n, v); }
  // q has no line, and won't get one above row K with a disc below that isn't on one of p. For draws the board can also end at row K.
  inline bool quiet(U mine, U opp) const {
    if (B.hit(1, opp)) return false;
    return LEAN_DRAW() ? !cross(opp | highs(mine, opp), B.unsup(opp)) : !cross(opp | above(mine, opp), opp & ~(mine << 1));
  }
  inline U highs(U mine, U opp) const {
    return ((B.top << 1) | (B.top << 2) | (B.top << 3)) ^ ((opp & B.top) << 1) ^ ((mine & B.top) << 2);
  }
  // Not to lose, as in Connect4/TallChecker.lean: q can get no line even with all empty cells of the lowest K rows
  bool safe(U mine, U opp, U next) const {
    U room = next & B.low;
    return (room & (opp << 1) & (opp << 2) & (opp << 3)) == 0 &&
           !cross((B.low ^ mine) | highs(0, opp), B.unsup(opp) | (room ^ (room & (mine << 1))));
  }
  // q's cells if p answers on top, up to where p completes a line
  U lows(U mine, U next) const {
    U W = B.winning(mine) & (B.low | B.rk), go = (B.low | B.rk) & ~(W >> 1), E = next & B.low, x = E;
    while ((x = (x & go) << 2) != 0) E |= x;
    return E;
  }
  // p answers on top and never has to move out of turn in the columns c
  bool steady(U mine, U opp, U next, U E, unsigned c) const {
    U A = cells(c), r1 = B.rk << 1, room = next & B.low;
    if (pcn(U(next & stripe & ~A)) & 1) return false;
    U L = E & A;
    if (((L | (next & A)) & r1) != 0) return false;
    if (!B.four(U(mine | (L << 1)) & B.low) && !B.hit(B.S, U((L | (next & A)) & B.rk)) && !(TOPW && atTop(mine, next, L, A))) return false;
    if ((room & (opp << 1) & (opp << 2) & (opp << 3)) != 0) return false;
    U F = (all ^ (mine | opp)) & ~((opp & B.top) << 1);
    U n0 = opp | E | above(mine, opp), v = (opp | room) & ~(mine << 1);
    if (cross(n0, v)) return false;
    unsigned N = 0, st = 0;
    for (int y = 0; y < B.w; y++)
      if (!(c >> y & 1) && ((next & stripe) >> (y * B.S) & B.wide) != 0) {
        N |= 1u << y;
        if ((((E | next) & r1) >> (y * B.S) & B.wide) == 0) st |= 1u << y;
      }
    return turns(N, st, n0, v, F);
  }
  bool turns(unsigned N, unsigned st, U n, U v, U F) const {
    for (unsigned a = N & ~st; a; a &= a - 1) {
      unsigned r = N & ~(1u << __builtin_ctz(a));
      bool ok = false;
      for (unsigned b = r; b && !ok; b &= b - 1) {
        int f = __builtin_ctz(b);
        U n2 = n | (F & cells(1u << f));
        if (!cross(n2, v) && turns(r & ~(1u << f), st, n2, v, F)) ok = true;
      }
      if (!ok) return false;
    }
    return true;
  }
  bool atTop(U mine, U next, U L, U A) const {
    const int S = B.S;
    U P1 = (L | (next & A)) & B.rk, P2 = (next >> 2) & B.rk, P3 = (L & B.rk) | (next & A & B.rk & ((mine & B.top) << 1));
    return (P1 & (P2 >> S) & (P3 >> (2 * S)) & (P2 >> (3 * S))) != 0 || (P2 & (P3 >> S) & (P2 >> (2 * S)) & (P1 >> (3 * S))) != 0 ||
           (P2 & (P2 >> S) & (P2 >> (2 * S)) & (P2 >> (3 * S))) != 0;
  }
  // Not to lose, a sharper rule than `safe`, and without a proof in Lean: p answers on top. When q fills a column, p moves in another one with an odd number of empty
  // cells, and only there q may get any cell from then on. If there's none left, the columns that are full by then don't count any more.
  bool calm(U mine, U opp, U next) const {
    U E = lows(mine, next), room = next & B.low, r1 = B.rk << 1;
    if ((room & (opp << 1) & (opp << 2) & (opp << 3)) != 0) return false;
    U F = (all ^ (mine | opp)) & ~((opp & B.top) << 1), n0 = opp | E | above(mine, opp), v = (opp | room) & ~(mine << 1);
    if (cross(n0, v)) return false;
    unsigned N = 0, st = 0;
    for (int y = 0; y < B.w; y++)
      if (((next & stripe) >> (y * B.S) & B.wide) != 0) {
        N |= 1u << y;
        if ((((E | next) & r1) >> (y * B.S) & B.wide) == 0) st |= 1u << y;
      }
    return drawn(N, st, n0, v, F, 0);
  }
  bool drawn(unsigned N, unsigned st, U n, U v, U F, unsigned full) const {
    for (unsigned a = N & ~st; a; a &= a - 1) {
      unsigned one = a & -a, r = N & ~one, f2 = full | one;
      bool ok = false;
      if (r == 0) ok = !cross(n | (F & ~cells(f2)), v);
      for (unsigned b = r; b && !ok; b &= b - 1) {
        int f = __builtin_ctz(b);
        U n2 = n | (F & cells(1u << f));
        if (!cross(n2, v) && drawn(r & ~(1u << f), st, n2, v, F, f2)) ok = true;
      }
      if (!ok) return false;
    }
    return true;
  }
  // the steady columns: all that q can't fill, or all but some of them. -1 if it doesn't work
  int steadySet(U mine, U opp, U next) const {
    U E = lows(mine, next);
    unsigned k = 0, odd = 0;
    for (int x = 0; x < B.w; x++) {
      if ((((E | next) & (B.rk << 1)) >> (x * B.S) & B.wide) == 0) k |= 1u << x;
      if (((next & stripe) >> (x * B.S) & B.wide) != 0) odd |= 1u << x;
    }
    if (__builtin_popcount(odd & ~k) % 2 == 0) {
      if (steady(mine, opp, next, E, k)) return k;
    } else
      for (int x = 0; x < B.w; x++)
        if ((k & odd) >> x & 1)
          if (steady(mine, opp, next, E, k & ~(1u << x))) return k & ~(1u << x);
    unsigned both = k & odd, fill = odd & ~k;
    int most = __builtin_popcount(fill);
    for (unsigned z = both; z; z = (z - 1) & both) {
      int n = __builtin_popcount(z);
      if (n < 2 || n > most || ((n + most) & 1)) continue;
      if (steady(mine, opp, next, E, k & ~z)) return k & ~z;
    }
    return -1;
  }
  // does answering on top settle it?
  inline bool good(U mine, U opp, U next) const {
    return WIN ? steadySet(mine, opp, next) >= 0 : CALM ? calm(mine, opp, next) : safe(mine, opp, next);
  }
};
} // namespace towers
