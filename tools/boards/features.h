// What a position looks like, in numbers. p has moved, and the opponent is next. The weights (weights-wins.txt, weights-draws.txt) turn them into the odds that p
// reaches the goal, and those into the first guess for the two numbers of a new position.
#pragma once
#include "cells.h"
static const int NF = 44;
static float LW[NF];
static int LEARN = 0;
template <class U> static inline void features(const Cg<U> &B, U mine, U opp, U next, float *f) {
  U wp = B.winning(mine) & ~opp & ~mine, wo = B.winning(opp) & ~opp & ~mine;
  U go = B.low & ~(wp >> 1), E = B.lowers(go, next), T = (E << 1) & B.nb;
  U a = opp | E, m = mine | T, em = B.board & ~(mine | opp);
  int i = 0;
  f[i++] = 1;
  int ne = pcn(em);
  f[i++] = ne * 0.05f;
  f[i++] = pcn(U(E & B.top));
  f[i++] = pcn(next);
  f[i++] = min(pcn(U(wp & T)), 6);
  f[i++] = min(pcn(U(wp & E)), 6);
  f[i++] = min(pcn(U(wo & E)), 6);
  f[i++] = min(pcn(U(wo & T)), 6);
  f[i++] = min(pcn(U(wp & em & ~T & ~E)), 6);
  f[i++] = min(pcn(U(wo & em & ~T & ~E)), 6);
  bool own = false;
  for (int k = 1; k < 4; k++) {
    int d = B.D[k];
    int c = pcn(U(B.run(m, d) & B.S[k]));
    own |= c > 0;
    f[i++] = min(c, 8);
  }
  f[i++] = own;
  int bad = 0;
  for (int k = 1; k < 4; k++) {
    int d = B.D[k];
    int c = pcn(U(B.run(a, d) & B.S[k]));
    bad += c;
    f[i++] = min(c, 8);
  }
  f[i++] = bad == 0;
  f[i++] = own && bad == 0;
  U np = B.board & ~opp, no = B.board & ~mine;
  for (int k = 0; k < 4; k++) {
    int d = B.D[k];
    U op = B.run(np, d) & B.S[k], oo = B.run(no, d) & B.S[k];
    f[i++] = pcn(op) * 0.1f;
    f[i++] = pcn(U(op & B.two(mine, d))) * 0.3f;
    f[i++] = pcn(oo) * 0.1f;
    f[i++] = pcn(U(oo & B.two(opp, d))) * 0.3f;
  }
  // the lowest threat of each player on the rows they get by answering on top
  U gp = wp & T, qo = wo & E;
  int lp = 99, lo = 99;
  for (U x = gp; x != 0; x &= x - 1) lp = min(lp, cz(x) % B.h);
  for (U x = qo; x != 0; x &= x - 1) lo = min(lo, cz(x) % B.h);
  f[i++] = lp == 99 ? 1 : lp * 0.1f;
  f[i++] = lo == 99 ? 1 : lo * 0.1f;
  f[i++] = lp < lo;
  f[i++] = lo < lp;
  int c = (wp & next) != 0 ? 1 : max(1, pcn(U(next & ~((wp & ~B.bottom) >> 1))));
  f[i++] = c;
  U mid = 0;
  for (int z = B.w / 2 - 1; z <= (B.w) / 2; z++) mid |= U(B.colm) << (z * B.h);
  f[i++] = (pcn(U(mine & mid)) - pcn(U(opp & mid))) * 0.3f;
  while (i < NF) f[i++] = 0;
}
template <class U> static inline float score(const Cg<U> &B, U mine, U opp, U next) {
  alignas(64) float f[NF];
  features(B, mine, opp, next, f);
  float s = 0;
  for (int i = 0; i < NF; i++) s += f[i] * LW[i];
  return s;
}
static bool loadLearned(const char *name) {
  FILE *f = fopen(name, "r");
  if (!f) return false;
  for (int i = 0; i < NF; i++)
    if (fscanf(f, "%f", &LW[i]) != 1) return false;
  fclose(f);
  return true;
}
