// Which positions does a strategy keep? Every position has needs: the moves of the opponent that it has to answer. A need has answers: the positions that p can go to.
// A choice is right if the first position is in it, and with each position one answer for each of its needs. The fewer positions the better.
//
// The local search takes a position out and covers what's missing with other answers, as cheaply as it can. If that's no more positions than before, it stays like that,
// and sometimes even if it's a few more: PT says how far uphill it goes in the beginning, and that gets less and less (simulated annealing).
#pragma once
#include "table.h"
static int TALK = 1;             // how much to print
static double PSEC = 10, PT = 3; // seconds for each local search, and how far uphill it goes
static int PMAX = 400;           // the most new positions for one need
struct Graph {
  u64 N = 0, M = 0; // positions and needs
  vector<u64> no;   // the needs of position x are no[x] to no[x+1]-1
  vector<u64> ao;   // the answers to need n are al[ao[n]] to al[ao[n+1]-1]
  vector<u32> al;
  vector<u64> ro;      // position x is an answer to the needs rv[ro[x]] to rv[ro[x+1]-1]
  vector<u32> rv, own; // need n belongs to position own[n]
};
// One thread. `sel` is the choice, and `cnt` says how many answers to a need are in it.
struct Choice {
  const Graph &G;
  const u64 &N, &M;
  const vector<u64> &no, &ao, &ro;
  const vector<u32> &al, &rv, &own;
  Choice(const Graph &g) : G(g), N(g.N), M(g.M), no(g.no), ao(g.ao), ro(g.ro), al(g.al), rv(g.rv), own(g.own) {}
  vector<uint8_t> sel, bst;
  vector<u16> cnt;
  u64 total = 0, rs = 1;
  vector<u32> lg, st;
  u32 ban = ~0u;
  int bud = 0;
  inline u64 rnd() {
    rs = mix(rs + 0x9E3779B97F4A7C15ULL);
    return rs;
  }
  inline void on(u32 x) {
    sel[x] = 1;
    total++;
    for (u64 i = ro[x]; i < ro[x + 1]; i++) cnt[rv[i]]++;
    lg.push_back(x << 1 | 1);
  }
  inline void off(u32 x) {
    sel[x] = 0;
    total--;
    for (u64 i = ro[x]; i < ro[x + 1]; i++) cnt[rv[i]]--;
    lg.push_back(x << 1);
  }
  inline bool needed(u32 x) const {
    if (x == 0) return true;
    for (u64 i = ro[x]; i < ro[x + 1]; i++) {
      u32 n = rv[i];
      if (cnt[n] == 1 && sel[own[n]]) return true;
    }
    return false;
  }
  // x is gone: so are the positions that only it needed
  void cascade(u32 x) {
    st.clear();
    st.push_back(x);
    while (!st.empty()) {
      u32 y = st.back();
      st.pop_back();
      for (u64 n = no[y]; n < no[y + 1]; n++)
        for (u64 i = ao[n]; i < ao[n + 1]; i++) {
          u32 z = al[i];
          if (sel[z] && !needed(z)) {
            off(z);
            st.push_back(z);
          }
        }
    }
  }
  // about how many new positions does y take?
  int est(u32 y, int lim) {
    if (sel[y]) return 0;
    if (y == ban || lim <= 1 || --bud < 0) return lim;
    int s = 1;
    for (u64 n = no[y]; n < no[y + 1] && s < lim; n++) {
      if (cnt[n] > 0) continue;
      int b = lim - s;
      for (u64 i = ao[n]; i < ao[n + 1] && b > 1; i++) b = min(b, est(al[i], b));
      s += b;
    }
    return min(s, lim);
  }
  bool cover(u32 n, int lim, u64 top) {
    if (cnt[n] > 0) return true;
    int b = lim, k = 0;
    u32 y = ~0u;
    for (u64 i = ao[n]; i < ao[n + 1]; i++) {
      int e = est(al[i], b + 1);
      if (e < b || (e == b && y != ~0u && rnd() % ++k == 0)) {
        if (e < b) k = 1;
        b = e;
        y = al[i];
      }
    }
    if (y == ~0u || total + 1 > top) return false;
    on(y);
    for (u64 m = no[y]; m < no[y + 1]; m++)
      if (!cover(m, lim, top)) return false;
    return true;
  }
  void undo(size_t to = 0) {
    while (lg.size() > to) {
      u32 v = lg.back();
      if (v & 1) off(v >> 1);
      else on(v >> 1);
      lg.pop_back();
      lg.pop_back();
    }
  }
  // take x out: 1 fewer positions, 0 as many or a few more (accepted), -1 no
  int move(u32 x, double T) {
    static thread_local vector<u32> un;
    un.clear();
    for (u64 i = ro[x]; i < ro[x + 1]; i++) {
      u32 n = rv[i];
      if (sel[own[n]] && cnt[n] == 1) {
        if (ao[n + 1] - ao[n] == 1) return -1;
        un.push_back(n);
      }
    }
    lg.clear();
    u64 t0 = total;
    off(x);
    cascade(x);
    ban = x;
    int R = (int)(t0 - total);
    int up = T > 0 ? (int)(-T * log(((rnd() >> 12) + 1) * (1.0 / (1ULL << 52)))) : 0;
    u64 top = t0 + up;
    bud = PMAX * 10;
    bool ok = true;
    for (size_t k = un.size(); k > 1; k--) swap(un[k - 1], un[rnd() % k]);
    for (u32 n : un) {
      if (cnt[n] > 0) continue;
      if (!cover(n, min<int>(PMAX, (int)(top - total) + 1), top + 8)) {
        ok = false;
        break;
      }
    }
    ban = ~0u;
    if (ok) {
      size_t e = lg.size();
      for (size_t j = 0; j < e; j++) {
        if (!(lg[j] & 1)) continue;
        u32 y = lg[j] >> 1;
        if (!sel[y]) continue;
        for (u64 i = ro[y]; i < ro[y + 1]; i++) {
          u32 n = rv[i];
          if (cnt[n] < 2 || !sel[own[n]]) continue;
          for (u64 q = ao[n]; q < ao[n + 1]; q++) {
            u32 z = al[q];
            if (z != y && sel[z] && !needed(z)) {
              off(z);
              cascade(z);
            }
          }
        }
      }
    }
    if (!ok || total > top) {
      undo();
      return -1;
    }
    (void)R;
    return total < t0 ? 1 : 0;
  }
  // secs: how long; T: how far uphill
  u64 run(double secs, double T0) {
    double t0 = now();
    u64 best = total;
    bst = sel;
    vector<u32> on_;
    u64 tries = 0, good = 0;
    bool stop = false;
    while (!stop) {
      on_.clear();
      for (u64 i = 1; i < N; i++)
        if (sel[i]) on_.push_back((u32)i);
      if (on_.empty()) break;
      for (size_t k = on_.size(); k > 1; k--) swap(on_[k - 1], on_[rnd() % k]);
      for (u32 x : on_) {
        if (!sel[x]) continue;
        double f = (now() - t0) / secs;
        if (f >= 1) {
          stop = true;
          break;
        }
        tries++;
        if (move(x, T0 * max(0.0, 1 - f * 1.15)) == 1) good++;
        if (total < best) { best = total; }
      }
      if (total <= best) {
        best = total;
        bst = sel;
      }
    }
    if (total > best) sel = bst;
    else bst = sel;
    (void)tries;
    (void)good;
    return best;
  }
};
// One choice for all threads: a move locks the needs that it touches. If another thread has one of them, the move is taken back.
struct SharedChoice {
  const Graph &G;
  const u64 N, M;
  const u64 *no, *ao, *ro;
  const u32 *al, *rv, *own;
  vector<uint8_t> sel, cnt, lk;
  atomic<long> total{0};
  atomic<u64> tries{0}, good{0}, clash{0};
  struct W {
    u64 rs = 1;
    vector<u32> lg, held, st, un;
    int delta = 0, bud = 0;
    u32 ban = ~0u;
    uint8_t me = 1;
    u64 a = 0, b = 0, c = 0;
  };
  SharedChoice(const Graph &g)
      : G(g), N(g.N), M(g.M), no(g.no.data()), ao(g.ao.data()), ro(g.ro.data()), al(g.al.data()), rv(g.rv.data()), own(g.own.data()) {}
  static inline uint8_t rd(const uint8_t &x) { return __atomic_load_n(&x, __ATOMIC_RELAXED); }
  static inline void wr(uint8_t &x, uint8_t v) { __atomic_store_n(&x, v, __ATOMIC_RELAXED); }
  static inline u64 rnd(W &w) {
    w.rs = mix(w.rs + 0x9E3779B97F4A7C15ULL);
    return w.rs;
  }
  inline bool lock(W &w, u32 n) {
    uint8_t y = __atomic_load_n(&lk[n], __ATOMIC_RELAXED);
    if (y == w.me) return true;
    if (y != 0 || !__atomic_compare_exchange_n(&lk[n], &y, w.me, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return false;
    w.held.push_back(n);
    return true;
  }
  inline void rel(W &w) {
    for (u32 n : w.held) __atomic_store_n(&lk[n], 0, __ATOMIC_RELEASE);
    w.held.clear();
  }
  // all needs that x has, and all that it answers
  inline bool grab(W &w, u32 x) {
    for (u64 i = ro[x]; i < ro[x + 1]; i++)
      if (!lock(w, rv[i])) return false;
    for (u64 n = no[x]; n < no[x + 1]; n++)
      if (!lock(w, (u32)n)) return false;
    return true;
  }
  inline void put(W &w, u32 x, bool v, bool log = true) {
    wr(sel[x], v);
    w.delta += v ? 1 : -1;
    for (u64 i = ro[x]; i < ro[x + 1]; i++) {
      auto &c = cnt[rv[i]];
      wr(c, rd(c) + (v ? 1 : -1));
    }
    if (log) w.lg.push_back(x << 1 | v);
  }
  inline bool needed(u32 x) const {
    if (x == 0) return true;
    for (u64 i = ro[x]; i < ro[x + 1]; i++) {
      u32 n = rv[i];
      if (rd(cnt[n]) == 1 && rd(sel[own[n]])) return true;
    }
    return false;
  }
  bool cascade(W &w, u32 x) {
    w.st.clear();
    w.st.push_back(x);
    while (!w.st.empty()) {
      u32 y = w.st.back();
      w.st.pop_back();
      for (u64 n = no[y]; n < no[y + 1]; n++)
        for (u64 i = ao[n]; i < ao[n + 1]; i++) {
          u32 z = al[i];
          if (!rd(sel[z]) || needed(z)) continue;
          if (!grab(w, z)) return false;
          if (!rd(sel[z]) || needed(z)) continue;
          put(w, z, 0);
          w.st.push_back(z);
        }
    }
    return true;
  }
  int est(W &w, u32 y, int lim) const {
    if (rd(sel[y])) return 0;
    if (y == w.ban || lim <= 1 || --w.bud < 0) return lim;
    int s = 1;
    for (u64 n = no[y]; n < no[y + 1] && s < lim; n++) {
      if (rd(cnt[n]) > 0) continue;
      int b = lim - s;
      for (u64 i = ao[n]; i < ao[n + 1] && b > 1; i++) b = min(b, est(w, al[i], b));
      s += b;
    }
    return min(s, lim);
  }
  bool cover(W &w, u32 n, int lim, int top) {
    if (!lock(w, n)) return false;
    if (rd(cnt[n]) > 0) return true;
    int b = lim, k = 0;
    u32 y = ~0u;
    for (u64 i = ao[n]; i < ao[n + 1]; i++) {
      int e = est(w, al[i], b + 1);
      if (e < b || (e == b && y != ~0u && rnd(w) % ++k == 0)) {
        if (e < b) k = 1;
        b = e;
        y = al[i];
      }
    }
    if (y == ~0u || w.delta + 1 > top || y == w.ban || !grab(w, y)) return false;
    put(w, y, 1);
    for (u64 m = no[y]; m < no[y + 1]; m++)
      if (!cover(w, (u32)m, lim, top)) return false;
    return true;
  }
  int move(W &w, u32 x, double T) {
    w.lg.clear();
    w.delta = 0;
    if (!grab(w, x)) {
      rel(w);
      w.c++;
      return -2;
    }
    if (!rd(sel[x])) {
      rel(w);
      return -1;
    }
    w.un.clear();
    for (u64 i = ro[x]; i < ro[x + 1]; i++) {
      u32 n = rv[i];
      if (rd(cnt[n]) == 1 && rd(sel[own[n]])) {
        if (ao[n + 1] - ao[n] == 1) {
          rel(w);
          return -1;
        }
        w.un.push_back(n);
      }
    }
    put(w, x, 0);
    bool ok = cascade(w, x);
    int up = T > 0 ? (int)(-T * log(((rnd(w) >> 12) + 1) * (1.0 / (1ULL << 52)))) : 0;
    if (ok) {
      w.ban = x;
      w.bud = PMAX * 10;
      for (size_t k = w.un.size(); k > 1; k--) swap(w.un[k - 1], w.un[rnd(w) % k]);
      for (u32 n : w.un) {
        if (rd(cnt[n]) > 0) continue;
        if (!cover(w, n, min<int>(PMAX, up - w.delta + 1), up + 8)) {
          ok = false;
          break;
        }
      }
      w.ban = ~0u;
    }
    if (ok) {
      size_t e = w.lg.size();
      for (size_t j = 0; j < e; j++) {
        if (!(w.lg[j] & 1)) continue;
        u32 y = w.lg[j] >> 1;
        if (!rd(sel[y])) continue;
        for (u64 i = ro[y]; i < ro[y + 1]; i++) {
          u32 n = rv[i];
          if (rd(cnt[n]) < 2 || !rd(sel[own[n]])) continue;
          for (u64 q = ao[n]; q < ao[n + 1]; q++) {
            u32 z = al[q];
            if (z == y || !rd(sel[z]) || needed(z) || !grab(w, z)) continue;
            if (!rd(sel[z]) || needed(z)) continue;
            put(w, z, 0);
            cascade(w, z);
          }
        }
      }
    }
    if (!ok || w.delta > up) {
      for (size_t j = w.lg.size(); j-- > 0;) put(w, w.lg[j] >> 1, !(w.lg[j] & 1), false);
      rel(w);
      return -1;
    }
    int d = w.delta;
    rel(w);
    if (d) total.fetch_add(d, memory_order_relaxed);
    return d < 0 ? 1 : 0;
  }
  template <class P> void run(P par, double secs, double T0, u64 seed) {
    double t0 = now();
    vector<W> ws(PL.T);
    for (int k = 0; k < PL.T; k++) {
      ws[k].rs = mix(seed + k * 7919 + 3);
      ws[k].me = (uint8_t)(k % 255 + 1);
    }
    int pass = 0;
    while (now() - t0 < secs) {
      size_t bl = (N + 65535) / 65536;
      vector<vector<u32>> pt(bl);
      par(bl, [&](size_t c, int) {
        for (u64 x = max<u64>(1, c * 65536); x < min<u64>(N, (c + 1) * 65536); x++)
          if (sel[x]) pt[c].push_back((u32)x);
      });
      size_t n = 0;
      vector<size_t> of(bl);
      for (size_t c = 0; c < bl; c++) {
        of[c] = n;
        n += pt[c].size();
      }
      if (!n) break;
      vector<u32> l(n);
      par(bl, [&](size_t c, int) { copy(pt[c].begin(), pt[c].end(), l.begin() + of[c]); });
      u64 st = n / 2 + mix(seed + pass) % (n / 2 + 1);
      auto g = [](u64 a, u64 b) {
        while (b) {
          u64 t = a % b;
          a = b;
          b = t;
        }
        return a;
      };
      while (g(st, n) != 1) st++;
      par((n + 31) / 32, [&](size_t c, int k) {
        W &w = ws[k];
        for (size_t i = c * 32; i < min(n, (c + 1) * 32); i++) {
          u32 x = l[(size_t)((u128)i * st % n)];
          if (!rd(sel[x])) continue;
          double f = (now() - t0) / secs;
          if (f >= 1) return;
          w.a++;
          if (move(w, x, T0 * max(0.0, 1 - f * 1.15)) == 1) w.b++;
        }
      });
      pass++;
    }
    for (auto &w : ws) {
      tries += w.a;
      good += w.b;
      clash += w.c;
    }
    if (TALK > 1)
      printf("    all threads together: %d passes, %.1fM tries, %.2fM better, %.2f%% clashes\n", pass, tries * 1e-6, good * 1e-6,
             100.0 * clash / max<u64>(1, tries));
  }
  // is everything answered?
  u64 gaps() const {
    u64 bad = 0;
    for (u64 n = 0; n < M; n++) {
      if (!sel[own[n]]) continue;
      int c = 0;
      for (u64 i = ao[n]; i < ao[n + 1]; i++) c += sel[al[i]];
      bad += c == 0 || c != cnt[n];
    }
    return bad;
  }
};
