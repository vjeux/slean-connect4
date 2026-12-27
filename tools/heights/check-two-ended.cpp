// An experiment, like two-ended.cpp: is every win of that model a win on the real boards? Random positions of the model with few empty cells on narrow boards, put on
// real boards with 4 and 6 rows in the middle, against an exact solver.
//
//   check-two-ended W K T POSITIONS SEED THREADS EMPTY
//
// It's needed, but it isn't enough: it didn't notice that a version of the model left out a cell of the opponent in the last exact row. REPLAY in two-ended.cpp did.
#define main lmain
#include "two-ended.cpp"
#undef main
typedef u128 U;
static int W;
struct Ex {
  int h;
  U full, bot;
  unordered_map<u64, char> memo;
  u64 nodes = 0;
  static bool hit(int d, U x) {
    U y = x & (x >> d);
    return (y & (y >> (2 * d))) != 0;
  }
  bool four(U x) const {
    int s = h + 1;
    return hit(1, x) || hit(s, x) || hit(s + 1, x) || hit(s - 1, x);
  }
  // q to move: does p win? -1: too much work
  int win(U p, U q, const vector<int> &n0) {
    vector<int> n = n0;
    return go(p, q, n);
  }
  int go(U p, U q, vector<int> &n) {
    if (++nodes > 3000000) return -1;
    U k = p * 3 + q * 0;
    (void)k;
    u64 a = mix((u64)p ^ mix((u64)(p >> 64))) ^ mix((u64)q * 3 + mix((u64)(q >> 64) + 5));
    auto it = memo.find(a);
    if (it != memo.end()) return it->second;
    int s = h + 1;
    bool any = false;
    int res = 1;
    for (int c = 0; c < W && res == 1; c++) {
      if (n[c] >= h) continue;
      U m = U(1) << (c * s + n[c]);
      if (four(q | m)) {
        res = 0;
        break;
      }
    }
    if (res == 1)
      for (int c = 0; c < W && res == 1; c++) {
        if (n[c] >= h) continue;
        any = true;
        U m = U(1) << (c * s + n[c]);
        n[c]++;
        bool ok = false;
        for (int d = 0; d < W && !ok; d++) {
          if (n[d] >= h) continue;
          if (four(p | (U(1) << (d * s + n[d])))) ok = true;
        }
        if (!ok)
          for (int z = 0; z < W && !ok; z++) {
            int d = z == 0 ? c : z <= c ? z - 1 : z;
            if (n[d] >= h) continue;
            U y = U(1) << (d * s + n[d]);
            n[d]++;
            int r = go(p | y, q | m, n);
            n[d]--;
            if (r < 0) {
              n[c]--;
              return -1;
            }
            if (r == 1) ok = true;
          }
        n[c]--;
        if (!ok) res = 0;
      }
    if (!any) res = 0;
    memo[a] = res;
    return res;
  }
};
static string showM(const Top<U> &B, U a, U o, U n) {
  string md;
  for (int c = 0; c < W; c++) {
    for (int i = 0; i <= B.K; i++) {
      U b = U(1) << (c * B.S + i);
      md += (a & b) != 0 ? ((n & b) != 0 ? 'P' : 'p') : (o & b) != 0 ? 'q' : (n & b) != 0 ? '*' : i >= KK && i < KK + 4 ? '_' : '.';
    }
    md += ' ';
  }
  return md;
}
static void descend(TT<U> &s, TT<U>::Th &t, Ex &e, int m, U a, U o, U n, vector<string> b, string &out) {
  auto &B = s.B;
  auto proved = [&](U a, U o, U n, U pd) {
    if (pd == 0 && s.classify(a, o, n, pd) == 1) return true;
    if (pd == 0 && s.classify(a, o, n, pd) == 0) return false;
    K2 k = s.key(a, o, n, pd);
    V v;
    if (look(k, v) && v.pn == 0) return true;
    if (KP.has(k)) return true;
    t.stopAt = t.nodes + 100000;
    t.abortTo = 1000;
    for (int z = 0; z < 50 && t.nodes < t.stopAt; z++) {
      s.search(t, 0, a, o, n, pd, k, NEV, NEV);
      if (look(k, v) && (v.pn == 0 || v.dn == 0)) break;
    }
    return look(k, v) && v.pn == 0;
  };
  auto bits = [&](const vector<string> &b, U &p, U &q, vector<int> &nn) {
    p = q = 0;
    nn.clear();
    for (int c = 0; c < W; c++) {
      for (size_t i = 0; i < b[c].size(); i++) (b[c][i] == 'p' ? p : q) |= U(1) << (c * (e.h + 1) + i);
      nn.push_back(b[c].size());
    }
  };
  auto show = [&](const vector<string> &b) {
    string z;
    for (auto &x : b) z += x + ",";
    return z;
  };
  for (int step = 0; step < 40; step++) {
    int st = B.steadySet(a, o, n);
    if (st >= 0) {
      out = "LEAF steady " + to_string(st) + "  " + showM(B, a, o, n) + "  " + show(b);
      return;
    }
    U p, q;
    vector<int> nn;
    int mv = -1;
    for (int c = 0; c < W && mv < 0; c++) {
      if ((int)b[c].size() >= e.h) continue;
      auto b2 = b;
      b2[c].push_back('q');
      bits(b2, p, q, nn);
      if (e.four(q)) {
        mv = c;
        break;
      }
      bool ok = false;
      for (int d = 0; d < W && !ok; d++) {
        if ((int)b2[d].size() >= e.h) continue;
        auto b3 = b2;
        b3[d].push_back('p');
        bits(b3, p, q, nn);
        if (e.four(p) || e.win(p, q, nn) == 1) ok = true;
      }
      if (!ok) mv = c;
    }
    if (mv < 0) {
      out = "NO REFUTATION " + showM(B, a, o, n) + "  " + show(b);
      return;
    }
    int r0 = b[mv].size();
    b[mv].push_back('q');
    bits(b, p, q, nn);
    if (e.four(q)) {
      out = "Q WINS in column " + to_string(mv) + "  " + showM(B, a, o, n) + "  " + show(b);
      return;
    }
    if (r0 >= KK && r0 < KK + m && !(mv == W / 2 && (n & B.mk) != 0)) {
      if ((int)b[mv].size() < e.h) {
        b[mv].push_back('p');
        continue;
      }
      out = "top?";
      return;
    }
    U mvb = n & B.all & (B.wide << (mv * B.S));
    TT<U>::A3 r[24];
    int z = s.answers(a, o, n, mvb, r);
    if (z == 0) {
      out = "NOT AT ONCE: q in " + to_string(mv) + "  " + showM(B, a, o, n) + "  " + show(b);
      return;
    }
    if (z < 0) {
      out = "MODEL CHANGED ITS MIND " + showM(B, a, o, n) + "  " + show(b);
      return;
    }
    bool ok = false;
    for (int j = 0; j < z && !ok; j++) {
      if (!proved(r[j].a, r[j].b, r[j].c, r[j].pd)) continue;
      int d = r[j].d < 0 ? mv : r[j].d;
      int re = b[d].size();
      if (re >= e.h) {
        out = "FULL";
        return;
      }
      b[d].push_back('p');
      U A = r[j].a, O = r[j].b, N = r[j].c, pd = r[j].pd;
      if (pd != 0) {
        TT<U>::A3 u[4];
        int c = s.outcomes(A, O, N, pd, u);
        int k = (pd & B.rk) != 0 ? (re == KK ? 0 : re < KK + m ? 1 : 2) : (re < KK + m ? 0 : 1);
        if (k >= c) {
          out = "OUTCOME";
          return;
        }
        A = u[k].a;
        O = u[k].b;
        N = u[k].c;
        bits(b, p, q, nn);
        if (e.four(p)) {
          out = "WINS?";
          return;
        }
        if (!proved(A, O, N, U(0))) {
          out = "OUTCOME NOT PROVED: p in " + to_string(d) + "  " + showM(B, A, O, N) + "  " + show(b);
          return;
        }
      }
      a = A;
      o = O;
      n = N;
      ok = true;
    }
    if (!ok) {
      out = "NO ANSWER " + showM(B, a, o, n) + "  " + show(b);
      return;
    }
  }
  out = "LONG";
}
int main(int argc, char **argv) {
  if (argc < 8) {
    printf("check-two-ended W K T POSITIONS SEED THREADS EMPTY\n");
    return 1;
  }
  TAIL = (int)option("TAIL", 0);
  if (TAIL) STACK = 0;
  W = atoi(argv[1]);
  KK = atoi(argv[2]);
  int T = atoi(argv[3]);
  long N = atol(argv[4]);
  u64 seed = atol(argv[5]);
  int th = atoi(argv[6]);
  int maxFree = atoi(argv[7]);
  clusters = (u64)(2e9 / 64);
  tt = (E *)mmap(0, clusters * 64, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  vc = (atomic<uint8_t> *)calloc(VCM + 1, 1);
  PL.start(1);
  KP.init(1ULL << 24);
  TT<U> s(W, T);
  auto &B = s.B;
  atomic<long> tried{0}, wins{0}, real{0}, wrong{0}, big{0}, no{0};
  mutex mx;
  map<string, long> kinds;
  vector<thread> ts;
  done = false;
  for (int k = 0; k < th; k++)
    ts.emplace_back([&, k] {
      u64 rs = mix(seed * 1000 + k + 1);
      auto rnd = [&](int n) {
        rs = mix(rs + 0x9E3779B97F4A7C15ULL);
        return (int)(rs % n);
      };
      TT<U>::Th t;
      t.st = (TT<U>::Mv *)aligned_alloc(64, (sizeof(TT<U>::Mv) * TT<U>::MM * 160 + 63) / 64 * 64);
      while (tried++ < N) {
        U a = 0, o = 0, n = 0;
        string code;
        struct Col {
          int end = 0;
          int sub = 0;
          int kind;
          vector<char> lo, tp;
        };
        vector<Col> cs;
        int fr = 0; // kinds: 0 low, 1 E, 2 O, 3 e, 4 M, 5 W, 6 passed, 7 passed after a free move
        for (int c = 0; c < W; c++) {
          U S = U(1) << (c * B.S), z = S << KK;
          Col x;
          int kd = rnd(11);
          x.kind = kd < 1 ? 0 : kd < 3 ? 1 : kd < 5 ? 2 : kd == 5 ? 3 : kd == 6 ? 4 : kd == 7 ? 5 : kd == 8 ? 6 : kd == 9 ? 7 : 8;
          int nl = x.kind == 0 ? rnd(KK) : KK;
          for (int r = 0; r < nl; r++) {
            bool p = rnd(2);
            x.lo.push_back(p ? 'p' : 'q');
            (p ? a : o) |= S << r;
          }
          if (x.kind == 0) {
            n |= S << nl;
            fr += 6 + T + KK - nl;
          } else if (x.kind == 1) {
            n |= z;
            fr += T + 3;
          } else if (x.kind == 2) {
            a |= z;
            n |= z << 1;
            fr += T + 2;
            if (STACK && c == W / 2) {
              x.sub = 1 + rnd(3);
              if (x.sub < 3) n |= B.mk;
              if (x.sub > 1) {
                a |= z << 2;
                o |= z << 1;
              }
              if (x.sub == 3) o |= z << 3;
            }
          } else if (x.kind == 3) {
            a |= z;
            n |= z;
            fr += T + 2;
          } else if (x.kind == 4) {
            n |= z << 1;
            fr += T + 1;
          } else if (x.kind == 5) {
            a |= z << 1;
            n |= z;
            fr += T + 1;
          } else { // q or p has the first of the top rows
            bool f0 = x.kind == 8 ? false : rnd(2);
            if (x.kind == 6) {
              if (f0) {
                a |= z | (z << 2);
                o |= (z << 1) | (z << 3);
              } else {
                o |= z | (z << 2);
                a |= (z << 1) | (z << 3);
              }
            } else a |= f0 || x.kind == 8 ? U(z << 1) : z;
            int nt = 1 + rnd(T);
            if (f0 && nt == 1 && T > 1) nt = 2;
            if (TAIL && rnd(4) == 0) {
              nt = T;
              x.end = 1 + rnd(3);
            }
            for (int i = 0; i < nt; i++) {
              bool p = i == 0 ? f0 : i == 1 && f0 ? false : rnd(2);
              x.tp.push_back(p ? 'p' : 'q');
              (p ? a : o) |= S << (KK + 4 + i);
            }
            {
              bool pl = x.tp.back() == 'p';
              if (TAIL && x.end == 0 && nt == T) { x.end = pl ? 1 : -1; } /* after q's disc in the last exact row p has answered on top */
              if (x.end == -1) x.end = 2;
              if (x.end == 0) n |= S << (KK + 4 + nt);
              else n |= S << (KK + 4 + T + (x.end == 1 ? 0 : x.end == 2 ? 1 : 2));
            }
            fr += T - nt;
          }
          cs.push_back(x);
        }
        if (fr > maxFree) continue;
        // legal for the model: no line yet
        auto x = B.look(a, o, n);
        if (B.four(B.Pl(a, x)) || B.four(B.Pt(a, x)) || !B.quiet(a, o, n)) continue;
        int r = s.classify(a, o, n, U(0));
        if (r == 2) {
          K2 key = s.key(a, o, n, U(0));
          t.stopAt = t.nodes + 30000;
          t.abortTo = 1000;
          V v;
          for (int z = 0; z < 50 && t.nodes < t.stopAt; z++) {
            s.search(t, 0, a, o, n, U(0), key, NEV, NEV);
            if (look(key, v) && (v.pn == 0 || v.dn == 0)) break;
          }
          if (!look(key, v) || (v.pn != 0 && v.dn != 0)) {
            big++;
            continue;
          }
          r = v.pn == 0;
        }
        if (r != 1) {
          no++;
          continue;
        }
        wins++;
        // all real boards that this position stands for: some random ones of them
        for (int rep = 0; rep < 6; rep++) {
          int m = 4 + 2 * rnd(2);
          int tl = TAIL ? 2 + 2 * rnd(2) : 0;
          int h = KK + m + T + tl;
          Ex e;
          e.h = h;
          e.full = 0;
          U p = 0, q = 0;
          vector<int> nn;
          bool bad = false;
          string show;
          for (int c = 0; c < W; c++) {
            vector<char> col = cs[c].lo;
            int kd = cs[c].kind;
            if (kd >= 1) {
              int e1 = m + 99, o1 = m + 99, L = 0; // the free moves of p, and how high the column is
              if (kd == 1) L = 2 * rnd(m / 2 + 1);
              else if (kd == 2) {
                e1 = 0;
                L = cs[c].sub == 1 ? 1 : cs[c].sub == 2 ? 3 : cs[c].sub == 3 ? 5 + 2 * rnd((m - 4) / 2 + 1) : 1 + 2 * rnd(m / 2 + 1);
              } else if (kd == 3) {
                e1 = 0;
                o1 = 1 + 2 * rnd(m / 2);
                L = o1 + 1 + 2 * rnd((m - o1 - 1) / 2 + 1);
              } else if (kd == 4) {
                e1 = 2 + 2 * rnd((m - 2) / 2);
                L = e1 + 1 + 2 * rnd((m - e1) / 2 + 1);
              } else if (kd == 5) {
                e1 = 2 + 2 * rnd((m - 2) / 2);
                o1 = e1 + 1 + 2 * rnd((m - e1) / 2);
                L = o1 + 1 + 2 * rnd((m - o1 - 1) / 2 + 1);
              } else if (kd == 6) {
                if (cs[c].tp[0] == 'p') e1 = 0;
                L = m;
              } else {
                if (cs[c].tp[0] == 'p') {
                  e1 = 2 + 2 * rnd((m - 2) / 2);
                } else if (kd == 7) {
                  e1 = 0;
                  o1 = 1 + 2 * rnd(m / 2);
                } else {
                  e1 = 2 + 2 * rnd((m - 2) / 2);
                  o1 = e1 + 1 + 2 * rnd((m - e1) / 2);
                }
                L = m;
              }
              for (int i = 0; i < L; i++) {
                bool in = e1 <= i && i < o1;
                col.push_back((in ? i % 2 == 0 : i % 2 == 1) ? 'p' : 'q');
              }
              if (kd >= 6) {
                for (char ch : cs[c].tp) col.push_back(ch);
                if (cs[c].end) {
                  int en = cs[c].end;
                  bool pl = col.back() == 'p'; /* the number of discs above the exact rows */
                  int d = 0;
                  if (pl) {
                    if (en == 1) d = 2 * rnd(tl / 2 + 1);
                    else if (en == 2) {
                      bad = true;
                    } else bad = true;
                  } else {
                    if (en == 1) {
                      if (tl < 2) bad = true;
                      else d = tl;
                    } else if (en == 2) d = 1 + 2 * rnd(tl / 2);
                    else d = tl;
                  }
                  /* q's and p's discs in turn, p on every disc of q */ for (int i = 0; i < d; i++)
                    col.push_back(pl ? (i % 2 == 0 ? 'q' : 'p') : (i % 2 == 0 ? 'p' : 'q'));
                  if (en == 1 && !pl && !bad) col.back() = 'p';
                  if (en == 1 && !pl) { /* p moved out of turn: somewhere in the tail there are two of its discs on each other */
                    int at = 1 + 2 * rnd(tl / 2);
                    for (int i = 0; i < d; i++) {
                      bool pp = i < at ? i % 2 == 0 : i % 2 == 1;
                      col[col.size() - d + i] = pp ? 'p' : 'q';
                    }
                    int cut = at + 1 + 2 * rnd((d - at - 1) / 2 + 1);
                    col.resize(col.size() - d + cut);
                  }
                }
              }
            }
            if ((int)col.size() > h) bad = true;
            for (size_t i = 0; i < col.size(); i++) (col[i] == 'p' ? p : q) |= U(1) << (c * (h + 1) + i);
            nn.push_back(col.size());
            show += string(col.begin(), col.end()) + ",";
          }
          if (bad) continue;
          if (e.four(p)) continue;
          if (e.four(q)) {
            wrong++;
            lock_guard<mutex> l(mx);
            if (wrong < 12) printf("q has a line already: %s\n", show.c_str());
            continue;
          }
          int z = e.win(p, q, nn);
          if (z < 0) {
            big++;
            continue;
          }
          real++;
          if (z == 0) {
            wrong++;
            if (wrong < 14) {
              string out;
              vector<string> bb;
              string cur;
              for (char ch : show) {
                if (ch == ',') {
                  bb.push_back(cur);
                  cur.clear();
                } else cur.push_back(ch);
              }
              descend(s, t, e, m, a, o, n, bb, out);
              lock_guard<mutex> l(mx);
              printf("m=%d %s\n    %s\n    -> %s\n", m, showM(B, a, o, n).c_str(), show.c_str(), out.c_str());
            }
          }
        }
      }
    });
  for (auto &t : ts) t.join();
  printf("%d columns, %d + %d rows: %ld wins of the model, %ld not, %ld too large; %ld real boards, %ld WRONG\n", W, KK, T, (long)wins,
         (long)no, (long)big, (long)real, (long)wrong);
}
