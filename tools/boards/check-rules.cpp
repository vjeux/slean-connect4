// Are the rules right? Random positions on a small board: whenever a rule says yes, an exact solver has to agree.
//
//   check-rules W H POSITIONS EMPTY THREADS
//
// EMPTY is how many cells may be empty at most (14 to 18 is quick). Run it after every change to cells.h or groups.h, on boards of several sizes. It has found
// mistakes within seconds, for example a cell above the top row, which is the bottom of the next column if there are no spare bits.
#include "groups.h"

// Looks at everything, with a memory. The opponent is to move: does p win, or not lose? -1: too much work
struct Exact {
  const Cg<u64> &B;
  bool win;
  unordered_map<u64, char> memory;
  long nodes = 0;
  Exact(const Cg<u64> &b, bool w) : B(b), win(w) {}
  int solve(u64 mine, u64 opp, u64 next) {
    if (++nodes > 1000000) return -1;
    if (next == 0) return !win;
    u64 key = mix(mine) ^ mix(next * 3 + 1);
    auto it = memory.find(key);
    if (it != memory.end()) return it->second;
    int result = 1;
    for (u64 moves = next; moves && result; moves &= moves - 1) {
      u64 d = moves & -moves, theirs = opp | d;
      if (B.four(theirs)) {
        result = 0;
        break;
      }
      u64 left = B.up(next, d);
      if (left == 0) {
        result = !win;
        continue;
      }
      bool answer = (B.winning(mine) & left) != 0;
      for (u64 a = left; a && !answer; a &= a - 1) {
        u64 e = a & -a;
        int z = solve(mine | e, theirs, B.up(left, e));
        if (z < 0) return -1;
        answer = z == 1;
      }
      if (!answer) result = 0;
    }
    memory[key] = result;
    return result;
  }
};

int main(int argc, char **argv) {
  if (argc < 6) {
    printf("check-rules W H POSITIONS EMPTY THREADS\n");
    return 1;
  }
  int w = atoi(argv[1]), h = atoi(argv[2]);
  long total = atol(argv[3]);
  int most = atoi(argv[4]), threads = atoi(argv[5]);
  if (w * h > 64) {
    printf("the board has to be small\n");
    return 1;
  }
  const char *names[4] = {"answer on top, pairs, switching", "steady columns", "groups of two", "groups of two or three"};
  atomic<long> tried{0}, large{0}, yes[4][2] = {}, wrong[4][2] = {};
  vector<thread> ts;
  for (int k = 0; k < threads; k++)
    ts.emplace_back([&, k] {
      Cg<u64> B(w, h);
      Strong<u64> groups(B);
      u64 seed = mix(k * 77 + w * 1000 + h);
      auto random = [&](int n) {
        seed = mix(seed + 0x9E3779B97F4A7C15ULL);
        return (int)((seed >> 13) % n);
      };
      while (tried++ < total) {
        u64 mine = 0, opp = 0, next = 0;
        int empty = 0;
        for (int c = 0; c < w; c++) {
          int l = max(0, h - random(h + 2));
          for (int r = 0; r < l; r++) (random(2) ? mine : opp) |= 1ULL << (c * h + r);
          if (l < h) next |= 1ULL << (c * h + l);
          empty += h - l;
        }
        if (empty > most || empty < 2 || B.four(mine) || B.four(opp)) continue;
        for (int win = 0; win < 2; win++) {
          bool says[4] = {B.settled(win, mine, opp, next), (win ? B.waitA(mine, opp, next) : B.safeA(mine, opp, next)) != -2,
                          groups(win, mine, opp, next, 0, 3000), groups(win, mine, opp, next, 1, 3000)};
          if (!says[0] && !says[1] && !says[2] && !says[3]) continue;
          Exact e(B, win);
          int truth = e.solve(mine, opp, next);
          if (truth < 0) {
            large++;
            continue;
          }
          for (int i = 0; i < 4; i++)
            if (says[i]) {
              yes[i][win]++;
              if (!truth && wrong[i][win]++ < 3)
                printf("WRONG: %s, to %s: mine %llx opp %llx next %llx\n", names[i], win ? "win" : "draw", (unsigned long long)mine,
                       (unsigned long long)opp, (unsigned long long)next);
            }
        }
      }
    });
  for (auto &t : ts) t.join();
  long bad = 0;
  for (int i = 0; i < 4; i++) {
    printf("%dx%d, %s: %ld times yes for a draw, %ld times for a win, %ld wrong\n", w, h, names[i], (long)yes[i][0], (long)yes[i][1],
           (long)(wrong[i][0] + wrong[i][1]));
    bad += wrong[i][0] + wrong[i][1];
  }
  if (large) printf("%ld positions were too large for the exact solver\n", (long)large);
  return bad != 0;
}
