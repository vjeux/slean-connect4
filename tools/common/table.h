// What all programs share: numbers for a proof-number search, the table that remembers them, a set of proved positions, and a pool of threads.
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <immintrin.h>
#include <math.h>
#include <mutex>
#include <signal.h>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <thread>
#include <time.h>
#include <unistd.h>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint16_t u16;
typedef unsigned __int128 u128;
static double now() {
  timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}
static inline u64 mix(u64 k) {
  k *= 0x9E3779B97F4A7C15ULL;
  k ^= k >> 32;
  k *= 0xD6E8FEB86659FD93ULL;
  k ^= k >> 32;
  return k;
}
static inline int cz(u64 x) { return __builtin_ctzll(x); }
static inline int cz(u128 x) {
  u64 l = (u64)x;
  return l ? __builtin_ctzll(l) : 64 + __builtin_ctzll((u64)(x >> 64));
}
static inline int pcn(u64 x) { return __builtin_popcountll(x); }
static inline int pcn(u128 x) { return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64)); }

// A proof-number search has two numbers for each position: about how much work it still takes to show that p reaches the goal (pn), and that p doesn't (dn).
// 0 means that it's shown. `work` is 16 times the logarithm (base 2) of the nodes spent on it.
static const u32 NEV = (1u << 31) - 1; // never
struct V {
  u32 pn, dn;
  int work;
};
// An entry has 8 bytes: 37 bits of the key, 10 + 10 bits for the two numbers (5 bits of exponent, 5 of mantissa) and 7 bits for the work. If the position is
// solved, the first number says so (0 yes, 1023 no), and the bits of the other one are 10 more bits of the key. Eight entries share a cache line.
static const int TB = 37;
static inline u32 fenc(u32 x) {
  if (x >= NEV) return 863;
  if (x < 32) return x;
  int e = 31 - __builtin_clz(x);
  return min<u32>(863, ((u32)(e - 4) << 5) | ((x >> (e - 5)) & 31));
}
static inline u32 fdec(u32 f) {
  if (f < 32) return f;
  int e = (f >> 5) + 4;
  return (32u | (f & 31)) << (e - 5);
}
struct E {
  atomic<u64> x;
};
static E *tt;
static u64 clusters;
static const int CL = 8;
[[maybe_unused]] static atomic<uint8_t> *vc;
static const u64 VCM = (1ULL << 24) - 1;
struct K2 {
  u64 fp, ix;
  bool operator==(const K2 &o) const { return fp == o.fp && ix == o.ix; }
};
static inline K2 hk(u64 a, u64 b) { return {mix(a ^ mix(b + 0x1234567)) | 1, mix(a * 3 + mix(b * 0xC2B2AE3D27D4EB4FULL + 99))}; }
static inline K2 hk(u128 a, u128 b) {
  K2 x = hk((u64)a, (u64)b), y = hk((u64)((u64)(a >> 64) ^ 0x5bd1e995ULL), (u64)((u64)(b >> 64) + 0x27d4eb2fULL));
  return {mix(x.fp + y.ix * 0x9E3779B97F4A7C15ULL) | 1, mix(x.ix ^ (y.fp * 0xD6E8FEB86659FD93ULL))};
}
static inline E *cl(u64 ix) { return tt + CL * (u64)(((u128)ix * clusters) >> 64); }
static inline u64 xtra(K2 k) { return (k.fp >> 11) & 0xFFFF; }
static inline int wk(double work) {
  int w = (int)(4 * log2(work + 1));
  return w > 127 ? 127 : w < 1 ? 1 : w;
}
// the value of an entry, without the tag: 27 bits
static inline u64 packv(K2 k, u32 pn, u32 dn, double work) {
  u64 w = wk(work);
  if (pn == 0 || dn == 0) {
    u64 x = xtra(k);
    return ((u64)((pn == 0 ? 896 : 960) | (x >> 10)) << 17) | ((x & 1023) << 7) | w;
  }
  return ((u64)max<u32>(1, fenc(pn)) << 17) | ((u64)max<u32>(1, fenc(dn)) << 7) | w;
}
static inline bool lookAt(const E *e, K2 k, V &r) {
  __m512i c = _mm512_load_si512((const void *)e);
  u64 t = k.fp >> (64 - TB);
  unsigned m = _mm512_cmpeq_epi64_mask(_mm512_srli_epi64(c, 64 - TB), _mm512_set1_epi64((long long)t));
  while (m) {
    int j = __builtin_ctz(m);
    m &= m - 1;
    alignas(64) u64 a[8];
    _mm512_store_si512(a, c);
    u64 v = a[j] & ((1ULL << (64 - TB)) - 1);
    if (!v) continue;
    u32 p = (v >> 17) & 1023, d = (v >> 7) & 1023;
    r.work = (int)(v & 127) * 4;
    if (p >= 896) {
      if ((((u64)(p & 63) << 10) | d) != xtra(k)) continue;
      if (p < 960) {
        r.pn = 0;
        r.dn = NEV;
      } else {
        r.pn = NEV;
        r.dn = 0;
      }
      return true;
    }
    r.pn = fdec(p);
    r.dn = fdec(d);
    return true;
  }
  return false;
}
static inline bool look(K2 k, V &r) { return lookAt(cl(k.ix), k, r); }
static inline void store(K2 k, u32 pn, u32 dn, double work) {
  u64 nv = packv(k, pn, dn, work);
  E *e = cl(k.ix);
  u64 t = k.fp >> (64 - TB);
  int best = 0;
  int bw = 1 << 30;
  for (int j = 0; j < CL; j++) {
    u64 v = e[j].x.load(memory_order_relaxed);
    if (!(v & 127)) {
      best = j;
      break;
    }
    if ((v >> (64 - TB)) == t) {
      u32 p = (v >> 17) & 1023;
      if (p < 896) {
        best = j;
        break;
      }
      if ((((u64)(p & 63) << 10) | ((v >> 7) & 1023)) == xtra(k)) {
        if (pn != 0 && dn != 0) return;
        best = j;
        break;
      }
    }
    int w = v & 127;
    if (w < bw) {
      bw = w;
      best = j;
    }
  }
  e[best].x.store((t << (64 - TB)) | nv, memory_order_relaxed);
}
// Every position that is proved, as long as there's room: nothing is ever thrown out of it.
struct Keep {
  atomic<u64> *k = nullptr;
  u64 mask = 0;
  atomic<u64> n{0};
  atomic<bool> full{false};
  void init(u64 cap) {
    mask = cap - 1;
    k = (atomic<u64> *)mmap(0, cap * 8, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    madvise((void *)k, cap * 8, MADV_HUGEPAGE);
  }
  static inline u64 at(K2 h) { return h.ix ^ (h.ix >> 31) ^ (h.fp >> 29); }
  inline bool has(K2 h) const {
    if (!k) return false;
    for (u64 i = at(h);; i++) {
      u64 y = k[i & mask].load(memory_order_relaxed);
      if (!y) return false;
      if (y == h.fp) return true;
    }
  }
  inline void add(K2 h) {
    if (!k || full.load(memory_order_relaxed)) return;
    for (u64 i = at(h);; i++) {
      auto &e = k[i & mask];
      u64 y = e.load(memory_order_relaxed);
      if (!y && e.compare_exchange_strong(y, h.fp)) {
        if (n.fetch_add(1, memory_order_relaxed) > mask / 8 * 7) full = true;
        return;
      }
      if (y == h.fp) return;
    }
  }
};
static Keep KP;
static atomic<bool> done{false};   // stop
static atomic<u32> rpn{1}, rdn{1}; // the two numbers of the first position, to show how it's going
// The threads stay, and each of them runs f(number).
struct Pool {
  vector<thread> ts;
  atomic<u32> gen{0};
  atomic<int> left{0};
  function<void(int)> f;
  int T = 1;
  void start(int n) {
    T = n;
    for (int k = 1; k < T; k++)
      ts.emplace_back([this, k] {
        u32 g = 0;
        for (;;) {
          u32 x;
          for (int i = 0; (x = gen.load(memory_order_acquire)) == g; i++) {
            if (i < 4000) __builtin_ia32_pause();
            else gen.wait(g);
          }
          g = x;
          f(k);
          if (left.fetch_sub(1) == 1) left.notify_one();
        }
      });
    for (auto &t : ts) t.detach();
  }
  void run(const function<void(int)> &h) {
    f = h;
    left = T - 1;
    gen.fetch_add(1);
    gen.notify_all();
    h(0);
    int l;
    for (int i = 0; (l = left.load()) != 0; i++) {
      if (i < 4000) __builtin_ia32_pause();
      else left.wait(l);
    }
  }
};
static Pool PL;
[[maybe_unused]] static E *bigTable(u64 n) {
  E *t = (E *)mmap(0, n * 64, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  madvise((void *)t, n * 64, MADV_HUGEPAGE);
  return t;
}
// Saving a search: `kill -USR1` writes everything it knows into the folder of the variable SAVE, and RESUME=folder goes on from there, on another machine, too.
struct Part {
  const char *name;
  void *p;
  u64 bytes;
};
static volatile sig_atomic_t saveNow = 0;
[[maybe_unused]] static void saveIfAsked(const vector<Part> &parts) {
  const char *folder = getenv("SAVE");
  if (!saveNow || !folder) return;
  saveNow = 0;
  double t0 = now();
  for (auto &x : parts) {
    string f = string(folder) + "/" + x.name;
    int fd = open(f.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
    u64 a = 0;
    while (fd >= 0 && a < x.bytes) {
      ssize_t r = write(fd, (const char *)x.p + a, min<u64>(x.bytes - a, 1ULL << 28));
      if (r <= 0) break;
      a += r;
    }
    if (fd >= 0) close(fd);
    if (a < x.bytes) printf("can't write %s\n", f.c_str());
  }
  printf("saved in %s, %.0fs\n", folder, now() - t0);
  fflush(stdout);
}
[[maybe_unused]] static void resume(const vector<Part> &parts) {
  signal(SIGUSR1, [](int) { saveNow = 1; });
  const char *folder = getenv("RESUME");
  if (!folder) return;
  for (auto &x : parts) {
    string f = string(folder) + "/" + x.name;
    int fd = open(f.c_str(), O_RDONLY);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) || (u64)st.st_size != x.bytes) {
      printf("%s: there have to be %llu bytes. GB, KEEP and SB must be the same as before.\n", f.c_str(), (unsigned long long)x.bytes);
      exit(1);
    }
    vector<thread> ts;
    atomic<u64> at{0};
    for (int i = 0; i < 16; i++)
      ts.emplace_back([&] {
        for (;;) {
          u64 a = at.fetch_add(1ULL << 28);
          if (a >= x.bytes) return;
          u64 e = min<u64>(x.bytes, a + (1ULL << 28));
          while (a < e) {
            ssize_t r = pread(fd, (char *)x.p + a, e - a, (off_t)a);
            if (r <= 0) {
              printf("read error\n");
              exit(1);
            }
            a += r;
          }
        }
      });
    for (auto &t : ts) t.join();
    close(fd);
    printf("%s: %.2f GB\n", x.name, x.bytes * 1e-9);
    fflush(stdout);
  }
  u64 n = 0;
  for (u64 i = 0; i <= KP.mask; i++) n += KP.k[i].load(memory_order_relaxed) != 0;
  KP.n = n;
  KP.full = n > KP.mask / 8 * 7;
  printf("proved: %.2fM%s\n", n * 1e-6, KP.full ? " (full)" : "");
  fflush(stdout);
}
// A file in the same folder as the program.
[[maybe_unused]] static string beside(const char *file) {
  char buf[4096];
  ssize_t n = readlink("/proc/self/exe", buf, sizeof buf - 1);
  string s(buf, n > 0 ? n : 0);
  return s.substr(0, s.rfind('/') + 1) + file;
}
// Options are environment variables.
[[maybe_unused]] static double option(const char *name, double otherwise) { return getenv(name) ? atof(getenv(name)) : otherwise; }
