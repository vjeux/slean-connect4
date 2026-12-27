// Learned first guesses, for the searches that have weights: how the odds become the two numbers of a new position, and how to collect positions to learn from.
//
//   SAMPLE=1000 SAMPLES=file search ...
//
// keeps every 1000th new position, and in the end writes those that the search has solved: 0 or 1 (has p reached the goal?), then its features, all as 32-bit
// floats. common/fit makes weights from such files.
#pragma once
#include "table.h"
static int SAMPLE = 0;
static float LA = 3, LB = 1.5, LC = 3, LD = 1.5, LMAX = 10000; // pn = 2^(LA - LB * score), dn = 2^(LC + LD * score), at most LMAX
struct Sample {
  u128 a, b, c, d;
};
static vector<Sample> samples;
static mutex samplesLock;
static thread_local vector<Sample> mySamples;
static thread_local u64 sampleSeed = 0;
template <class U> static inline void sample(U a, U b, U c, U d = 0) {
  if (!SAMPLE) return;
  if (!sampleSeed) sampleSeed = mix((u64)&sampleSeed) | 1;
  sampleSeed = mix(sampleSeed + 0x9E3779B97F4A7C15ULL);
  if (sampleSeed % SAMPLE == 0) mySamples.push_back({(u128)a, (u128)b, (u128)c, (u128)d});
}
// Every thread calls this once it's through.
static void handIn() {
  if (!SAMPLE) return;
  lock_guard<mutex> l(samplesLock);
  samples.insert(samples.end(), mySamples.begin(), mySamples.end());
  mySamples.clear();
}
// `solved` says 1 or 0, or -1 if a position is still open, and `features` writes its n numbers.
template <class S, class F> static void writeSamples(int n, S solved, F features) {
  if (!SAMPLE) return;
  const char *file = getenv("SAMPLES");
  FILE *f = fopen(file ? file : "samples.bin", "wb");
  size_t count[2] = {};
  vector<float> g(n + 1);
  for (auto &x : samples) {
    int r = solved(x);
    if (r < 0) continue;
    g[0] = r;
    count[r]++;
    features(x, g.data() + 1);
    fwrite(g.data(), 4, n + 1, f);
  }
  fclose(f);
  printf("  %zu samples: %zu yes, %zu no\n", samples.size(), count[1], count[0]);
}
static void learnOptions(const char *lp) {
  if (lp) sscanf(lp, "%f,%f,%f,%f,%f", &LA, &LB, &LC, &LD, &LMAX);
}
