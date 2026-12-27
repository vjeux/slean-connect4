// Weights for the first guesses, from solved positions (see samples.h): fit OUT SAMPLES...
//
// Every file of samples counts, with at most 60,000 of its positions. For each of them it prints how well the weights tell positions that p has won from the others: 0.5 is
// guessing, and 1 is perfect. "Learned here" is for weights from that file alone. It's a logistic regression: Newton's method, and a small penalty for large weights.
#include "table.h"
#include <numeric>
#include <random>

struct Data {
  int n = 0; // features
  vector<double> x, y;
};

static Data readSamples(const char *name) {
  FILE *f = fopen(name, "rb");
  if (!f) {
    printf("no file %s\n", name);
    exit(1);
  }
  vector<float> a;
  float buf[4096];
  for (size_t r; (r = fread(buf, 4, 4096, f)) > 0;) a.insert(a.end(), buf, buf + r);
  fclose(f);
  Data d;
  // a sample is 0 or 1, and then its features, and the first of them is always 1
  for (int n : {44, 40, 88}) { // boards, heights, two-ended
    bool ok = !a.empty() && a.size() % (n + 1) == 0;
    for (size_t i = 0; ok && i < a.size(); i += n + 1) ok = (a[i] == 0 || a[i] == 1) && a[i + 1] == 1;
    if (ok) d.n = n;
  }
  if (!d.n) {
    printf("%s has no samples\n", name);
    exit(1);
  }
  vector<size_t> order(a.size() / (d.n + 1));
  iota(order.begin(), order.end(), 0);
  shuffle(order.begin(), order.end(), mt19937_64(1));
  order.resize(min<size_t>(order.size(), 60000));
  for (size_t i : order) {
    const float *p = &a[i * (d.n + 1)];
    d.y.push_back(p[0]);
    d.x.insert(d.x.end(), p + 1, p + 1 + d.n);
  }
  return d;
}

static vector<double> scores(const Data &d, const vector<double> &w) {
  vector<double> s(d.y.size());
  for (size_t i = 0; i < s.size(); i++) s[i] = inner_product(w.begin(), w.end(), &d.x[i * d.n], 0.0);
  return s;
}

// How often has a position that p has won the higher score than one that p hasn't?
static double quality(const Data &d, const vector<double> &w) {
  vector<double> s = scores(d, w);
  vector<size_t> order(s.size());
  iota(order.begin(), order.end(), 0);
  sort(order.begin(), order.end(), [&](size_t a, size_t b) { return s[a] < s[b]; });
  double sum = 0, yes = 0;
  for (size_t r = 0; r < order.size(); r++)
    if (d.y[order[r]] == 1) {
      sum += r;
      yes++;
    }
  return (sum - yes * (yes - 1) / 2) / (yes * (s.size() - yes));
}

static vector<double> fit(const Data &d) {
  const int n = d.n;
  const double small = 1e-4;
  vector<double> w(n, 0);
  for (int round = 0; round < 40; round++) {
    vector<double> s = scores(d, w), a(n * (n + 1), 0); // the equations, with the right side in column n
    for (size_t i = 0; i < s.size(); i++) {
      double p = 1 / (1 + exp(-clamp(s[i], -30.0, 30.0)));
      const double *x = &d.x[i * n];
      for (int r = 0; r < n; r++) {
        if (x[r] == 0) continue;
        double z = x[r] * p * (1 - p) / s.size();
        for (int c = 0; c < n; c++) a[r * (n + 1) + c] += z * x[c];
        a[r * (n + 1) + n] += x[r] * (p - d.y[i]) / s.size();
      }
    }
    for (int r = 0; r < n; r++) {
      a[r * (n + 1) + r] += small;
      a[r * (n + 1) + n] += small * w[r];
    }
    for (int c = 0; c < n; c++) { // elimination
      int best = c;
      for (int r = c + 1; r < n; r++)
        if (fabs(a[r * (n + 1) + c]) > fabs(a[best * (n + 1) + c])) best = r;
      for (int k = 0; k <= n; k++) swap(a[c * (n + 1) + k], a[best * (n + 1) + k]);
      for (int r = 0; r < n; r++) {
        if (r == c) continue;
        double z = a[r * (n + 1) + c] / a[c * (n + 1) + c];
        for (int k = c; z != 0 && k <= n; k++) a[r * (n + 1) + k] -= z * a[c * (n + 1) + k];
      }
    }
    double most = 0;
    for (int r = 0; r < n; r++) {
      double step = a[r * (n + 1) + n] / a[r * (n + 1) + r];
      w[r] -= step;
      most = max(most, fabs(step));
    }
    if (most < 1e-6) break;
  }
  return w;
}

int main(int argc, char **argv) {
  if (argc < 3) {
    printf("fit OUT SAMPLES...\n");
    return 1;
  }
  vector<Data> all;
  Data one;
  for (int i = 2; i < argc; i++) {
    Data d = readSamples(argv[i]);
    if (i > 2 && d.n != one.n) {
      printf("%s is from another program\n", argv[i]);
      return 1;
    }
    one.n = d.n;
    one.x.insert(one.x.end(), d.x.begin(), d.x.end());
    one.y.insert(one.y.end(), d.y.begin(), d.y.end());
    printf("%s: %zu positions, %.0f%% yes, learned here %.3f\n", argv[i], d.y.size(),
           100 * accumulate(d.y.begin(), d.y.end(), 0.0) / d.y.size(), quality(d, fit(d)));
    all.push_back(d);
  }
  vector<double> w = fit(one);
  printf("one for all:");
  for (auto &d : all) printf(" %.3f", quality(d, w));
  printf("\n");
  FILE *f = fopen(argv[1], "w");
  for (int i = 0; i < one.n; i++) fprintf(f, "%.6g%c", w[i], i + 1 < one.n ? ' ' : '\n');
  fclose(f);
}
