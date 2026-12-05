// Exploratory floating-point optimizer. Generated schedules are separately
// certified.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
struct Atom {
  int lo;
  double mix;
};
struct Grid {
  vector<double> h;
  vector<array<Atom, 16>> to;
  Grid() {
    for (int i = 1; i <= 128; i++)
      h.push_back(i);
    for (long long a = 1; a < 1LL << 32; a *= 2)
      for (long long b = a; b < 1LL << 32; b *= 3)
        for (long long c = b; c < 1LL << 32; c *= 5)
          for (long long d = c; d < 1LL << 32; d *= 7)
            for (long long e = d; e < 1LL << 32; e *= 11) {
              if (e < 30000000 || e % 11 != 0)
                h.push_back(e);
            }
    for (double x = 128; x < 2.e10; x *= 1.025)
      h.push_back(round(x));
    sort(h.begin(), h.end());
    h.erase(unique(h.begin(), h.end()), h.end());
    to.resize(h.size());
    for (int i = 0; i < int(h.size()); i++)
      for (int d = 2; d < 16; d++) {
        auto it = lower_bound(h.begin(), h.end(), d * h[i]);
        if (it == h.end()) {
          to[i][d] = {int(h.size()) - 1, (d * h[i]) / h.back()};
          continue;
        }
        int j = it - h.begin();
        to[i][d] = {j - 1, (d * h[i] - h[j - 1]) / (h[j] - h[j - 1])};
      }
  }
  double get(const vector<double> &f, int j, int d) const {
    auto a = to[j][d];
    return a.lo == int(h.size()) - 1
               ? f.back() * a.mix
               : f[a.lo] + a.mix * (f[a.lo + 1] - f[a.lo]);
  }
  void put(vector<double> &f, int j, int d, double wt) const {
    auto a = to[j][d];
    if (a.lo == int(h.size()) - 1) {
      f.back() += a.mix * wt;
      return;
    }
    f[a.lo] += wt * (1 - a.mix);
    f[a.lo + 1] += wt * a.mix;
  }
};
struct Row {
  int p, count, ix;
  double cap;
};
int main(int argc, char **argv) {
  if (argc < 4)
    return 2;
  int K = atoi(argv[1]), low = argc > 4 ? atoi(argv[4]) : 503,
      last = argc > 5 ? atoi(argv[5]) : 100003;
  vector<int> pvals, pars;
  ifstream s(argv[2]);
  int q, a;
  int far_cap = 4180;
  while (s >> q >> a) {
    if (q == 0) {
      far_cap = a;
      break;
    }
    pvals.push_back(q);
    pars.push_back(a);
  }
  Grid g;
  int H = g.h.size();
  // Dense individual small-prime steps. Treat distant future as quadrature.
  vector<Row> rows;
  for (int i = 0; i < int(pvals.size()); i++)
    rows.push_back({pvals[i], 1, i, pars[i] / 10000.});
  vector<char> mark(1000001, 1);
  for (int p = 2; p <= 1000; p++)
    if (mark[p])
      for (int j = p * p; j < 1000001; j += p)
        mark[j] = 0;
  for (int i = 100004; i <= 1000000;) {
    int stop = min(1000001, i + i / 500),
        n = count(mark.begin() + i, mark.begin() + stop, 1);
    if (n)
      rows.push_back({(i + stop) / 2, n, -1, far_cap / 10000.});
    i = stop;
  }
  // Approximate core exclusion counts by conditional means only during
  // proposals. Retain distinct actual heights near all local hinge thresholds.
  int Hsaved = upper_bound(g.h.begin(), g.h.end(), 60000) - g.h.begin();
  vector<vector<float>> saved(rows.size());
  vector<double> fut(H), next(H), dist(H), newdist(H);
  dist[0] = 1;
  auto load = [&](int p, int i) {
    double h = g.h[i], exc = 0;
    for (long long pw = p; pw < K; pw *= p) {
      int j = (K - 1) / pw;
      // expected number of small divisors among h (rank from smooth-ish
      // numbers).
      double nm = min<double>(
          j, 1 + (h - 1) * (1 - exp(-log(j + 0.) / (1 + 0.85 * log(h + 1.)))));
      exc += nm / pw;
    }
    return max(0., h / (p - 1) - exc);
  };
  for (int ix = int(rows.size()) - 1; ix >= 0; ix--) {
    auto [p, n, id, da] = rows[ix];
    double c = 1 / (1 - da);
    if (id >= 0 && p >= low && p <= last)
      saved[ix].resize(Hsaved + 1);
    for (int j = 0; j < H; j++) {
      double h = g.h[j], z = load(p, j), b = 0, prob = (p - 1.) / p / p;
      for (int d = 2; d < 16 && prob > 1.e-16; d++, prob /= p)
        b += prob * (g.get(fut, j, d) - fut[j]);
      if (!saved[ix].empty() && j <= Hsaved)
        saved[ix][j] = float(b);
      double k = 1 / (1 - min(da, z));
      next[j] =
          fut[j] + n * max(c * max(0., z - da) + k * b, c * (z - da) + c * b);
    }
    fut.swap(next);
    if (p == 503) {
      ofstream f("grid_tmp_r3.dat", std::ios::binary);
      f.write((char *)fut.data(), fut.size() * sizeof(double));
    }
  }
  fprintf(stderr, "grid %d proposal score %.8f\n", H, fut[0]);
  // The early-gradient program consumes the true late continuation grid.
  for (int ix = 0; ix < int(pvals.size()); ix++) {
    auto [p, n, id, da] = rows[ix];
    double c = 1 / (1 - da);
    vector<pair<double, double>> line;
    double always = 0;
    fill(newdist.begin(), newdist.end(), 0);
    for (int j = 0; j < H; j++) {
      if (dist[j] < 1.e-26)
        continue;
      double z = load(p, j);
      double b = saved[ix].empty() ? 0
                 : j > Hsaved      ? saved[ix].back() * g.h[j] / g.h[Hsaved]
                                   : saved[ix][j];
      bool affine = (z >= da || z + b > 1);
      double k = affine ? c : 1 / (1 - z);
      if (!saved[ix].empty()) {
        double term = dist[j] * (z + b - 1);
        if (z + b >= 1 || z >= .5)
          always += term;
        else
          line.emplace_back(z, term);
      }
      newdist[j] += dist[j] * (1 - k / p);
      double prob = k * (p - 1.) / p / p;
      for (int d = 2; d < 16 && prob > 1.e-17; d++, prob /= p)
        g.put(newdist, j, d, dist[j] * prob);
    }
    dist.swap(newdist);
    if (!saved[ix].empty()) {
      sort(line.begin(), line.end(),
           [](auto u, auto v) { return u.first > v.first; });
      double best = .5;
      for (auto [z, term] : line) {
        if (always <= 0)
          break;
        always += term;
        best = z;
      }
      // if even at zero the slope is positive, select delta zero
      if (always > 0)
        best = 0;
      int change =
          round((best - da) * 10000 * (argc > 6 ? atof(argv[6]) : .65));
      pars[ix] = clamp(pars[ix] + change, 0, 5000);
    }
  }
  ofstream out(argv[3]);
  for (int i = 0; i < int(pars.size()); i++)
    out << pvals[i] << ' ' << pars[i] << '\n';
  out << 0 << ' ' << far_cap << '\n';
  return 0;
}
