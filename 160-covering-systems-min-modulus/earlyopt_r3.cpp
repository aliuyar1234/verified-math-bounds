#define main late_main_r3
#include "optimize_r3.cpp"
#undef main
#include <cstdint>
#include <map>
#include <thread>
struct Rand {
  uint64_t state = 124908753ULL;
  double roll() {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return double(state >> 11) * 0x1p-53;
  }
};
struct Core {
  int h;
  array<unsigned short, 460> counts;
  bool operator<(const Core &b) const {
    return h != b.h ? h < b.h : counts < b.counts;
  }
};
struct Marg {
  double z, v;
};
int main(int argc, char **argv) {
  if (argc < 5)
    return 2;
  int N = atoi(argv[1]), K = 13278;
  double relax = atof(argv[4]);
  Grid g;
  ifstream grid("grid_tmp_r3.dat", ios::binary);
  vector<double> suffix(g.h.size());
  grid.read((char *)suffix.data(), suffix.size() * sizeof(double));
  if (!grid)
    return 3;
  ifstream s(argv[2]);
  vector<int> ps, as;
  int p, a;
  int far_cap = 4180;
  while (s >> p >> a) {
    if (p == 0) {
      far_cap = a;
      break;
    }
    ps.push_back(p);
    as.push_back(a);
  }
  int P = lower_bound(ps.begin(), ps.end(), 503) - ps.begin();
  Rand rng;
  map<Core, double> samples;
  double cm = 1;
  for (int i = 0; i < 9; i++)
    cm *= 1 + 10000. / (10000 - as[i]) / (ps[i] - 1);
  for (int j = 0; j < N; j++) {
    int h = 1;
    vector<int> divs{1};
    for (int i = 0; i < 9; i++) {
      int p = ps[i];
      double c = 10000. / (10000 - as[i]), m = 1 + c / (p - 1);
      double prob = (1 - c / p) / m, z = rng.roll();
      int d = 1;
      if (z > prob) {
        z -= prob;
        d = 2;
        prob = 2 * c * (p - 1.) / p / p / m;
        while (z > prob && d < 80) {
          z -= prob;
          prob = prob * (d + 1) / d / p;
          d++;
        }
        h *= d;
        int sz = divs.size();
        for (int k = 0; k < sz; k++) {
          int u = divs[k];
          for (int e = 1; e < d && u <= 459 / p; e++) {
            u *= p;
            divs.push_back(u);
          }
        }
      }
    }
    Core v{h, {}};
    for (auto u : divs)
      v.counts[u] = 1;
    for (int u = 1; u < 460; u++)
      v.counts[u] += v.counts[u - 1];
    samples[v] += cm / (N * h);
  }
  vector<pair<Core, double>> vec(samples.begin(), samples.end());
  int jobs = 6;
  vector<vector<vector<double>>> grad(
      jobs, vector<vector<double>>(P, vector<double>(5002)));
  auto run = [&](int worker) {
    constexpr int H = 96;
    using Row = array<double, H + 1>;
    vector<Row> z(P), b(P), val(P + 1);
    for (int ix = worker; ix < int(vec.size()); ix += jobs) {
      auto &[node, wt] = vec[ix];
      for (int w = 1; w <= H; w++) {
        double h = node.h * double(w);
        auto it = lower_bound(g.h.begin(), g.h.end(), h);
        int j = it - g.h.begin();
        if (j == 0)
          val[P][w] = suffix[0];
        else if (j == int(g.h.size()))
          val[P][w] = h / g.h.back() * suffix.back();
        else
          val[P][w] = suffix[j - 1] + (suffix[j] - suffix[j - 1]) *
                                          (h - g.h[j - 1]) /
                                          (g.h[j] - g.h[j - 1]);
      }
      for (int i = P - 1; i >= 9; i--) {
        int q = ps[i], j = (K - 1) / q, j2 = j / q;
        double d = as[i] / 10000., c = 1 / (1 - d);
        double av = 0, prob = 0;
        for (int u = 9; u < i; u++) {
          int r = ps[u];
          double t = 1. / (r * (1 - as[u] / 10000.));
          av += t * node.counts[j / r];
          prob += t;
        }
        av = prob ? av / prob : 0;
        for (int w = 1; w <= H; w++) {
          double h = node.h * double(w), extra = (w == 1   ? 0
                                                  : w == 2 ? 1
                                                  : w == 3 ? 1
                                                           : log2(w)) *
                                                 av;
          z[i][w] = max(0., h / (q - 1) - (node.counts[j] + extra) / q -
                                node.counts[j2] / double(q * q));
          double pr = (q - 1.) / q / q, base = val[i + 1][w], B = 0;
          for (int m = 2; m <= 9; m++, pr /= q) {
            int v = m * w;
            double f = v <= H ? val[i + 1][v] : val[i + 1][H] * v / H;
            B += pr * (f - base);
          }
          b[i][w] = B;
          double kap = 1 / (1 - min(d, z[i][w]));
          val[i][w] = base + max(c * max(0., z[i][w] - d) + kap * B,
                                 c * (z[i][w] - d) + c * B);
        }
      }
      Row law{};
      law[1] = wt;
      for (int i = 9; i < P; i++) {
        int q = ps[i];
        double d = as[i] / 10000., c = 1 / (1 - d);
        Row next{};
        for (int w = 1; w <= H; w++)
          if (law[w] > 0) {
            double v = z[i][w], B = b[i][w];
            double der = law[w] * (v + B - 1);
            int ix =
                (v + B >= 1 || v >= .5) ? 5001 : max(0, int(round(v * 10000)));
            grad[worker][i][ix] += der;
            double kap = (v >= d || v + B >= 1) ? c : 1 / (1 - v);
            next[w] += law[w] * (1 - kap / q);
            double pr = kap * (q - 1.) / q / q;
            for (int m = 2; m <= 8; m++, pr /= q) {
              int v = w * m;
              if (v <= H)
                next[v] += law[w] * pr;
              else
                next[H] += law[w] * pr * v / H;
            }
          }
        law = next;
      }
    }
  };
  vector<thread> pool;
  for (int w = 0; w < jobs; w++)
    pool.emplace_back(run, w);
  for (auto &t : pool)
    t.join();
  for (int i = 9; i < P; i++) {
    double acc = 0;
    int q = 5000;
    for (int j = 5001; j >= 0; j--) {
      for (int w = 0; w < jobs; w++)
        acc += grad[w][i][j];
      q = min(5000, j);
      if (acc <= 0)
        break;
    }
    int old = as[i];
    as[i] = clamp(int(round(old + (q - old) * relax)), 0, 5000);
    if (i < 30)
      fprintf(stderr, "%d %d -> %d ideal %d\n", ps[i], old, as[i], q);
  }
  ofstream out(argv[3]);
  for (int i = 0; i < int(ps.size()); i++)
    out << ps[i] << ' ' << as[i] << '\n';
  out << 0 << ' ' << far_cap << '\n';
}
