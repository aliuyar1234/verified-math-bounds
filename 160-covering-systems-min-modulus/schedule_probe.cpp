// Exploratory size-biased importance sampling. Only exact-verifier outputs
// certify bounds.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>
using namespace std;
struct RNG {
  uint64_t s = 18315477343ULL;
  double roll() {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return double(s >> 11) * 0x1p-53;
  }
};
int main(int argc, char **argv) {
  int N = argc > 1 ? atoi(argv[1]) : 200000,
      K = argc > 2 ? atoi(argv[2]) : 14000;
  int P = 3000000;
  vector<unsigned char> mark(P + 1, 1);
  vector<int> ps;
  for (int i = 2; i <= P; i++)
    if (mark[i]) {
      ps.push_back(i);
      if (i <= P / i)
        for (int j = i * i; j <= P; j += i)
          mark[j] = 0;
    }
  vector<int> knots = {23,  29,  37,   47,   73,   113,  179,
                       307, 503, 1009, 2017, 5003, 16001};
  vector<double> ds = {.01,  .03,  .037, .074, .142, .19, .235,
                       .295, .327, .37,  .39,  .41,  .415};
  vector<double> caps(ps.size()), mean(ps.size()), haz(ps.size() + 1);
  double f = 1;
  for (int i = 0; i < ps.size(); i++) {
    int p = ps[i];
    double d = 0;
    if (p <= 23) {
      if (p >= 11)
        d = p == 11   ? .0008
            : p == 13 ? .0017
            : p == 17 ? .0048
            : p == 19 ? .007
                      : .01;
    } else {
      int k = 1;
      while (k + 1 < knots.size() && knots[k] < p)
        k++;
      d = p > knots.back()
              ? ds.back()
              : ds[k - 1] + (ds[k] - ds[k - 1]) * (p - knots[k - 1]) /
                                (knots[k] - knots[k - 1]);
    }
    caps[i] = 1 / (1 - d);
    mean[i] = f;
    f *= 1 + caps[i] / (p - 1);
    double zero = (1 - caps[i] / p) / (1 + caps[i] / (p - 1));
    haz[i + 1] = haz[i] - log(zero);
  }
  vector<int> keep;
  for (int i = 0; i < ps.size();) {
    keep.push_back(i);
    i += (ps[i] < 2500 ? 1 : max(1, i / 80));
  }
  int maxprime = 997;
  vector<vector<double>> hist(
      int(upper_bound(ps.begin(), ps.end(), maxprime) - ps.begin()),
      vector<double>(1002));
  vector<double> deriv1(ps.size());
  vector<double> grad(knots.size());
  RNG rng;
  double avg = 0, avg2 = 0;
  for (int sim = 0; sim < N; sim++) {
    vector<pair<int, int>> active;
    double event = -log(1 - rng.roll());
    while (event < haz.back()) {
      int i = int(upper_bound(haz.begin(), haz.end(), event) - haz.begin()) - 1;
      int p = ps[i];
      // Preserve the proposal stream that generated the archived integer table.
      (void)rng.roll();
      double z = rng.roll();
      int d = 2;
      double w = 2. * (p - 1) * (p - 1) / (p * (2. * p - 1));
      while (z > w && d < 80) {
        z -= w;
        w = w * (d + 1) / d / p;
        d++;
      }
      active.push_back({i, d});
      event = haz[i + 1] - log(1 - rng.roll());
    }
    vector<int> small = {1};
    double tau = 1;
    int ai = 0;
    vector<double> term(keep.size()), direct(keep.size());
    for (int j = 0; j < keep.size(); j++) {
      int i = keep[j], p = ps[i];
      while (ai < active.size() && active[ai].first < i) {
        auto [idx, d] = active[ai++];
        int q = ps[idx];
        tau *= d;
        if (q <= K / 29) {
          int old = small.size();
          for (int k = 0; k < old; k++) {
            int s = small[k];
            for (int e = 1; e < d && s <= (K / 29) / q; e++) {
              s *= q;
              small.push_back(s);
            }
          }
        }
      }
      if (p < 29)
        continue;
      double C = 0;
      if (p < K) {
        for (int s : small) {
          if (s * p < K)
            C += 1. / p;
          if (1LL * s * p * p < K)
            C += 1. / (p * p);
        }
      }
      double Z = tau / (p - 1) - C, c = caps[i];
      int count = (j + 1 < keep.size() ? keep[j + 1] : ps.size()) - i;
      term[j] = max(0., 1 + c * (Z - 1)) * mean[i] / tau * count;
      if (p <= maxprime && Z >= 0 && Z < 1)
        hist[i][min(1000, int(Z * 1000))] += (1 - Z) * mean[i] / tau;
      if (Z > 1 - 1 / c)
        direct[j] = (Z - 1) * mean[i] / tau * count;
    }
    double suffix = 0;
    ai = active.size() - 1;
    for (int j = keep.size() - 1; j >= 0; j--) {
      int i = keep[j], next = j + 1 < keep.size() ? keep[j + 1] : ps.size();
      int hits = 0;
      while (ai >= 0 && active[ai].first >= i) {
        hits++;
        ai--;
      }
      int p = ps[i];
      if (p >= 29) {
        double c = caps[i];
        double score = hits / c - (next - i - hits) / (p - c);
        double deriv = (direct[j] + score * suffix) * c * c;
        deriv1[i] += deriv / (c * c);
        int k = 1;
        while (k + 1 < knots.size() && knots[k] < p)
          k++;
        double w = p >= knots.back()
                       ? 1.
                       : double(p - knots[k - 1]) / (knots[k] - knots[k - 1]);
        grad[k] += w * deriv;
        grad[k - 1] += (1 - w) * deriv;
      }
      suffix += term[j];
    }
    avg += suffix;
    avg2 += suffix * suffix;
  }
  ofstream entries(argc > 3 ? argv[3] : "schedule_proposal.txt");
  for (int i = 0; ps[i] <= maxprime; i++)
    if (ps[i] >= 29) {
      double de = 1 - 1 / caps[i];
      int current = int(1000 * de), target = current;
      double der = deriv1[i];
      if (der < 0) {
        while (target < 500 && der < 0) {
          der += hist[i][target];
          target++;
        }
      } else {
        while (target > 0 && der > 0) {
          target--;
          der -= hist[i][target];
        }
      }
      double value = de + .7 * (target / 1000. - de);
      value = max(de - .045, min(de + .045, value));
      entries << ps[i] << " " << int(10000 * value + .5) << "\n";
    }
  printf("exploratory scalar suffix %.6f se %.6f\n", avg / N,
         sqrt((avg2 / N - avg / N * avg / N) / N));
  for (int j = 0; j < knots.size(); j++)
    printf("%d %.4f %.5f\n", knots[j], ds[j], grad[j] / N);
}
