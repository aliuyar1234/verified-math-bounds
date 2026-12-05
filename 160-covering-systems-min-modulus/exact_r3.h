#pragma once
#include "census_r3.h"
U census_gain(const DivCensus &census, const std::vector<int> &primes, int k,
              int p, int a, const std::vector<int> &caps) {
  using Profile = uint32_t;
  int j = (k - 1) / p;
  auto groups = census.groups(j, j / p);
  U sum = 0;
  for (auto &[bits, states] : groups) {
    // All h>=1024 have the same gain once the hinge exceeds every
    // possible exclusion. Even without saturation, truncation is a lower bound.
    std::map<std::pair<int, int>, U> dist{{{1, 0}, S}};
    for (int r : primes) {
      if (r >= p)
        break;
      if (r < 29)
        continue;
      int inc = __builtin_popcount(bits & ((Profile(1) << (j / r)) - 1));
      auto law = factor(r, caps[r]);
      std::map<std::pair<int, int>, U> out;
      for (auto [st, wt] : dist) {
        auto [h, l] = st;
        auto put = [&](int nh, int nl, U prob) {
          U x = prod(wt, prob, false);
          if (x)
            out[{nh, nl}] += x;
        };
        put(h, l, law.zeroLo);
        for (auto &f : law.terms)
          put(std::min(1024, h * f.d), l + inc, f.probLo);
      }
      dist.swap(out);
    }
    // Compute clipped affine sums over h separately for each exact lambda.
    std::map<int, std::map<int, U>> layers;
    for (auto [st, wt] : dist)
      layers[st.second][st.first] = wt;
    for (auto &[lambda, row] : layers) {
      std::vector<int> heights;
      std::vector<U> mass{0}, mom{0};
      for (auto [h, wt] : row) {
        heights.push_back(h);
        mass.push_back(add(mass.back(), wt));
        mom.push_back(add(mom.back(), narrow(W(wt) * h)));
      }
      for (auto [st, wt] : states) {
        auto [t, d1, d2] = st;
        U d = (d1 + lambda) * p + d2;
        W th = W(a) * (p - 1), td = W(t) * DEN;
        U bottom = down(th, td),
          top = down(th * p * p + W(d) * (p - 1) * DEN, td * p * p);
        auto i = std::upper_bound(heights.begin(), heights.end(), bottom) -
                 heights.begin();
        auto jh = std::upper_bound(heights.begin(), heights.end(), top) -
                  heights.begin();
        U mid = down(td * (mom[jh] - mom[i]) - th * (mass[jh] - mass[i]),
                     W(p - 1) * (DEN - a));
        U high =
            down(W(mass.back() - mass[jh]) * d * DEN, W(p) * p * (DEN - a));
        sum = add(sum, prod(wt, add(mid, high), false));
      }
    }
  }
  return sum;
}
