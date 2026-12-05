#pragma once
// Scalar exclusion credit evaluated on a single (product, extra-count) law.
U integer_gain(const std::map<State, U> &groups, const Vec &v, int p, int a) {
  const size_t n = v.size();
  std::vector<W> mass(n + 1), moment(n + 1);
  for (size_t h = 0; h < n; h++) {
    mass[h + 1] = mass[h] + v[h];
    moment[h + 1] = moment[h] + W(h) * v[h];
  }
  U answer = 0;
  for (auto [st, wt] : groups) {
    auto [t, d1, d2] = st;
    U d = p * d1 + d2;
    W bottom = W(a) * (p - 1), divisor = W(t) * DEN;
    size_t i = std::min(W(n), bottom / divisor + 1);
    size_t j = std::min(
        W(n), (bottom * p * p + W(d) * (p - 1) * DEN) / (divisor * p * p) + 1);
    U mid =
        down(divisor * (moment[j] - moment[i]) - bottom * (mass[j] - mass[i]),
             W(p - 1) * (DEN - a));
    U high = down((mass[n] - mass[j]) * d * DEN, W(p) * p * (DEN - a));
    answer = add(answer, prod(wt, add(mid, high), false));
  }
  return answer;
}
U unified_gain(const std::vector<Base> &nodes, const std::vector<int> &smooth,
               const std::vector<int> &primes, int k, int p, int a,
               const std::vector<int> &caps) {
  int j = (k - 1) / p, j2 = j / p, small = j / 29;
  if (small >= 32)
    throw std::runtime_error("profile size");
  using Profile = uint32_t;
  std::map<Profile, std::map<State, U>> groups;
  for (auto v : nodes) {
    Profile bits = 0;
    int d1 = 0, d2 = 0;
    for (int d : smooth) {
      if (d > j)
        break;
      if (v.n % d == 0) {
        ++d1;
        d2 += d <= j2;
        if (d <= small)
          bits |= Profile(1) << (d - 1);
      }
    }
    groups[bits][{v.tau, d1, d2}] += v.weight;
  }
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
