// A second lower estimate retains the identity of small excluded divisors.
// Every lower state couples to the original sample by truncating positive
// exponents and the product. The core credit can therefore be kept unchanged.
U exact_rough_credit(const std::vector<Base> &nodes,
                     const std::vector<int> &smooth,
                     const std::vector<int> &primes, int K, int p, int a,
                     const std::vector<int> &caps) {
  int h1 = (K - 1) / p, h2 = h1 / p, small = h1 / 29;
  if (p <= 29 || small == 0)
    return 0;
  if (small >= 32)
    throw std::runtime_error("divisor profile too wide");
  using Profile = uint32_t;
  std::map<Profile, std::map<State, U>> groups;
  for (auto n : nodes) {
    Profile bits = 0;
    int d1 = 0, d2 = 0;
    for (int d : smooth) {
      if (d > h1)
        break;
      if (n.n % d == 0) {
        ++d1;
        d2 += (d <= h2);
        if (d <= small)
          bits |= Profile(1) << (d - 1);
      }
    }
    groups[bits][{n.tau, d1, d2}] += n.weight;
  }
  U total = 0;
  for (auto &profile : groups) {
    std::map<std::pair<int, int>, U> dist{{{1, 0}, S}};
    for (int r : primes) {
      if (r >= p)
        break;
      if (r < 29)
        continue;
      int j = h1 / r;
      int extra = __builtin_popcount(profile.first & ((Profile(1) << j) - 1));
      U cap = DEN - caps[r];
      U m[5] = {0, down(W(S) * (U(r) * cap - DEN), U(r) * cap),
                down(W(S) * DEN * (r - 1), W(cap) * r * r),
                down(W(S) * DEN * (r - 1), W(cap) * r * r * r),
                down(W(S) * DEN, W(cap) * r * r * r)};
      std::map<std::pair<int, int>, U> next;
      for (auto [state, mass] : dist)
        for (int d = 1; d <= 4; d++) {
          U part = prod(mass, m[d], false);
          if (!part)
            continue;
          int h = std::min(512, state.first * d),
              lambda = std::min(128, state.second + (d > 1 ? extra : 0));
          auto &cell = next[{h, lambda}];
          cell = add(cell, part);
        }
      dist.swap(next);
    }
    for (auto [st, wt] : profile.second) {
      auto [t, d1, d2] = st;
      U sum = 0;
      W deducted = (W(a) * p * p + W(DEN) * (d1 * p + d2)) * (p - 1);
      for (auto [pair, prob] : dist) {
        auto [h, lambda] = pair;
        if (!lambda)
          continue;
        W full = W(t) * h * p * p * DEN;
        if (full <= deducted)
          continue;
        W amount = std::min(full - deducted, W(lambda) * DEN * (p - 1) * p);
        sum = add(sum, down(amount * prob, W(p - 1) * p * p * (DEN - a)));
      }
      total = add(total, prod(wt, sum, false));
    }
  }
  return total;
}
