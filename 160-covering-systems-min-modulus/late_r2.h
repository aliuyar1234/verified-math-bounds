#pragma once
// Forward differences of a hinge propagate through positive kernels. Values
// here use a lower fixed-point scale distinct from the main probability scale.
constexpr int last_joint_prime = 100003, saved_heights = 1024;
constexpr U slope_scale = U(1) << 40;
using SlopeTable = std::map<int, Vec>;
SlopeTable late_slopes(const std::vector<int> &primes,
                       const std::vector<int> &caps, int k,
                       int first_cost = 503, Vec *initial = nullptr) {
  // Store the nondecreasing lower bound (F(2h)-F(h))/h. Keeping a
  // separate grid for large h preserves rare large future products.
  std::vector<U> grid{0};
  for (U h = 1; h < (U(1) << 34); h += std::max(U(1), h / 48))
    grid.push_back(h);
  for (int h = 1; h <= saved_heights; h++)
    grid.push_back(h);
  std::sort(grid.begin(), grid.end());
  grid.erase(std::unique(grid.begin(), grid.end()), grid.end());
  const int count = grid.size();
  std::vector<std::array<int, 20>> index(count);
  for (int j = 1; j < count; j++)
    for (int d = 2; d < 20; d++)
      index[j][d] =
          int(std::upper_bound(grid.begin(), grid.end(), grid[j] * d) -
              grid.begin() - 1);
  Vec future(count), next(count);
  auto local = [&](U h, int p, int a) {
    U m = (k - 1) / p;
    U threshold = U(a) * (p - 1) + DEN * m;
    W nh = W(h) * DEN;
    if (2 * nh <= threshold)
      return U(0);
    return down(W(slope_scale) * std::min(nh, 2 * nh - threshold),
                W(h) * (p - 1) * (DEN - a));
  };
  auto end = std::upper_bound(primes.begin(), primes.end(), last_joint_prime);
  // Dropping intervening reference multipliers only lowers every doubling
  // increment. In the far range the schedule is constant.
  for (auto it = end; it != primes.end();) {
    auto stop = std::upper_bound(it, primes.end(), *it + *it / 100);
    int q = *(stop - 1), a = caps[q];
    if (caps[*it] != a)
      throw std::runtime_error("nonconstant far schedule");
    for (int j = 1; j < count; j++)
      future[j] = add(future[j], narrow(W(stop - it) * local(grid[j], q, a)));
    it = stop;
  }
  SlopeTable saved;
  for (auto it = end; it != primes.begin();) {
    int p = *--it;
    if (p < 29)
      break;
    int a = caps[p];
    auto law = factor(p, a);
    Vec row(saved_heights + 1);
    for (int h = 1; h <= saved_heights; h++)
      row[h] =
          std::min(S, down(W(future[h]) * h * S, W(slope_scale) * (p - 1)));
    if (!initial)
      saved.emplace(p, std::move(row));
    for (int j = 1; j < count; j++) {
      W value = W(future[j]) * law.zeroLo;
      for (auto &t : law.terms) {
        if (t.d >= 20)
          break;
        value += W(t.probLo) * t.d * future[index[j][t.d]];
      }
      next[j] = add(p >= first_cost ? local(grid[j], p, a) : 0, down(value, S));
    }
    future.swap(next);
  }
  if (initial) {
    initial->resize(saved_heights + 1);
    for (int h = 1; h <= saved_heights; h++)
      (*initial)[h] =
          narrow(std::min(W(32) * S, W(future[h]) * h * S / slope_scale));
  }
  return saved;
}
U late_credit(Vec &prefix, const Vec &slope, int p, int a, int k) {
  Vec next(prefix.size());
  auto full = factor(p, a), uniform = factor(p, 0);
  U result = 0;
  for (size_t h = 1; h < prefix.size(); h++)
    if (prefix[h]) {
      // Use zlo for the common transition, zhi for the local improvement.
      U den = U(p) * (p - 1), value = U(h) * p, cut = (p - 1) * U((k - 1) / p);
      U lo = value > cut ? value - cut : 0;
      U hi = value - (p < k ? U(p - 1) : 0);
      if (W(hi) * DEN < W(a) * den) {
        U delta =
            down(W(S) * (W(a) * den - W(DEN) * hi), W(DEN - a) * (den - hi));
        result = add(
            result,
            prod(prefix[h],
                 prod(delta, std::min(slope[h], down(W(S) * (den - hi), den)),
                      false),
                 false));
      }
      U cap = down(W(S) * DEN, DEN - a);
      if (W(lo) * DEN < W(a) * den)
        cap = down(W(S) * den, den - lo);
      next[h] = add(next[h], prod(prefix[h], full.zeroLo, false));
      U tilted = prod(prefix[h], cap, false);
      for (auto &d : uniform.terms) {
        if (h * d.d >= next.size())
          break;
        next[h * d.d] = add(next[h * d.d], prod(tilted, d.probLo, false));
      }
    }
  prefix.swap(next);
  return result;
}
