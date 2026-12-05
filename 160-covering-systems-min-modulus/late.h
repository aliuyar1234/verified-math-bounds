// Forward differences of a hinge propagate through positive kernels. Values
// here use a lower fixed-point scale distinct from the main probability scale.
constexpr int last_joint_prime = 63541, saved_heights = 1024;
constexpr U slope_scale = U(1) << 40;
using SlopeTable = std::map<int, Vec>;
SlopeTable late_slopes(const std::vector<int> &primes,
                       const std::vector<int> &caps, int k) {
  constexpr int bound = 4096;
  Vec future(bound + 1), next(bound + 1);
  SlopeTable saved;
  for (auto it =
           std::upper_bound(primes.begin(), primes.end(), last_joint_prime);
       it != primes.begin();) {
    int p = *--it;
    if (p < 29)
      break;
    int a = caps[p];
    auto law = factor(p, a);
    Vec row(saved_heights + 1);
    for (int h = 1; h <= saved_heights; h++)
      row[h] = std::min(S, down(W(future[h]) * S, W(slope_scale) * (p - 1)));
    saved.emplace(p, std::move(row));
    U forbidden = (k - 1) / p + int((k - 1) / p / p != 0);
    U threshold = U(a) * (p - 1) + DEN * forbidden;
    for (int h = 1; h <= bound; h++) {
      W val = W(future[h]) * law.zeroLo;
      for (auto &t : law.terms) {
        int dest = t.d * h;
        U lower =
            dest <= bound ? future[dest] : down(W(future[bound]) * dest, bound);
        val += W(t.probLo) * lower;
      }
      U current = 0;
      if (p >= 1009 && U(2 * h) * DEN > threshold)
        current = down(W(slope_scale) *
                           std::min(U(h) * DEN, U(2 * h) * DEN - threshold),
                       W(p - 1) * (DEN - a));
      next[h] = add(current, down(val, S));
    }
    future.swap(next);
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
                 prod(delta, std::min(slope[h], down(W(S) * (DEN - a), DEN)),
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
