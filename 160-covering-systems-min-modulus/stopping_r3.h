#pragma once
// A floor for the same padded continuation used as an upper comparison.
// Every old part supported entirely on future primes is compatible with every
// earlier fibre. Restrict its T recursion to the uniform kernel and finite sum.
U stopping_floor(const std::vector<int> &pp, const std::vector<int> &caps,
                 int k, int cutoff) {
  constexpr int H = 2048;
  Vec mass(H + 1);
  mass[1] = S;
  U total = 0;
  if (cutoff < 23 || k > (29 * 29 * 29))
    throw std::runtime_error("invalid stopping cutoff");
  auto begin = std::upper_bound(pp.begin(), pp.end(), cutoff);
  if (begin == pp.end())
    return 0;
  int least = *begin;
  for (auto it = begin; it != pp.end() && *it <= 5003; it++) {
    int p = *it, a = caps[p], j = (k - 1) / p, j2 = j / p;
    if (j >= least * least || j2 >= least)
      throw std::runtime_error("rough stop profile");
    U den = U(p - 1) * p * p;
    W contribution = 0;
    for (int h = 1; h <= H; h++)
      if (mass[h]) {
        int hits = rough_count_r3(h);
        int count =
            (j > 0) + (j >= least ? std::min(hits, int(it - begin)) : 0);
        U excl = U(p - 1) * (p * count + (j2 > 0));
        W raw = W(h) * p * p * DEN, th = W(excl) * DEN + W(a) * den;
        if (raw > th)
          contribution += W(mass[h]) * (raw - th);
      }
    total = add(total, down(contribution, W(den) * (DEN - a)));
    auto law = factor(p, 0);
    Vec next(H + 1);
    for (int h = 1; h <= H; h++)
      if (mass[h]) {
        next[h] = add(next[h], prod(mass[h], law.zeroLo, false));
        for (auto f : law.terms) {
          if (h * f.d > H)
            break;
          next[h * f.d] = add(next[h * f.d], prod(mass[h], f.probLo, false));
        }
      }
    mass.swap(next);
  }
  return total;
}
