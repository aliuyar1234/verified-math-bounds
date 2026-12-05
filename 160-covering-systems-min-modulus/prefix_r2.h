#pragma once
// Directed intervals for the exact support polynomial. The support family is
// the set of uniform prime coordinates in the initial block.
U prefix_union(int k, const std::vector<int> &block) {
  const size_t n = size_t(1) << block.size();
  Vec wl(n), wh(n), ql(n), qh(n);
  for (size_t mask = 1; mask < n; mask++) {
    U den = 1;
    for (size_t j = 0; j < block.size(); j++)
      if (mask & (1U << j))
        den *= block[j] - 1;
    wl[mask] = S / den;
    wh[mask] = up(S, den);
  }
  for (int d = 2; d < k; d++) {
    int t = d;
    size_t mask = 0;
    for (size_t j = 0; j < block.size(); j++)
      if (t % block[j] == 0) {
        mask |= 1U << j;
        do {
          t /= block[j];
        } while (t % block[j] == 0);
      }
    if (t == 1) {
      U x = up(S, d);
      wl[mask] = wl[mask] > x ? wl[mask] - x : 0;
      wh[mask] -= S / d;
    }
  }
  ql[0] = qh[0] = S;
  for (size_t mask = 1; mask < n; mask++) {
    size_t rest = mask & (mask - 1), bit = mask ^ rest;
    U lo = ql[rest], hi = qh[rest];
    for (size_t j = rest;; j = (j - 1) & rest) {
      U u = prod(wh[j | bit], qh[rest ^ j], true);
      if (u >= lo)
        throw std::runtime_error("support positivity not certified");
      lo -= u;
      hi -= prod(wl[j | bit], ql[rest ^ j], false);
      if (!j)
        break;
    }
    ql[mask] = lo;
    qh[mask] = std::min(S, hi);
  }
  return S - ql.back();
}
