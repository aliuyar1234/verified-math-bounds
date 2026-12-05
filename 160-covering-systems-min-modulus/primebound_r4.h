#pragma once
// Base interval for the elementary binomial induction in R3_REPORT.md.
// Verify 14*pi(n)<=n-1 from 10^8 through 2^29. Each segment ends with
// an upper count that is checked against its left endpoint.
void prime_index_r4(const std::vector<int> &base_primes, U at_start) {
  constexpr int start = 300000000, stop = 2 * start, span = 1 << 19;
  U count = at_start;
  if (14 * count > start - 1)
    throw std::runtime_error("prime index base");
  for (int lo = start + 1; lo <= stop; lo += span) {
    int hi = std::min(stop, lo + span - 1);
    std::vector<unsigned char> composite((hi - lo) / 2 + 1);
    for (int p : base_primes) {
      if (p == 2)
        continue;
      if (U(p) * p > U(hi))
        break;
      int first = std::max(p * p, ((lo + p - 1) / p) * p);
      if (first % 2 == 0)
        first += p;
      for (int m = first; m <= hi; m += 2 * p)
        composite[(m - lo) / 2] = 1;
    }
    count += std::count(composite.begin(), composite.end(), 0);
    if (14 * count > U(lo - 1))
      throw std::runtime_error("prime index segment");
  }
}
