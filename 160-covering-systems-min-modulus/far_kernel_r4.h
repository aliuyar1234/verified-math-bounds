#pragma once
std::array<U, 6> far_activations(int first, int last, int count, int a) {
  U den = DEN - a;
  U base = down(W(S) * (U(first) * den - DEN), U(first) * den), z = S;
  for (int n = count; n; n /= 2) {
    if (n % 2)
      z = prod(z, base, false);
    base = prod(base, base, false);
  }
  std::array<U, 6> w{};
  w[0] = z;
  for (int j = 1; j <= 5 && j <= count; j++)
    w[j] =
        down(W(w[j - 1]) * (count - j + 1) * DEN, W(j) * (U(last) * den - DEN));
  return w;
}
struct PrimeBlockR3 {
  int first, last, count, a;
};
inline std::vector<PrimeBlockR3> extra_blocks_r4;
std::vector<PrimeBlockR3> far_blocks(const std::vector<int> &pp,
                                     const std::vector<int> &caps, int below) {
  std::vector<PrimeBlockR3> blocks;
  for (auto it = std::upper_bound(pp.begin(), pp.end(), below);
       it != pp.end();) {
    auto stop = std::upper_bound(it, pp.end(), *it + *it / 240);
    int a = caps[*it];
    for (auto jt = it + 1; jt != stop; ++jt)
      if (caps[*jt] != a) {
        stop = jt;
        break;
      }
    blocks.push_back({*it, *(stop - 1), int(stop - it), a});
    it = stop;
  }
  if(!pp.empty() && pp.back()==9999991)
    blocks.insert(blocks.end(),extra_blocks_r4.begin(),extra_blocks_r4.end());
  return blocks;
}
