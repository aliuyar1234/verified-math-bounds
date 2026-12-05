// Exact global minimization of a finite initial-stage certificate over all
// nine-prime orders. The suffix scalar law depends only on the set of primes.
int optimize_order(int argc, char **argv) {
  int k = argc > 1 ? std::atoi(argv[1]) : 13810;
  U cutoff = argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 1000000000;
  std::vector<int> core = {2, 3, 5, 7, 11, 13, 17, 19, 23};
  std::vector<int> caps(24);
  std::array<int, 9> a = {0, 0, 0, 0, 8, 17, 48, 70, 100};
  for (size_t j = 0; j < core.size(); j++)
    caps[core[j]] = a[j];
  constexpr int end = 511;
  std::array<U, 512> value;
  std::array<int, 512> last{};
  value.fill(UINT64_MAX);
  value[0] = 0;
  U natural = 0;
  for (int mask = 0; mask < end; mask++) {
    std::vector<int> old;
    for (int j = 0; j < 9; j++)
      if (mask & (1 << j))
        old.push_back(core[j]);
    for (int j = 0; j < 9; j++)
      if (!(mask & (1 << j))) {
        int next = mask | (1 << j);
        U cost = small_loss(k, core[j], caps[core[j]], old, caps, cutoff);
        U v = add(value[mask], cost);
        if (v < value[next]) {
          value[next] = v;
          last[next] = j;
        }
        if (mask == (1 << j) - 1)
          natural = add(natural, cost);
      }
  }
  std::vector<int> order;
  for (int mask = end; mask;) {
    int j = last[mask];
    order.push_back(core[j]);
    mask ^= 1 << j;
  }
  std::reverse(order.begin(), order.end());
  std::cout << "cutoff " << k << " enumeration_limit " << cutoff << " natural "
            << natural << " minimum " << value[end] << " denominator " << S
            << " order";
  for (int p : order)
    std::cout << " " << p;
  std::cout << "\n";
  return 0;
}
