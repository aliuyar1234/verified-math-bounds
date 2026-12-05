#pragma once
// Extend the finite scalar calculation with blocks of primes. D=2 lands
// exactly on the existing dyadic grid. Rare exponents and the binomial tail
// are charged at their full first moment.
U certified_extension_r3(Vec hist, W m3, const std::vector<int> &before,
                         U &finite_extension, U &extended_infinite,
                         U &tail_index) {
  constexpr int top = 100000000, Kmax = 8;
  constexpr U cubic_scale = 1024;
  auto primes = sieve(top);
  auto it = std::upper_bound(primes.begin(), primes.end(), before.back());
  while (it != primes.end()) {
    int a = *it;
    auto stop = std::upper_bound(it, primes.end(), a + a / 80);
    int n = int(stop - it);
    if (W(141) * n >= U(10) * (a - 1))
      throw std::runtime_error("wide far block");
    // Distribute weighted upper mass on product=2^k. For terms with a
    // different configuration, bound their total weighted mass separately.
    // A Bernoulli cycle activates with probability 2/r; D>2 has weight
    // E[D;D>2]=2/r^2*(3+1/(r-1)). Full weighted factors are <=1+2/(a-1).
    U full = up(W(S) * (a - 1), U(a - 1) - 2 * n);
    U one_big = up(W(full) * n * 2 * (3 * U(a - 1) + 1), W(a) * a * (a - 1));
    // On the rest, D=1 or 2. At least Kmax+1 activations have weighted
    // mass bounded by a union over (Kmax+1)-subsets, times the full product.
    U many = full;
    for (int j = 1; j <= Kmax + 1; j++)
      many = up(W(many) * 4 * n, W(a) * j);
    U z = 0;
    for (U x : hist)
      z = add(z, x);
    Vec nxt(hist.size());
    std::array<U, Kmax + 1> w{};
    // Use the ordinary product zero atom at the LARGEST prime for the
    // identified block, then an upper odds ratio at the SMALLEST prime.
    U base = up(W(S) * (*(stop - 1) - 2), *(stop - 1));
    U zero = S, power = base;
    for (int e = n; e; e /= 2) {
      if (e % 2)
        zero = prod(zero, power, true);
      power = prod(power, power, true);
    }
    w[0] = zero;
    for (int j = 1; j <= Kmax; j++)
      w[j] = j > n ? 0 : up(W(w[j - 1]) * (n - j + 1) * 4, W(j) * (a - 2));
    int end = hist.size() - 1;
    for (int j = 0; j <= end; j++)
      if (hist[j]) {
        for (int k = 0; k <= Kmax; k++)
          nxt[std::min(end, j + 32 * k)] =
              add(nxt[std::min(end, j + 32 * k)], prod(hist[j], w[k], true));
      }
    nxt[end] = add(nxt[end], prod(z, add(one_big, many), true));
    hist.swap(nxt);
    // Store finite loss in a separate accumulator; all terms are positive.
    U row = loss(hist, a, 5000);
    // Reuse a signed-free wide accumulator below.
    m3 = (m3 * 10 * (a - 1) + (10 * U(a - 1) - 141 * n) - 1) /
         (10 * U(a - 1) - 141 * n);
    it = stop;
    // The accumulator is local to this invocation.
    finite_extension = add(finite_extension, narrow(W(n) * row));
  }
  U J = primes.size();
  tail_index = J;
  // The R1 bound p_j-1 >=14j remains valid at the extended endpoint.
  U rest =
      up(W(S) * 320 * m3, W(cubic_scale) * 27 * 14 * 14 * (280 - 141) * J * J);
  extended_infinite = rest;
  return add(finite_extension, rest);
}
