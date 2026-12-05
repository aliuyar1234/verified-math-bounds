#pragma once
// A positive lower bound for the decrease from using the smaller conditional
// density on fibres on which the sieve already removes every covered point.
std::array<U, 216> future_slope(const std::vector<int> &primes,
                                const std::vector<int> &caps, int p, int K) {
  constexpr int maxh = 215, maxw = 10, last = 8000;
  std::array<U, maxh + 1> future{};
  std::array<U, maxw + 1> distribution{};
  distribution[0] = S;
  for (int q : primes) {
    if (q <= p)
      continue;
    if (q > (p < 29 ? last : 502))
      break;
    int a = caps[q];
    U cutoff1 = (K - 1) / q, cutoff2 = cutoff1 / q;
    U forbidden = cutoff1 + int(cutoff2 != 0),
      mixed = (K - 1) / p / q + int((K - 1) / p / q / q != 0);
    U threshold = (U(a) * (q - 1) + DEN - 1) / DEN;
    if (q >= 29)
      for (int h = 1; h <= maxh; h++) {
        W contribution = 0;
        for (int w = 0; w <= maxw; w++) {
          U v = U(h) << w;
          U already = std::min(v, forbidden);
          if (p >= 29) {
            U from_prefix = std::min(U(h), cutoff1) +
                            w * std::min(U(h), U((K - 1) / p / q)) +
                            int(cutoff2 != 0);
            already = std::min(already, from_prefix);
          }
          U penalty = mixed + already + threshold;
          if (v > mixed && 2 * v > penalty)
            contribution +=
                W(distribution[w]) * std::min(v - mixed, 2 * v - penalty);
        }
        future[h] = add(future[h],
                        down(contribution * DEN, W(p) * (q - 1) * (DEN - a)));
      }
    auto law = factor(q, a);
    U yes = down(W(S) * DEN, W(q) * (DEN - a));
    for (int w = maxw; w >= 0; --w)
      distribution[w] = add(prod(distribution[w], law.zeroLo, false),
                            w ? prod(distribution[w - 1], yes, false) : 0);
  }
  return future;
}
struct ShortRow {
  int q, a, h1, h2, mixed, old_mixed;
  std::array<U, 11> mass;
};
std::vector<ShortRow> short_rows(const std::vector<int> &primes,
                                 const std::vector<int> &caps, int p, int K) {
  std::array<U, 11> mass{};
  mass[0] = S;
  std::vector<ShortRow> rows;
  for (int q : primes) {
    if (q <= p)
      continue;
    if (q >= 503)
      break;
    int j = (K - 1) / q;
    rows.push_back({q, caps[q], j, j / q, j / p, j / 29, mass});
    const auto law = factor(q, caps[q]);
    U yes = down(W(S) * DEN, W(q) * (DEN - caps[q]));
    for (int w = 10; w >= 0; --w)
      mass[w] = add(prod(mass[w], law.zeroLo, false),
                    w ? prod(mass[w - 1], yes, false) : 0);
  }
  return rows;
}
U profiled_response(const std::vector<ShortRow> &rows, int p, int h, int mult,
                    const std::vector<int> &count) {
  U sum = 0;
  int old = 0;
  for (int z = mult; z > 1; z /= 2)
    old++;
  for (auto &row : rows) {
    U q = row.q, den = q * q * DEN;
    U mixed = (q - 1) * q * DEN * count[row.mixed];
    U pre = (q - 1) * DEN *
            (q * (count[row.h1] + old * count[row.old_mixed]) + count[row.h2]);
    W value = 0;
    for (int w = 0; w <= 10; w++) {
      U v = (U(h) << w) * den;
      U excluded = pre + w * mixed;
      U expense = std::min(v, excluded) + mixed + U(row.a) * (q - 1) * q * q;
      if (v > mixed && 2 * v > expense)
        value += W(row.mass[w]) * std::min(v - mixed, 2 * v - expense);
    }
    sum = add(sum, down(value, W(p - 1) * (q - 1) * (DEN - row.a) * q * q));
  }
  return sum;
}
U conditional_credit(const std::vector<int> &primes,
                     const std::vector<int> &caps, int p, int K,
                     const std::vector<Base> &nodes,
                     const std::vector<int> &smooth, const Vec &common,
                     const Vec &late) {
  constexpr int maxh = 215;
  auto future = future_slope(primes, caps, p, K);
  for (int h = 1; h <= maxh; h++)
    future[h] = add(future[h], late[h]);
  int a = caps[p], h1 = (K - 1) / p, h2 = h1 / p;
  auto rows = short_rows(primes, caps, p, K);
  U result = 0;
  for (auto node : nodes) {
    if (node.tau > maxh)
      continue;
    int d1 = 0, d2 = 0;
    for (int d : smooth) {
      if (d > h1)
        break;
      if (node.n % d == 0) {
        ++d1;
        d2 += d <= h2;
      }
    }
    std::vector<int> profile;
    if (node.n <= 25000) {
      profile.resize(h1 + 1);
      for (int d = 1; d <= h1; d++)
        profile[d] = profile[d - 1] + (node.n % d == 0);
    }
    U conditional = 0;
    for (int mult = 1; mult * node.tau <= maxh; mult++)
      if (common[mult]) {
        int h = node.tau * mult;
        U den = U(p - 1) * p * p;
        U excluded = U(p - 1) * (d1 * p + d2);
        U raw = U(h) * p * p;
        U z = raw > excluded ? raw - excluded : 0;
        if (W(z) * DEN >= W(a) * den)
          continue;
        // Delta = c - 1/(1-z); cancellation before division.
        U delta =
            down(W(S) * (W(a) * den - W(DEN) * z), W(DEN - a) * (den - z));
        U slope = future[h];
        if (!profile.empty() && mult <= 32)
          slope = std::max(slope, add(late[h], profiled_response(
                                                   rows, p, h, mult, profile)));
        U credit =
            prod(delta, std::min(slope, down(W(S) * (den - z), den)), false);
        conditional = add(conditional, prod(common[mult], credit, false));
      }
    result = add(result, prod(node.weight, conditional, false));
  }
  return result;
}
void common_evolve(Vec &v, int p, int a) {
  auto ref = factor(p, a), uniform = factor(p, 0);
  Vec next(v.size());
  for (size_t h = 1; h < v.size(); h++)
    if (v[h]) {
      next[h] = add(next[h], prod(v[h], ref.zeroLo, false));
      for (const auto &term : uniform.terms) {
        if (h * term.d >= v.size())
          break;
        next[h * term.d] =
            add(next[h * term.d], prod(v[h], term.probLo, false));
      }
    }
  v.swap(next);
}
