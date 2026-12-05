#pragma once
// Propagate size-weighted upper mass over a block of primes of constant cap.
// Keep zero and up to eight double multipliers exactly in the dyadic grid.
void hist_block(Vec &hist, int a, int b, int n, int cap) {
  constexpr int M = 8;
  U den = DEN - cap, lo = U(a), hi = U(b);
  U full = up(W(S) * den * (lo - 1), W(den) * (lo - 1) - W(DEN) * n);
  U big =
      up(W(full) * n * DEN * (3 * (lo - 1) + 1), W(den) * lo * lo * (lo - 1));
  U two_big = up(W(big) * n * DEN * (3 * (lo - 1) + 1),
                 W(2) * den * lo * lo * (lo - 1));
  U four = up(W(full) * n * DEN * (4 * (lo - 1) + 1),
              W(den) * lo * lo * lo * (lo - 1));
  U many = full;
  for (int j = 1; j <= M + 1; j++)
    many = up(W(many) * 2 * DEN * n, W(den) * lo * j);
  U base = up(W(S) * (den * hi - DEN), W(den) * hi), z = S;
  for (int m = n; m; m /= 2) {
    if (m % 2)
      z = prod(z, base, true);
    base = prod(base, base, true);
  }
  std::array<U, M + 1> w{};
  w[0] = z;
  for (int j = 1; j <= M && j <= n; j++)
    w[j] = up(W(w[j - 1]) * (n - j + 1) * 2 * DEN, W(j) * (den * lo - DEN));
  std::array<U, M + 1> three{};
  three[0] = up(W(z) * n * 3 * DEN, W(lo) * (den * lo - DEN));
  for (int j = 1; j <= M && j < n; j++)
    three[j] = up(W(three[j - 1]) * (n - j) * 2 * DEN, W(j) * (den * lo - DEN));
  Vec out(hist.size());
  int end = int(hist.size()) - 1;
  U sum = 0;
  for (int j = 0; j <= end; j++)
    if (hist[j]) {
      sum = add(sum, hist[j]);
      for (int k = 0; k <= M; k++)
        out[std::min(end, j + 51 + 32 * k)] = add(
            out[std::min(end, j + 51 + 32 * k)], prod(hist[j], three[k], true));
      for (int k = 0; k <= M; k++)
        out[std::min(end, j + 32 * k)] =
            add(out[std::min(end, j + 32 * k)], prod(hist[j], w[k], true));
    }
  out[end] = add(out[end], prod(sum, add(add(two_big, four), many), true));
  hist.swap(out);
}
