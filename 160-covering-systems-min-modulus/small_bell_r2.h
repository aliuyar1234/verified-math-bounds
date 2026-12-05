#pragma once
#include "bellman_r2.h"
struct SmallRow {
  int q, a, j, j2;
  std::vector<std::pair<int, U>> rough;
};
std::vector<SmallRow> small_rows(const std::vector<int> &pp,
                                 const std::vector<int> &caps, int k,
                                 int stop) {
  Vec dist(257);
  dist[1] = S;
  std::vector<SmallRow> rows;
  for (int q : pp) {
    if (q < 29)
      continue;
    if (q >= stop)
      break;
    int j = (k - 1) / q;
    SmallRow row{q, caps[q], j, j / q, {}};
    for (size_t w = 1; w < dist.size(); w++)
      if (dist[w])
        row.rough.emplace_back(w, dist[w]);
    rows.push_back(std::move(row));
    // Here exact w is used also to upper-bound the number of active primes:
    // discard transitions beyond the table, never fold them into the last cell.
    auto law = factor(q, caps[q]);
    Vec next(dist.size());
    for (size_t w = 1; w < dist.size(); w++)
      if (dist[w]) {
        next[w] = add(next[w], prod(dist[w], law.zeroLo, false));
        for (auto &d : law.terms) {
          if (w * d.d >= dist.size())
            break;
          next[w * d.d] = add(next[w * d.d], prod(dist[w], d.probLo, false));
        }
      }
    dist.swap(next);
  }
  return rows;
}
U early_raw_z(U n, int p, int k, const std::vector<int> &old, bool upper) {
  std::vector<U> ds;
  divisor_list(n, old, ds);
  U z = 0;
  for (U d : ds) {
    U pe = p;
    while (d * pe < U(k))
      pe *= p;
    z = add(z, upper ? up(W(S) * p, W(pe) * (p - 1))
                     : down(W(S) * p, W(pe) * (p - 1)));
  }
  return z;
}
U small_response(int p, U n, int h, int k, const std::vector<SmallRow> &rows,
                 const Vec &beyond) {
  std::vector<int> count((k - 1) / 29 + 1);
  for (int d = 1; d < int(count.size()); d++)
    count[d] = count[d - 1] + (n % d == 0);
  U raw = beyond[std::min(h, saved_heights)];
  for (auto &row : rows) {
    int q = row.q, a = row.a, j = row.j, j2 = row.j2;
    W acc = 0;
    for (auto [w, mass] : row.rough) {
      int hits = 31 - __builtin_clz(unsigned(w));
      U d0 = count[j] + hits * count[j / 29],
        d1 = count[j / p] + hits * count[j / p / 29];
      U e0 = count[j2] + hits * count[j2 / 29],
        e1 = count[j2 / p] + hits * count[j2 / p / 29];
      U base = U(h) * w * q * q, c0 = U(q - 1) * (q * d0 + e0),
        c1 = U(q - 1) * (q * d1 + e1);
      U den = U(q - 1) * q * q;
      W cost = W(DEN) * (std::min(c0, base) + c1) + W(a) * den;
      if (base > c1 && W(2) * base * DEN > cost)
        acc += W(mass) * std::min(W(base - c1) * DEN, W(2) * base * DEN - cost);
    }
    raw = add(raw, down(acc, W(q - 1) * q * q * (DEN - a)));
  }
  return raw / (p - 1);
}
U small_backward(const std::vector<int> &pp, const std::vector<int> &core,
                 const std::vector<int> &caps, int k, std::map<U, U> next) {
  int least = 0;
  for (int p : core)
    if (caps[p]) {
      least = p;
      break;
    }
  if (!least)
    return 0;
  int stop = (k - 1) / least + 1;
  Vec beyond;
  late_slopes(pp, caps, k, stop, &beyond);
  auto rows = small_rows(pp, caps, k, stop);
  constexpr U limit = 10000000;
  for (auto it = core.end(); it != core.begin();) {
    int p = *--it, a = caps[p];
    std::vector<int> old(core.begin(), it), tail(it + 1, core.end());
    std::vector<Base> pref, suf;
    gen_tilt(old, caps, 0, 1, 1, limit, S, pref);
    if (a)
      gen_tilt(tail, caps, 0, 1, 1, 100000, S, suf);
    std::map<U, U> cur;
    auto full = factor(p, a), uniform = factor(p, 0);
    for (auto n : pref) {
      Vec vals(100);
      U pw = 1;
      for (int e = 0; e < 98 && pw <= limit / n.n; e++) {
        auto item = next.find(pw * n.n);
        if (item != next.end())
          vals[e + 1] = item->second;
        if (pw > limit / n.n / p)
          break;
        pw *= p;
      }
      U hi = 0, lo = 0, b = 0;
      if (a) {
        hi = early_raw_z(n.n, p, k, old, true);
        lo = early_raw_z(n.n, p, k, old, false);
        if (n.n <= 8000 && W(hi) * DEN < W(a) * S)
          for (auto m : suf) {
            if (m.n > 100000 / n.n)
              continue;
            U response =
                small_response(p, n.n * m.n, n.tau * m.tau, k, rows, beyond);
            b = add(b, prod(m.weight, response, false));
          }
      }
      U val = diff_step(vals, 1, p, a, lo, hi, std::min(b, S), full, uniform);
      if (val)
        cur[n.n] = val;
    }
    next.swap(cur);
  }
  return next.count(1) ? next.at(1) : 0;
}
