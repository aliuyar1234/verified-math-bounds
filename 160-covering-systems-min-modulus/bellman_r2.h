#pragma once
#include "conditional_r2.h"
#include "late_r2.h"
// Difference recursion for two positive probability kernels. The affine
// branch uses c*(delta-z)_+ as its penalty (the bridge lemma).
U diff_step(const Vec &next, int h, int p, int a, U zlo, U zhi, U b,
            const Law &full, const Law &uniform) {
  // Here z is in units 1/2^54, and the next-row cells are lower bounds.
  U disc = 0;
  if (W(DEN) * zhi < W(a) * S)
    disc = down(W(S) * (W(a) * S - W(DEN) * zhi), W(DEN - a) * (S - zhi));
  U c = down(W(S) * DEN, DEN - a);
  U klo = W(zlo) * DEN >= W(a) * S ? c : down(W(S) * S, S - zlo);
  U khi = W(zhi) * DEN >= W(a) * S ? up(W(S) * DEN, DEN - a)
                                   : up(W(S) * S, S - zhi);
  W pos = 0, all = W(next[h]) * full.zeroLo;
  for (auto &t : uniform.terms) {
    size_t dst = size_t(h) * t.d;
    if (dst >= next.size())
      break;
    pos += W(t.probLo) * next[dst];
  }
  for (auto &t : full.terms) {
    size_t dst = size_t(h) * t.d;
    if (dst >= next.size())
      break;
    all += W(t.probLo) * next[dst];
  }
  // Normalize the zero and positive coefficients jointly. A lower estimate
  // for the p-uniform positive weighted part suffices for both endpoints.
  U positive = down(pos, S), v0 = next[h];
  auto tilted = [&](U k) {
    W raw = W(v0) * (W(p) * S - k) + W(positive) * k * p;
    return down(raw, W(p) * S);
  };
  U branch1 = add(std::min(tilted(klo), tilted(khi)), prod(disc, b, false));
  U price =
      W(zhi) * DEN >= W(a) * S ? 0 : down(W(a) * S - W(DEN) * zhi, DEN - a);
  return std::min(branch1, add(down(all, S), price));
}
int profile_id(U n, int maxd) {
  int id = 0;
  for (int d = 1; d <= maxd; d++)
    if (n % d == 0)
      id |= 1 << (d - 1);
  return id;
}
int bound_divs(int id, int t, int width, bool upper) {
  int n = std::min(t, width);
  return __builtin_popcount(unsigned(id) & ((1U << n) - 1)) +
         (upper ? t - n : 0);
}
Vec backward_late(const std::vector<int> &pp, const std::vector<int> &caps,
                  int k, const SlopeTable &slopes, int id, int profwidth,
                  int first, int last, Vec next) {
  Vec row(next.size());
  for (auto it = std::upper_bound(pp.begin(), pp.end(), last);
       it != pp.begin();) {
    int p = *--it;
    if (p < first)
      break;
    int a = caps[p], j = (k - 1) / p;
    const auto full = factor(p, a), uniform = factor(p, 0);
    const auto &slope = slopes.at(p);
    for (size_t h = 1; h < next.size(); h++) {
      int loD = bound_divs(id, j, profwidth, false);
      int hiD = std::min(U(h), U(bound_divs(id, j, profwidth, true)));
      loD = std::min(U(h), U(loD));
      U raw = h * p, den = U(p) * (p - 1);
      U zlo = down(W(S) * (raw - U(hiD) * (p - 1)), den);
      U zhi = up(W(S) * (raw - U(loD) * (p - 1)), den);
      row[h] = diff_step(next, h, p, a, zlo, zhi, slope[h], full, uniform);
    }
    next.swap(row);
  }
  return next;
}
struct EndBank {
  std::map<int, Vec> rows;
  int width;
};
EndBank late_bank(const std::vector<int> &pp, const std::vector<int> &caps,
                  int k, const SlopeTable &slopes,
                  const std::vector<Base> &nodes) {
  constexpr int width = 8;
  // From q >= K/2 only the universal divisor 1 can be excluded.
  int fork = (k - 1) / 2 + 1;
  Vec root = backward_late(pp, caps, k, slopes, 1, width, fork,
                           last_joint_prime, Vec(saved_heights + 1));
  EndBank bank{{}, width};
  for (auto n : nodes)
    bank.rows.try_emplace(profile_id(n.n, width));
  for (auto &pair : bank.rows)
    pair.second = backward_late(pp, caps, k, slopes, pair.first, width, 503,
                                fork - 1, root);
  return bank;
}
struct ShortBank {
  std::map<int, std::vector<ShortRow>> rows;
  std::map<int, std::array<U, 216>> slopes;
};
U early_bell(const std::vector<int> &pp, const std::vector<int> &caps, int k,
             const SlopeTable &slopes, const EndBank &bank,
             const ShortBank &shortbank, const Base &node) {
  int t = node.tau, H = saved_heights / t;
  if (!H || !node.weight)
    return 0;
  const auto &end = bank.rows.at(profile_id(node.n, bank.width));
  Vec ref(H + 1), refnext(H + 1), cur(H + 1), next(H + 1);
  for (int w = 1; w <= H; w++)
    next[w] = end[w * t];
  std::vector<int> cnt((k - 1) / 29 + 1);
  for (int j = 1; j < int(cnt.size()); j++)
    cnt[j] = cnt[j - 1] + (node.n % j == 0);
  for (auto it = std::lower_bound(pp.begin(), pp.end(), 503);
       it != pp.begin();) {
    int p = *--it;
    if (p < 29)
      break;
    int a = caps[p], j = (k - 1) / p, j2 = j / p;
    auto full = factor(p, a), uniform = factor(p, 0);
    auto &late = slopes.at(p);
    for (int w = 1; w <= H; w++) {
      int h = w * t;
      int bits = 31 - __builtin_clz(unsigned(w));
      U den = U(p - 1) * p * p, raw = U(h) * p * p;
      U core = U(p - 1) * (p * cnt[j] + cnt[j2]);
      U extra = U(p - 1) * p * bits * cnt[j / 29];
      U zhi = up(W(S) * (raw - core), den);
      U zlo = raw > core + extra ? down(W(S) * (raw - core - extra), den) : 0;
      U short_part = ref[w] / (p - 1);
      if (W(zhi) * DEN < W(a) * S) {
        if (h <= 215)
          short_part = std::max(short_part, shortbank.slopes.at(p)[h]);
        if (node.n <= 100000 && w <= 64)
          short_part =
              std::max(short_part,
                       profiled_response(shortbank.rows.at(p), p, h, w, cnt));
      }
      U b = std::min(S, add(late[h], short_part));
      cur[w] = diff_step(next, w, p, a, zlo, zhi, b, full, uniform);
      // First difference for the short future. The old prime could be as
      // small as 29; a new old-prime divisor costs at most cnt[j/29]/p.
      U mixed = U(p - 1) * p * cnt[j / 29];
      U debit = std::min(raw, core + extra) + mixed;
      W cost = W(debit) * DEN + W(a) * den;
      U effect = 0;
      if (W(2) * raw * DEN > cost && raw >= mixed)
        effect =
            down(W(S) * std::min(W(raw - mixed) * DEN, W(2) * raw * DEN - cost),
                 W(den) * (DEN - a));
      W acc = W(ref[w]) * full.zeroLo;
      for (auto &f : full.terms) {
        if (w * f.d > H)
          break;
        acc += W(f.probLo) * ref[w * f.d];
      }
      refnext[w] = add(effect, down(acc, S));
    }
    cur.swap(next);
    ref.swap(refnext);
  }
  return next[1];
}
