#pragma once
#include "height_r3.h"
namespace grouped_core {
constexpr int Wmax = 18;
struct Profile {
  int tau = 0, small = 0;
  U weight = 0;
  std::vector<uint16_t> lo, hi;
};
using Matrix = std::array<std::array<U, 4>, Wmax + 1>;
using Row = std::array<U, Wmax + 1>;
U upper_bound_z(W raw, W removed, W den) {
  W z = raw - std::min(raw, removed);
  return z >= den ? S : up(z * S, den);
}
U lower_bound_z(W raw, W removed, W den) {
  W z = raw - std::min(raw, removed);
  return z >= den ? S : down(z * S, den);
}
U step(U zero, W uniformpos, W fullpos, int p, int a, U lo, U hi, U b,
       const Law &law) {
  constexpr U A = large_height::A;
  U all = down(W(zero) * law.zeroLo + fullpos, S);
  if (W(lo) * DEN >= W(a) * S)
    return all;
  U kl = down(W(S) * S, S - lo), kh = W(hi) * DEN >= W(a) * S
                                          ? up(W(S) * DEN, DEN - a)
                                          : up(W(S) * S, S - hi);
  U plus = down(uniformpos, S);
  auto tilt = [&](U x) {
    return down(W(zero) * (W(p) * S - x) + W(plus) * x * p, W(p) * S);
  };
  U disc = W(hi) * DEN >= W(a) * S
               ? 0
               : down(W(S) * (W(a) * S - W(DEN) * hi), W(DEN - a) * (S - hi));
  U price = W(hi) * DEN >= W(a) * S
                ? 0
                : down(W(A) * (W(a) * S - W(DEN) * hi), W(S) * (DEN - a));
  return std::min(add(std::min(tilt(kl), tilt(kh)), prod(disc, b, false)),
                  add(all, price));
}
U profile_gain(const Profile &node, const std::vector<int> &pp,
               const std::vector<int> &caps, int k,
               const large_height::Result &univ) {
  constexpr U A = large_height::A;
  constexpr std::array<int, 4> oldprime{29, 43, 67, 113};
  Row d{}, nd{};
  Matrix inc{}, ni{};
  int t = node.tau;
  auto fst = std::lower_bound(pp.begin(), pp.end(), 29),
       last = std::lower_bound(pp.begin(), pp.end(), 503);
  auto &initial = univ.after.at(*(last - 1));
  for (int w = 1; w <= Wmax; w++) {
    int bin = univ.grid.index(t * w);
    d[w] = initial.gain[bin];
    inc[w].fill(initial.increment[bin]);
  }
  std::array<std::array<int, 20>, Wmax + 1> idx{};
  for (int w = 1; w <= Wmax; w++)
    for (int m = 2; m < 20; m++)
      idx[w][m] = univ.grid.index(t * w * m);
  for (auto it = last; it != fst;) {
    int p = *--it, a = caps[p], j = (k - 1) / p, j2 = j / p;
    int previous = it == fst ? 0 : *(it - 1);
    auto law = factor(p, a), uniform = factor(p, 0);
    auto &u = univ.after.at(p);
    size_t vsel = std::upper_bound(oldprime.begin(), oldprime.end(), p) -
                  oldprime.begin() - 1;
    U den = U(p - 1) * p * p;
    std::array<U, 5> extra{};
    for (int count = 1; count < 5; count++)
      extra[count] =
          extra[count - 1] +
          (fst + count - 1 < it ? node.hi[j / (*(fst + count - 1))] : 0);
    for (int w = 1; w <= Wmax; w++) {
      int bits = rough_count_r3(w);
      U raw = U(w) * t * p * p;
      U mincount = node.lo[j] + (w > 1 && previous ? node.lo[j / previous] : 0);
      U c0 = U(p - 1) * (p * (node.hi[j] + extra[bits]) + node.hi[j2]);
      U corr = U(p - 1) * (p * mincount + node.lo[j2]);
      U zlo = lower_bound_z(raw, c0, den), zhi = upper_bound_z(raw, corr, den);
      W fullpos = 0, upos = 0;
      std::array<W, 4> js{};
      for (auto &f : law.terms) {
        if (f.d >= 20)
          break;
        int dst = w * f.d, bin = idx[w][f.d];
        U val = dst <= Wmax ? d[dst] : u.gain[bin];
        fullpos += W(f.probLo) * val;
        if (size_t(f.d - 2) < uniform.terms.size())
          upos += W(uniform.terms[f.d - 2].probLo) * val;
        for (int v = 0; v < 4; v++)
          js[v] += W(f.probLo) * (dst <= Wmax ? inc[dst][v] : u.increment[bin]);
      }
      nd[w] = step(d[w], upos, fullpos, p, a, zlo, zhi,
                   higher_bound(inc[w][vsel] / (p - 1),
                                u.second[univ.grid.index(t * w)],
                                u.third[univ.grid.index(t * w)], p),
                   law);
      for (int v = 0; v < 4; v++) {
        U mixed = U(p - 1) * p * node.hi[j / oldprime[v]];
        W debit = W(std::min(raw, c0) + mixed) * DEN + W(a) * den;
        U effect = raw > mixed && W(2) * raw * DEN > debit
                       ? down(W(A) * std::min(W(raw - mixed) * DEN,
                                              W(2) * raw * DEN - debit),
                              W(den) * (DEN - a))
                       : 0;
        ni[w][v] = add(effect, down(W(law.zeroLo) * inc[w][v] + js[v], S));
      }
    }
    d.swap(nd);
    inc.swap(ni);
  }
  return d[1];
}
U extra(const large_height::Result &u, const std::vector<Base> &nodes,
        const std::vector<int> &core, const std::vector<int> &pp,
        const std::vector<int> &caps, int k, const std::map<U, U> &terminal,
        const std::map<U, U> &masks, U &group_only) {
  constexpr U A = large_height::A;
  // Profiles hold extrema over the actual enumerated atoms in this group.
  int M = (k - 1) / 29;
  std::map<std::pair<int, int>, Profile> groups;
  std::vector<U> ds;
  std::vector<uint16_t> counts(M + 1);
  for (auto n : nodes)
    if (n.weight) {
      std::fill(counts.begin(), counts.end(), 0);
      ds = {1};
      U residual = n.n;
      for (int p : core) {
        size_t base = ds.size();
        U pw = 1;
        while (residual % p == 0) {
          residual /= p;
          if (pw <= U(M)) {
            pw *= p;
            for (size_t i = 0; i < base; i++)
              if (ds[i] * pw <= U(M))
                ds.push_back(ds[i] * pw);
          }
        }
      }
      for (U d : ds)
        counts[d] = 1;
      int id = 0;
      for (int d = 1; d <= std::min(12, M); d++)
        if (counts[d])
          id |= 1 << (d - 1);
      for (int d = 1; d <= M; d++)
        counts[d] += counts[d - 1];
      auto &g = groups[{n.tau, id}];
      if (!g.weight) {
        g.tau = n.tau;
        g.small = id;
        g.lo = g.hi = counts;
      } else
        for (int d = 1; d <= M; d++) {
          g.lo[d] = std::min(g.lo[d], counts[d]);
          g.hi[d] = std::max(g.hi[d], counts[d]);
        }
      g.weight = add(g.weight, n.weight);
    }
  std::map<std::pair<int, int>, U> vals;
  std::vector<const Profile *> reps;
  for (auto &[key, g] : groups)
    reps.push_back(&g);
  Vec outputs(reps.size());
  parallel_r3(reps.size(), [&](size_t i) {
    outputs[i] = profile_gain(*reps[i], pp, caps, k, u);
  });
  size_t gi = 0;
  for (auto &[key, g] : groups)
    vals[key] = outputs[gi++];
  W total = 0, grouped = 0;
  for (auto n : nodes)
    if (n.weight) {
      int j = u.grid.index(n.tau), id = profile_id(n.n, std::min(12, M));
      U old = 0;
      auto prev = terminal.find(n.n);
      if (prev != terminal.end())
        old = prev->second;
      U proposed = std::max(u.all[j], vals.at({n.tau, id}));
      auto extra_at = [&](U x) {
        W scaled = W(x) * (S / A);
        U delta = scaled <= old ? 0 : narrow(scaled - old);
        return std::max(delta, narrow(W(u.exit[j]) * (S / A)));
      };
      grouped += W(n.weight) * extra_at(proposed);
      auto m = masks.find(n.n);
      if (m != masks.end())
        proposed = std::max(proposed, m->second);
      total += W(n.weight) * extra_at(proposed);
    }
  U answer = down(total, S);
  group_only = down(grouped, S);
  for (int p : core) {
    answer = down(W(answer) * (DEN - caps[p]), DEN);
    group_only = down(W(group_only) * (DEN - caps[p]), DEN);
  }
  return answer;
}
} // namespace grouped_core
