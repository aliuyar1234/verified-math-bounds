#pragma once
#include "conditional_r2.h"
#include "hybrid_r4.h"
#include "late_r4.h"
#include "parallel_r3.h"
// If b is a lower bound furnished by one repeated first increment,
// and J2,J3 independently bound the second and third increments, use
// probability q^{-v} on each separate layer. All arguments share a scale.
U higher_bound(U b, U J2, U J3, int p) {
  W first = W(b) * (p - 1), two = std::max(first, W(J2)),
    three = std::max(two, W(J3));
  return add(b, down((two - first) * p + (three - two), W(p) * p * (p - 1)));
}
std::map<int, std::pair<Vec, Vec>> higher_rows;
void record_higher(int p, const Vec &grid, const Vec &second,
                   const Vec &third) {
  Vec two(saved_heights + 1), three(two.size());
  size_t i = 0;
  for (int h = 1; h <= saved_heights; h++) {
    while (i + 1 < grid.size() && grid[i + 1] <= U(h))
      ++i;
    // Keep increments divided by p-1 to avoid oversized conversions to S.
    two[h] = down(W(second[i]) * S, (W(1) << 34) * (p - 1));
    three[h] = down(W(third[i]) * S, (W(1) << 34) * (p - 1));
  }
  higher_rows[p] = {std::move(two), std::move(three)};
}
U with_higher(U b, int h, int p) {
  auto it = higher_rows.find(p);
  if (it == higher_rows.end())
    return b;
  U two = std::max(b, it->second.first[h]),
    three = std::max(two, it->second.second[h]);
  return add(b, down(W(two - b) * p + three - two, W(p) * p));
}
int rough_count_r3(int w) {
  static const auto omega = [] {
    std::array<unsigned char, 8193> values{};
    for (int p = 2; p < int(values.size()); p++)
      if (!values[p])
        for (int m = p; m < int(values.size()); m += p) {
          int v = m;
          while (v % p == 0) {
            ++values[m];
            v /= p;
          }
        }
    return values;
  }();
  return omega.at(w);
}
// Difference recursion for two positive probability kernels. The affine
// branch uses c*(delta-z)_+ as its penalty (the bridge lemma).
U diff_step(const Vec &next, int h, int p, int a, U zlo, U zhi, U b,
            const Law &full, const Law &uniform) {
  // Here z is in units 1/2^54, and the next-row cells are lower bounds.
  if (W(DEN) * zlo >= W(a) * S) {
    W value = W(next[h]) * full.zeroLo;
    for (const auto &term : full.terms) {
      size_t dst = size_t(h) * term.d;
      if (dst >= next.size())
        break;
      value += W(term.probLo) * next[dst];
    }
    return down(value, S);
  }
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
// A second recursion carries the difference between the exact-profile local
// doubling increment and the source used by late_slopes. This difference is
// nonnegative. It uses exact integer heights and drops exits from the table.
U profile_increment(int h, int p, int a, int j, int divisors) {
  W v = W(h) * p * DEN, th = W(a) * (p - 1) * p;
  auto part = [&](W sub) {
    return 2 * v > th + sub ? std::min(v, 2 * v - th - sub) : W(0);
  };
  W exact = part(W(divisors) * (p - 1) * DEN), baseline = part(W(p) * j * DEN);
  return down(W(slope_scale) * (exact - baseline), W(p) * (p - 1) * (DEN - a));
}
struct EndBank {
  std::map<int, Vec> rows;
  int width;
  std::map<int, Vec> response;
  std::map<int, std::array<Vec,3>> layers;
};
struct ProfileRows {
  Vec credit, correction;
  std::array<Vec,3> layers;
};
EndBank late_bank(const std::vector<int> &pp, const std::vector<int> &caps,
                  int k, const SlopeTable &slopes,
                  const std::vector<Base> &nodes) {
  constexpr int width = 28;
  const size_t H = saved_heights;
  int jmax = (k - 1) / 503;
  if (jmax > width)
    throw std::runtime_error("profile below rough cutoff");
  std::map<int, std::vector<unsigned char>> needed;
  for (auto n : nodes)
    if (n.n <= 10000000 && n.weight && size_t(n.tau) <= H) {
      int id = profile_id(n.n, jmax);
      auto &v = needed[id];
      if (v.empty())
        v.resize(H + 1);
      // Mark generators now, sieve their multiples once per profile.
      v[n.tau] = 1;
    }
  for (auto &[id, v] : needed)
    for (int h = int(H); h >= 1; --h)
      if (v[h])
        for (size_t t = h; t <= H; t += h)
          v[t] = 1;
  Vec initial(H + 1);
  auto &horizon = hybrid_r4::after.at(*std::prev(std::upper_bound(pp.begin(),pp.end(),last_joint_prime)));
  for (size_t h = 1; h <= H; ++h)
    initial[h] = hybrid_r4::scaled(horizon.gain[hybrid_r4::index(h)]);
  std::map<int, ProfileRows> rows{{0, {std::move(initial), Vec(H + 1)}}};
  for (int v=0;v<3;v++) {
    auto &dst=rows.at(0).layers[v];
    dst.resize(H+1);
    auto &src=v==0?horizon.slope:v==1?horizon.second:horizon.third;
    for(size_t h=1;h<=H;++h) dst[h]=src[hybrid_r4::index(h)];
  }
  int oldmask = 0;
  for (int j = 0; j <= jmax; j++) {
    int mask = (1 << j) - 1, first = std::max(503, (k - 1) / (j + 1) + 1);
    int last = j ? (k - 1) / j : last_joint_prime;
    std::map<int, std::vector<unsigned char>> feasible;
    for (auto &[id, v] : needed) {
      auto &dst = feasible[id & mask];
      if (dst.empty())
        dst = v;
      else
        for (size_t h = 1; h <= H; ++h)
          dst[h] |= v[h];
    }
    std::map<int, ProfileRows> next;
    std::vector<int> ids;
    for (const auto &pair : feasible)
      ids.push_back(pair.first);
    std::vector<ProfileRows> finished(ids.size());
    parallel_r3(ids.size(), [&](size_t si) {
      int id = ids[si];
      const auto &active = feasible.at(id);
      auto r = rows.at(id & oldmask);
      Vec ne(H + 1), nc(H + 1);
      std::vector<int> heights;
      for (size_t h = 1; h <= H; h++)
        if (active[h])
          heights.push_back(int(h));
      int count = __builtin_popcount(unsigned(id));
      std::array<Vec,3> ln{Vec(H+1),Vec(H+1),Vec(H+1)};
      for (auto it = std::upper_bound(pp.begin(), pp.end(), last);
           it != pp.begin();) {
        int p = *--it;
        if (p < first)
          break;
        int a = caps[p];
        auto full = factor(p, a), uniform = factor(p, 0);
        auto &slope = slopes.at(p);
        auto &broad = hybrid_r4::after.at(p);
        if (r.credit.size() < 10*H+1) r.credit.resize(10*H+1);
        if (ne.size() < 10*H+1) ne.resize(10*H+1);
        for (int h : heights) {
          for (auto &term : full.terms) {
            size_t dst = size_t(h)*term.d;
            if (dst > H && dst < r.credit.size())
              r.credit[dst] = hybrid_r4::scaled(broad.gain[hybrid_r4::index(dst)]);
          }
          W den = W(p) * (p - 1), raw = W(h) * p - U(count) * (p - 1);
          U lo = down(W(S) * raw, den), hi = up(W(S) * raw, den);
          U b = add(slope[h],
                    down(W(S) * r.correction[h], W(slope_scale) * (p - 1)));
          int ix=hybrid_r4::index(h);
          b=std::max(b,hybrid_r4::slope(broad.slope[ix],p));
          b=std::max(b,hybrid_r4::slope(r.layers[0][h],p));
          U two=std::max(b,hybrid_r4::slope(std::max(broad.second[ix],r.layers[1][h]),p));
          U three=std::max(two,hybrid_r4::slope(std::max(broad.third[ix],r.layers[2][h]),p));
          b=add(b,down(W(two-b)*p+three-two,W(p)*p));
          ne[h] = diff_step(r.credit, h, p, a, lo, hi, b,
                            full, uniform);
          for(int v=0;v<3;v++) {
            auto &tail=v==0?broad.slope:v==1?broad.second:broad.third;
            W acc=W(full.zeroLo)*r.layers[v][h];
            for(auto &term:full.terms) {
              size_t dst=size_t(h)*term.d;
              int ix=hybrid_r4::index(dst);
              U z=dst<=H?r.layers[v][dst]:hybrid_r4::extend(tail[ix],dst,hybrid_r4::grid[ix]);
              acc+=W(term.probLo)*z;
            }
            W col=W(h)*p*DEN, penalty=W(count)*(p-1)*DEN+W(a)*(p-1)*p;
            W rawtotal=(v+2)*col;
            U source=rawtotal>penalty?down(W(hybrid_r4::A)*std::min(col,rawtotal-penalty),W(p)*(p-1)*(DEN-a)):0;
            ln[v][h]=add(source,down(acc,S));
          }
          if (j) {
            W cc = W(r.correction[h]) * full.zeroLo;
            for (auto &f : full.terms) {
              if (h * f.d > int(H))
                break;
              cc += W(f.probLo) * r.correction[h * f.d];
            }
            nc[h] = add(profile_increment(h, p, a, j, count), down(cc, S));
          }
        }
        r.layers.swap(ln);
        r.credit.swap(ne);
        r.correction.swap(nc);
      }
      finished[si] = std::move(r);
    });
    for (size_t si = 0; si < ids.size(); si++)
      next.emplace(ids[si], std::move(finished[si]));
    rows.swap(next);
    oldmask = mask;
  }
  EndBank bank{{}, jmax};
  for (auto &[id, r] : rows) {
    r.credit.resize(H+1);
    bank.rows.emplace(id, std::move(r.credit));
    bank.response.emplace(id, std::move(r.correction));
    bank.layers.emplace(id, std::move(r.layers));
  }
  return bank;
}
struct ShortBank {
  std::map<int, std::vector<ShortRow>> rows;
  std::map<int, std::array<U, 216>> slopes;
};
// Fixing the sole previously active rough prime gives its exact exclusion
// profile. The next positive exponent hands off to the general continuation.
struct SingleRow {
  std::array<U, 6> d{};
  std::array<std::array<U, 4>, 6> inc{};
};
U exact_one_step(U zero, W positive, W fullpos, int p, int a, U lo, U hi, U b,
                 const Law &full) {
  U all = down(W(zero) * full.zeroLo + fullpos, S);
  if (W(lo) * DEN >= W(a) * S)
    return all;
  U kl = down(W(S) * S, S - lo), kh = W(hi) * DEN >= W(a) * S
                                          ? up(W(S) * DEN, DEN - a)
                                          : up(W(S) * S, S - hi);
  U plus = down(positive, S);
  auto tilt = [&](U x) {
    return down(W(zero) * (W(p) * S - x) + W(plus) * x * p, W(p) * S);
  };
  U disc = W(hi) * DEN >= W(a) * S
               ? 0
               : down(W(S) * (W(a) * S - W(DEN) * hi), W(DEN - a) * (S - hi));
  U price = W(hi) * DEN >= W(a) * S ? 0 : down(W(a) * S - W(DEN) * hi, DEN - a);
  return std::min(add(std::min(tilt(kl), tilt(kh)), prod(disc, b, false)),
                  add(all, price));
}
U early_bell(const std::vector<int> &pp, const std::vector<int> &caps, int k,
             const SlopeTable &slopes, const EndBank &bank,
             const ShortBank &shortbank, const Base &node, U &general) {
  int t = node.tau, H = saved_heights / t;
  if (!H || !node.weight)
    return 0;
  const auto &end = bank.rows.at(profile_id(node.n, bank.width));
  constexpr std::array<int, 4> virtual_prime{29, 43, 67, 113};
  std::array<Vec, 4> ref, refnext;
  for (size_t v = 0; v < virtual_prime.size(); v++) {
    ref[v].resize(H + 1);
    refnext[v].resize(H + 1);
  }
  Vec cur(H + 1), next(H + 1);
  for (int w = 1; w <= H; w++)
    next[w] = end[w * t];
  bool special = node.n <= 3500;
  auto fst = std::lower_bound(pp.begin(), pp.end(), 29),
       fin = std::lower_bound(pp.begin(), pp.end(), 503);
  std::vector<SingleRow> active(fin - fst);
  SingleRow initial;
  if (special)
    for (auto &sr : active)
      for (int w = 2; w <= 5 && w <= H; w++)
        sr.d[w] = next[w];
  initial.d[1] = next[1];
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
    std::array<int, 32> extras{};
    int ri = 0, previous = 0;
    for (int r : pp) {
      if (r >= p)
        break;
      if (r >= 29) {
        previous = r;
        if (ri < 30) {
          ++ri;
          extras[ri] = extras[ri - 1] + cnt[j / r];
        }
      }
    }
    for (int w = 1; w <= H; w++) {
      int h = w * t;
      int bits = rough_count_r3(w);
      U den = U(p - 1) * p * p, raw = U(h) * p * p;
      U core = U(p - 1) * (p * cnt[j] + cnt[j2]);
      U extra = U(p - 1) * p * extras[std::min(bits, ri)];
      U certain = (w > 1 && previous) ? U(p - 1) * p * cnt[j / previous] : 0;
      // Unreachable product cells at the first rough stage may be arbitrary.
      U zhi = up(W(S) * (raw - std::min(raw, core + certain)), den);
      U zlo = raw > core + extra ? down(W(S) * (raw - core - extra), den) : 0;
      size_t v =
          std::upper_bound(virtual_prime.begin(), virtual_prime.end(), p) -
          virtual_prime.begin() - 1;
      U short_part = ref[v][w] / (p - 1);
      if (W(zhi) * DEN < W(a) * S) {
        if (h <= 215)
          short_part = std::max(short_part, shortbank.slopes.at(p)[h]);
        if (node.n <= 100000 && w <= 64)
          short_part =
              std::max(short_part,
                       profiled_response(shortbank.rows.at(p), p, h, w, cnt));
      }
      U b = add(late[h], short_part);
      cur[w] = diff_step(next, w, p, a, zlo, zhi, with_higher(b, h, p), full,
                         uniform);
      // First difference for the short future. The old prime could be as
      // small as 29; a new old-prime divisor costs at most cnt[j/29]/p.
      for (size_t v = 0; v < virtual_prime.size(); v++) {
        // A virtual old prime r >= virtual_prime[v] creates at most these
        // new excluded divisors. No excluded q^2 or second rough prime fits.
        U mixed = U(p - 1) * p * cnt[j / virtual_prime[v]];
        U debit = std::min(raw, core + extra) + mixed;
        W cost = W(debit) * DEN + W(a) * den;
        U effect = 0;
        if (W(2) * raw * DEN > cost && raw >= mixed)
          effect = down(
              W(S) * std::min(W(raw - mixed) * DEN, W(2) * raw * DEN - cost),
              W(den) * (DEN - a));
        W acc = W(ref[v][w]) * full.zeroLo;
        for (auto &f : full.terms) {
          if (w * f.d > H)
            break;
          acc += W(f.probLo) * ref[v][w * f.d];
        }
        refnext[v][w] = narrow(std::min(W(512) * S, W(effect) + acc / S));
      }
    }
    if (special) {
      int stage = it - fst;
      std::array<W, 6> pos{}, fp{};
      std::array<std::array<W, 4>, 6> rpos{};
      for (int w = 1; w <= 5 && w <= H; w++) {
        for (auto f : full.terms) {
          if (w * f.d > H)
            break;
          U d = (w == 1 && f.d <= 5) ? active[stage].d[f.d] : next[w * f.d];
          fp[w] += W(f.probLo) * d;
          for (int v = 0; v < 4; v++) {
            U r = (w == 1 && f.d <= 5) ? active[stage].inc[f.d][v]
                                       : ref[v][w * f.d];
            rpos[w][v] += W(f.probLo) * r;
          }
        }
        for (auto f : uniform.terms) {
          if (w * f.d > H)
            break;
          U d = (w == 1 && f.d <= 5) ? active[stage].d[f.d] : next[w * f.d];
          pos[w] += W(f.probLo) * d;
        }
      }
      size_t vv =
          std::upper_bound(virtual_prime.begin(), virtual_prime.end(), p) -
          virtual_prime.begin() - 1;
      auto update = [&](SingleRow &sr, int r, int w) {
        int h = w * t;
        U den = U(p - 1) * p * p, raw = U(h) * p * p;
        U sub = U(p - 1) * (p * (cnt[j] + (r ? cnt[j / r] : 0)) + cnt[j2]);
        U lo = down(W(S) * (raw - sub), den), hi = up(W(S) * (raw - sub), den);
        U b = add(late[h], sr.inc[w][vv] / (p - 1));
        sr.d[w] =
            std::max(cur[w], exact_one_step(sr.d[w], pos[w], fp[w], p, a, lo,
                                            hi, with_higher(b, h, p), full));
        for (int v = 0; v < 4; v++) {
          U mixed = U(p - 1) * p * cnt[j / virtual_prime[v]];
          W debit = W(sub + mixed) * DEN + W(a) * den;
          U inc = raw > mixed && W(2) * raw * DEN > debit
                      ? down(W(S) * std::min(W(raw - mixed) * DEN,
                                             W(2) * raw * DEN - debit),
                             W(den) * (DEN - a))
                      : 0;
          sr.inc[w][v] = std::max(
              refnext[v][w],
              narrow(std::min(
                  W(512) * S,
                  W(inc) + (W(full.zeroLo) * sr.inc[w][v] + rpos[w][v]) / S)));
        }
      };
      update(initial, 0, 1);
      for (int ri = 0; ri < stage; ri++)
        for (int w = 2; w <= 5 && w <= H; w++)
          update(active[ri], *(fst + ri), w);
    }
    cur.swap(next);
    ref.swap(refnext);
  }
  general = next[1];
  return special ? std::max(next[1], initial.d[1]) : next[1];
}
