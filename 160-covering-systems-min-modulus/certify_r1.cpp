// Integer certificate for arbitrary distinct covering systems.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U = uint64_t;
using W = __uint128_t;
constexpr U S = U(1) << 54, DEN = 10000;
using Vec = std::vector<U>;
U narrow(W a) {
  if (a > UINT64_MAX)
    throw std::overflow_error("fixed-point overflow");
  return U(a);
}
U add(U a, U b) { return narrow(W(a) + b); }
U up(W a, W b) {
  if (!b)
    throw std::logic_error("zero denominator");
  return narrow(a / b + (a % b != 0));
}
U down(W a, W b) {
  if (!b)
    throw std::logic_error("zero denominator");
  return narrow(a / b);
}
U prod(U a, U b, bool upper) {
  return upper ? up(W(a) * b, S) : down(W(a) * b, S);
}
std::vector<int> sieve(int high) {
  std::vector<unsigned char> prime(high + 1, true);
  prime[0] = prime[1] = false;
  std::vector<int> out;
  for (int p = 2; p <= high; p++)
    if (prime[p]) {
      out.push_back(p);
      if (p <= high / p)
        for (int m = p * p; m <= high; m += p)
          prime[m] = false;
    }
  return out;
}
// Approximate log(D) by an integer multiple of log(2)/128. Only these shifts
// require large integer roots. verify_r1.py generates and checks bins.h
// exactly.
#include "bins.h"
constexpr int J = 32 * 23;
struct Factor {
  int lo, hi, d;
  U probLo, probHi;
};
struct Law {
  U zeroLo, zeroHi, tail;
  std::vector<Factor> terms;
};
Law factor(int p, int a) {
  U den = DEN - a;
  Law law;
  law.zeroLo = down(W(S) * (U(p) * den - DEN), U(p) * den);
  law.zeroHi = up(W(S) * (U(p) * den - DEN), U(p) * den);
  W pw = p;
  for (int d = 2; d <= 100; d++) {
    W raw = W(S) * DEN * (p - 1);
    pw *= p;
    U lo = down(raw, pw * den), hi = up(raw, pw * den);
    if (lo == 0 || d == 100) {
      law.tail =
          up(W(S) * DEN * (U(d) * (p - 1) + 1), (pw / p) * den * (p - 1));
      break;
    }
    law.terms.push_back({int(shlo[d]), int(shhi[d]), d, lo, hi});
  }
  return law;
}
void evolve(Vec &v, const Law &law, bool weighted, bool fine = false) {
  Vec nxt(v.size());
  const int lim = int(v.size()) - 1;
  U sum = 0;
  for (int j = 0; j <= lim; j++)
    if (v[j]) {
      U val = v[j];
      sum = add(sum, val);
      nxt[j] =
          add(nxt[j], prod(val, weighted ? law.zeroHi : law.zeroLo, weighted));
      for (const auto &f : law.terms) {
        int dest = std::min(lim, j + (weighted ? (fine ? f.hi : (f.hi + 3) / 4)
                                               : (fine ? f.lo : f.lo / 4)));
        U w = weighted ? f.d * f.probHi : f.probLo;
        nxt[dest] = add(nxt[dest], prod(val, w, weighted));
      }
    }
  if (weighted)
    nxt[lim] = add(nxt[lim], prod(sum, law.tail, true));
  v.swap(nxt);
}
// Level values use a 24-bit denominator. the generator brackets powers of 2
// with denominator 2^24.
constexpr U V = U(1) << 24;
U level(int j, bool upper, int divisions = 32) {
  int ix = (j % divisions) * (128 / divisions);
  return (upper ? levhi[ix] : levlo[ix]) << (j / divisions);
}
U loss(const Vec &v, int p, int a) {
  int end = int(v.size()) - 1;
  int divisions = end == J ? 32 : 128;
  U total = 0;
  for (int j = 0; j <= end; j++)
    if (v[j]) {
      U t = level(j, true, divisions);
      U num = j == end ? DEN * t
                       : (W(DEN) * t > W(a) * (p - 1) * V
                              ? U(W(DEN) * t - W(a) * (p - 1) * V)
                              : 0);
      total = add(total, up(W(v[j]) * num, W(t) * (DEN - a) * (p - 1)));
    }
  return total;
}
// Direct integer divisor-count distribution for the first 2000 primes by value.
// A dropped large multiplier can never return to a small divisor count. The
// rounded residual probability per update explicitly covers its full tail.
void exact_evolve(Vec &mass, const Law &law) {
  Vec nxt(mass.size());
  for (size_t h = 1; h < mass.size(); h++)
    if (mass[h]) {
      nxt[h] = add(nxt[h], prod(mass[h], law.zeroHi, true));
      for (const auto &term : law.terms) {
        size_t dest = h * term.d;
        if (dest >= mass.size())
          break;
        nxt[dest] = add(nxt[dest], prod(mass[h], term.probHi, true));
      }
      // Every omitted exact mass of D=d is at most 1/S at the first missing d
      // and decreases thereafter. Include each feasible omitted multiplier.
      for (size_t d = law.terms.size() + 2; h * d < mass.size(); d++)
        nxt[h * d] = add(nxt[h * d], up(mass[h], S));
    }
  mass.swap(nxt);
}
U exact_loss(const Vec &mass, U mean, int p, int a) {
  W threshold = W(a) * (p - 1);
  if (threshold >= W(DEN) * mass.size())
    throw std::runtime_error("small distribution cutoff");
  W num = W(mean) * DEN;
  for (size_t h = 1; h < mass.size() && W(h) * DEN < threshold; h++)
    num += W(mass[h]) * (threshold - W(h) * DEN);
  if (num < W(S) * threshold)
    throw std::runtime_error("negative hinge");
  return up(num - W(S) * threshold, W(DEN - a) * (p - 1));
}
struct Base {
  U n, weight;
  int tau;
};
// Independent exponent probabilities, rounded downward along the tree.
void gen_tilt(const std::vector<int> &ps, const std::vector<int> &caps, int i,
              U n, int tau, U limit, U prob, std::vector<Base> &nodes) {
  if (i == (int)ps.size()) {
    nodes.push_back({n, prob, tau});
    return;
  }
  int p = ps[i];
  auto law = factor(p, caps[p]);
  gen_tilt(ps, caps, i + 1, n, tau, limit, prod(prob, law.zeroLo, false),
           nodes);
  if (n > limit / p)
    return;
  U next = down(W(prob) * DEN * (p - 1), W(DEN - caps[p]) * p * p);
  n *= p;
  for (int e = 1;; e++) {
    gen_tilt(ps, caps, i + 1, n, tau * (e + 1), limit, next, nodes);
    if (n > limit / p)
      break;
    n *= p;
    next /= p;
  }
}
void divisor_list(U n, const std::vector<int> &ps, std::vector<U> &ds) {
  ds = {1};
  for (int p : ps) {
    size_t base = ds.size();
    U pw = 1;
    while (n % p == 0) {
      n /= p;
      pw *= p;
      for (size_t i = 0; i < base; i++)
        ds.push_back(ds[i] * pw);
    }
  }
}
// Exact first moment of admissible divisor weights minus a pointwise lower
// estimate for the mean of min(Z,delta). The only discarded terms are positive.
U small_loss(int k, int p, int a, const std::vector<int> &old,
             const std::vector<int> &caps, U limit) {
  U mean = S;
  for (int q : old) {
    U den = U(DEN - caps[q]) * (q - 1);
    mean = up(W(mean) * (den + DEN), den);
  }
  mean = up(mean, p - 1);
  for (U pe = p; pe < U(k); pe *= p) {
    for (int m = 1; U(m) * pe < U(k); m++) {
      int z = m;
      U w = S;
      for (int q : old)
        if (z % q == 0) {
          do {
            z /= q;
          } while (z % q == 0);
          w = down(W(w) * DEN, DEN - caps[q]);
        }
      if (z == 1)
        mean -= w / (m * pe);
    }
  }
  if (!a)
    return mean;
  std::vector<Base> ns;
  gen_tilt(old, caps, 0, 1, 1, limit, S, ns);
  U removed = 0;
  std::vector<U> ds;
  for (auto node : ns) {
    divisor_list(node.n, old, ds);
    U z = 0;
    for (U d : ds) {
      U pe = p;
      while (d * pe < U(k))
        pe *= p;
      z = add(z, down(W(S) * p, W(pe) * (p - 1)));
    }
    removed = add(removed,
                  prod(node.weight, std::min(z, down(W(S) * a, DEN)), false));
  }
  return up(W(mean - removed) * DEN, DEN - a);
}
using State = std::array<int, 3>;
// Lower expected excluded contribution, retaining core divisors only. Prefix
// sums allow exact summation of a clipped affine function in each block.
U gain(const std::map<State, U> &groups, const Vec &v, int p, int a) {
  int h = int(v.size());
  std::vector<W> mass(h + 1), mom(h + 1);
  std::vector<U> lev(h);
  for (int j = 0; j < h; j++) {
    lev[j] = level(j, false, v.size() > 1000 ? 128 : 32);
    mass[j + 1] = mass[j] + v[j];
    mom[j + 1] = mom[j] + W(v[j]) * lev[j];
  }
  U acc = 0;
  for (auto [state, weight] : groups) {
    if (!weight)
      continue;
    auto [t, d1, d2] = state;
    U d = U(d1) * p + d2;
    if (!d)
      continue;
    // Work in f=(p-1)*p^2*DEN*V units. Find the two breaks via integer
    // division.
    W x = W(a) * (p - 1) * V, b = W(d) * (p - 1) * DEN * V;
    W bottom = x / (U(t) * DEN),
      top = (x * U(p) * p + b) / (W(t) * DEN * p * p);
    int lo = std::upper_bound(lev.begin(), lev.end(), bottom) - lev.begin();
    int hi = std::upper_bound(lev.begin(), lev.end(), top) - lev.begin();
    W slope = W(t) * DEN * (mom[hi] - mom[lo]);
    W off = x * (mass[hi] - mass[lo]);
    U mid = down(slope - off, W(V) * (p - 1) * (DEN - a));
    U end = down((mass[h] - mass[hi]) * d * DEN, W(p) * p * (DEN - a));
    acc = add(acc, prod(weight, add(mid, end), false));
  }
  return acc;
}
std::map<State, U> grouping(const std::vector<Base> &nodes,
                            const std::vector<int> &smooth, int k, int p) {
  int h1 = (k - 1) / p, h2 = (k - 1) / p / p;
  std::map<State, U> groups;
  for (auto b : nodes) {
    int d1 = 0, d2 = 0;
    for (int d : smooth) {
      if (d > h1)
        break;
      if (b.n % d == 0) {
        d1++;
        d2 += d <= h2;
      }
    }
    groups[{b.tau, d1, d2}] += b.weight;
  }
  return groups;
}
// If w rough primes divide the comparison integer, their multiplier is at
// least 2^w >= 2w. After crediting the core divisors, allocate each active
// rough prime its own share of the remaining hinge. This avoids a joint DP.
U rough_credit(const std::vector<Base> &nodes, const std::vector<int> &smooth,
               const std::vector<int> &primes, int k, int p, int a, int b,
               const std::vector<int> &caps) {
  int h1 = (k - 1) / p, h2 = h1 / p;
  if (p <= 29 || h1 < 29)
    return 0;
  U total = 0;
  constexpr int maxw = 9;
  std::map<int, std::array<U, maxw + 1>> counts;
  for (int r : primes) {
    if (r >= p || r > h1)
      break;
    if (r <= b)
      continue;
    std::array<U, maxw> dist{};
    dist[0] = S;
    for (int q : primes) {
      if (q >= p)
        break;
      if (q <= b || q == r)
        continue;
      auto law = factor(q, caps[q]);
      U yes = down(W(S) * DEN, W(q) * (DEN - caps[q]));
      for (int w = maxw - 1; w >= 0; --w) {
        U st = prod(dist[w], law.zeroLo, false);
        dist[w] = w ? add(st, prod(dist[w - 1], yes, false)) : st;
      }
    }
    U yes = down(W(S) * DEN, W(r) * (DEN - caps[r]));
    auto &row = counts[h1 / r];
    for (int w = 1; w <= maxw; w++)
      row[w] = add(row[w], prod(yes, dist[w - 1], false));
  }
  for (auto n : nodes) {
    int d1 = 0, d2 = 0;
    std::array<int, 128> cnt{};
    int mx = h1 / 29;
    if (mx >= 128)
      throw std::runtime_error("invalid core range");
    for (int d : smooth) {
      if (d > h1)
        break;
      if (n.n % d == 0) {
        ++d1;
        d2 += d <= h2;
        if (d <= mx)
          cnt[d] = 1;
      }
    }
    for (int i = 1; i <= mx; i++)
      cnt[i] += cnt[i - 1];
    W raw = W(n.tau) * p * p * DEN;
    W cost = (W(a) * p * p + W(DEN) * (d1 * p + d2)) * (p - 1);
    U qsum = 0;
    for (int w = 1; w <= maxw; w++) {
      if ((raw << w) <= cost)
        continue;
      W top = ((raw << w) - cost);
      U capmax = up(W(S) * cnt[mx] * DEN, W(p) * (DEN - a));
      W divisor = W(w) * (p - 1) * p * p * (DEN - a);
      U share =
          top * S >= W(capmax) * divisor ? capmax : down(top * S, divisor);
      for (auto &row : counts) {
        U one = down(W(S) * cnt[row.first] * DEN, W(p) * (DEN - a));
        qsum = add(qsum, prod(row.second[w], std::min(one, share), false));
      }
    }
    total = add(total, prod(n.weight, qsum, false));
  }
  return total;
}
#include "conditional.h"
#include "late.h"
#include "rough_exact.h"
// Common kernel for the initial small-prime block. At these coordinates the
// complete admissible local weight is evaluated for the concrete smooth n.
U small_joint(const std::vector<int> &primes, const std::vector<int> &caps,
              const std::vector<int> &core, int K, U limit,
              std::vector<Base> &current) {
  current = {{1, S, 1}};
  U joint = 0;
  std::vector<int> old;
  std::vector<U> ds;
  for (int p : core) {
    int a = caps[p];
    std::array<U, 216> slope{};
    if (a)
      slope = future_slope(primes, caps, p, K);
    std::vector<Base> next;
    for (auto node : current) {
      U zlo = 0, zhi = 0;
      if (a) {
        divisor_list(node.n, old, ds);
        for (U d : ds) {
          U pe = p;
          while (d * pe < U(K))
            pe *= p;
          U den = pe * (p - 1);
          zlo = add(zlo, down(W(S) * p, den));
          zhi = add(zhi, up(W(S) * p, den));
        }
      }
      U capLo = down(W(S) * DEN, DEN - a);
      if (W(zlo) * DEN < W(S) * a)
        capLo = down(W(S) * S, S - zlo);
      if (node.tau < 216 && W(zhi) * DEN < W(S) * a) {
        U disc = down(W(S) * (W(a) * S - W(DEN) * zhi), W(DEN - a) * (S - zhi));
        U v = prod(disc, std::min(slope[node.tau], down(W(S) * (DEN - a), DEN)),
                   false);
        joint = add(joint, prod(node.weight, v, false));
      }
      auto law = factor(p, a);
      next.push_back({node.n, prod(node.weight, law.zeroLo, false), node.tau});
      if (node.n > limit / p)
        continue;
      U mass = down(W(prod(node.weight, capLo, false)) * (p - 1), U(p) * p);
      U n = node.n * p;
      for (int e = 1;; e++) {
        next.push_back({n, mass, node.tau * (e + 1)});
        if (n > limit / p)
          break;
        n *= p;
        mass /= p;
      }
    }
    current.swap(next);
    old.push_back(p);
  }
  return joint;
}
int schedule(int p, int b, bool optimized) {
  // Rational piecewise-linear witness. Values are ten-thousandths.
  static const std::pair<int, int> target[] = {
      {29, 300},    {37, 370},    {47, 740},    {73, 1420},
      {113, 1900},  {179, 2350},  {307, 2950},  {503, 3270},
      {1009, 3700}, {2017, 3900}, {5003, 4100}, {16001, 4150}};
  static const int tuned[] = {220,  410,  820,  1510, 2130, 2600,
                              3100, 3280, 3570, 3830, 4090, 4180};
  int ix = 0;
  int prev = b, av = 0;
  for (auto [edge, bv] : target) {
    if (optimized)
      bv = tuned[ix];
    ix++;
    if (edge <= b)
      continue;
    if (p <= edge)
      return av + (bv - av) * (p - prev) / (edge - prev);
    prev = edge;
    av = bv;
  }
  return av;
}
#include "order.h"
int main(int argc, char **argv) {
  if (argc > 1 && std::string(argv[1]) == "--optimize-order")
    return optimize_order(argc - 1, argv + 1);
  if (argc == 2 && std::string(argv[1]) == "--audit-fixture") {
    Vec weighted(J + 1), exact(1025), ordinary(33);
    weighted[0] = exact[1] = ordinary[0] = S;
    U mean = S;
    for (auto [p, a] :
         std::vector<std::pair<int, int>>{{2, 2500}, {3, 1000}, {5, 2000}}) {
      auto fac = factor(p, a);
      evolve(weighted, fac, true);
      evolve(ordinary, fac, false);
      exact_evolve(exact, fac);
      U den = U(DEN - a) * (p - 1);
      mean = up(W(mean) * (den + DEN), den);
    }
    std::map<State, U> grp = {{{3, 2, 1}, S}};
    std::cout << loss(weighted, 7, 2500) << " "
              << exact_loss(exact, mean, 7, 2500) << " "
              << gain(grp, ordinary, 7, 2500) << " " << S << "\n";
    return 0;
  }
  int k = argc > 1 ? std::atoi(argv[1]) : 13810,
      b = argc > 2 ? std::atoi(argv[2]) : 23;
  int high = argc > 3 ? std::atoi(argv[3]) : 10000000;
  U limit = argc > 4 ? std::strtoull(argv[4], nullptr, 10) : 1000000000;
  if (argc > 9 || b != 23 || k < 2 || k > 24000 ||
      (high != 1000000 && high != 10000000) || limit > 1000000000 ||
      limit < 1) {
    std::cerr << "require B=23, 2<=K<=24000, high=1000000 or 10000000, "
                 "1<=limit<=1e9\n";
    return 2;
  }
  auto pp = sieve(high);
  std::vector<int> core;
  for (int p : pp)
    if (p <= b)
      core.push_back(p);
  U first = 0;
  int curve = argc > 7 ? std::atoi(argv[7]) : 2;
  if (curve < 0 || curve > 2)
    throw std::runtime_error("unknown schedule");
  std::vector<int> caps(high + 1);
  for (int p : pp)
    caps[p] = p <= b ? 0 : schedule(p, b, curve != 0);
  int mode = argc > 5 ? std::atoi(argv[5]) : 1;
  int scale = argc > 6 ? std::atoi(argv[6]) : 100;
  if (mode < 0 || mode > 20 || scale < 30 || scale > 160)
    throw std::runtime_error("invalid schedule");
  for (int p : pp)
    if (p > b)
      caps[p] = std::min(5000, caps[p] * scale / 100);
  if (mode) {
    int early[] = {0, 0, 0, 0, 8, 17, 48, 70, 100};
    for (size_t j = 0; j < core.size(); j++)
      caps[core[j]] = std::min(5000, early[j] * mode);
  }
  if (curve == 2) {
    std::ifstream witness("schedule_candidate.txt");
    int value, prime;
    for (int p : pp) {
      if (p <= 23)
        continue;
      if (p > 997)
        break;
      if (!(witness >> prime >> value) || p != prime || value < 0 ||
          value > 5000)
        throw std::runtime_error("bad witness row");
      caps[p] = std::min(5000, value * scale / 100);
    }
    if (witness >> prime)
      throw std::runtime_error("extra witness row");
  }
  int early_scale = argc > 8 ? std::atoi(argv[8]) : 104;
  if (early_scale < 70 || early_scale > 130)
    throw std::runtime_error("bad early scale");
  for (int p : pp)
    if (p >= 29 && p <= 997)
      caps[p] = std::min(5000, early_scale * caps[p] / 100);
  std::vector<int> smooth;
  for (int d = 1; d < k; d++) {
    int t = d;
    for (int p : core)
      while (t % p == 0)
        t /= p;
    if (t == 1)
      smooth.push_back(d);
  }
  std::vector<int> old;
  for (int p : core) {
    first = add(first, small_loss(k, p, caps[p], old, caps, limit));
    old.push_back(p);
  }
  std::vector<Base> nodes;
  gen_tilt(core, caps, 0, 1, 1, limit, S, nodes);
  Vec full(4 * J + 1), rough(128 * 13 + 1);
  full[0] = rough[0] = S;
  U total = 0, credit = 0, extra = 0, extra_equal = 0;
  W m2 = S;
  constexpr U cubic_scale = 1024;
  W m3 = cubic_scale;
  std::map<State, U> groups;
  int g1 = -1, g2 = -1;
  // In the far range combine consecutive primes. Distribution at end dominates
  // earlier stop losses; use earliest denominator/threshold and highest cap.
  int bp = 0, ba = 0, count = 0;
  std::vector<Base> common_nodes;
  U early_joint = small_joint(pp, caps, core, k, limit, common_nodes);
  auto late = late_slopes(pp, caps, k);
  U late_joint = 0;
  Vec prefix(saved_heights + 1);
  U joint = early_joint;
  Vec common(saved_heights + 1);
  common[1] = S;
  Vec exact(1025);
  exact[1] = S;
  U mean = S;
  for (int p : pp) {
    int a = caps[p];
    Law f = factor(p, a);
    if (p > b && p <= 499) {
      joint = add(joint, conditional_credit(pp, caps, p, k, common_nodes,
                                            smooth, common, late.at(p)));
      common_evolve(common, p, a);
    }
    if (p == 503) {
      for (auto n : common_nodes)
        if (n.tau <= saved_heights)
          for (int w = 1; w * n.tau <= saved_heights; w++)
            prefix[w * n.tau] =
                add(prefix[w * n.tau], prod(n.weight, common[w], false));
    }
    if (p >= 503 && p <= last_joint_prime)
      late_joint = add(late_joint, late_credit(prefix, late.at(p), p, a, k));
    if (p > b) {
      if (p < 2000)
        total = add(total,
                    std::min(loss(full, p, a), exact_loss(exact, mean, p, a)));
      else {
        if (!count) {
          bp = p;
          ba = a;
        }
        count++;
      }
      if (p < k) {
        U split = rough_credit(nodes, smooth, pp, k, p, a, b, caps);
        extra_equal = add(extra_equal, split);
        extra = add(extra, std::max(split, exact_rough_credit(nodes, smooth, pp,
                                                              k, p, a, caps)));
        int h1 = (k - 1) / p, h2 = (k - 1) / p / p;
        if (h1 != g1 || h2 != g2) {
          groups = grouping(nodes, smooth, k, p);
          g1 = h1;
          g2 = h2;
        }
        credit = add(credit, gain(groups, rough, p, a));
      }
    }
    if (p < 2000) {
      exact_evolve(exact, f);
      U d = U(DEN - a) * (p - 1);
      mean = up(W(mean) * (d + DEN), d);
    }
    if (p > 100000 && full.size() > J + 1) {
      Vec coarse(J + 1);
      for (size_t j = 0; j < full.size(); j++)
        coarse[(j + 3) / 4] = add(coarse[(j + 3) / 4], full[j]);
      full.swap(coarse);
    }
    evolve(full, f, true, full.size() > J + 1);
    if (p > b && p < k)
      evolve(rough, f, false, true);
    W den = W(DEN - a) * (p - 1) * (p - 1);
    W inc = (m2 * DEN * (3 * p - 1) + den - 1) / den;
    m2 += inc;
    W t = p - 1, cubic_den = W(DEN - a) * t * t * t;
    W cubic_num = m3 * DEN * (7 * t * t + 12 * t + 6);
    m3 += cubic_num / cubic_den + (cubic_num % cubic_den != 0);
    if (count && (p - bp >= bp / 400 || p == pp.back())) {
      U l = loss(full, bp, ba);
      l = up(W(l) * (DEN - ba), DEN - a);
      total = add(total, narrow(W(count) * l));
      count = 0;
    }
  }
  // p_(78498)=999983; log(78498)+log(log(78498))-3 > 10.
  U reserve = up(m2, W(pp.size()) * (high == 1000000 ? 100 : 144));
  U index_constant = high == 1000000 ? 11 : 14;
  U cubic_reserve = up(W(S) * 320 * m3,
                       W(cubic_scale) * 27 * index_constant * index_constant *
                           (20 * index_constant - 141) * pp.size() * pp.size());
  U quadratic_reserve = reserve;
  reserve = std::min(reserve, cubic_reserve);
  U upper =
      add(add(first, total) - credit - extra - joint - late_joint, reserve);
  std::cout << "K " << k << " base " << first << " scalar " << total
            << " credit " << credit << " equal_allocation " << extra_equal
            << " extra " << extra << " early_joint " << early_joint << " joint "
            << joint << " late_joint " << late_joint << " quadratic_reserve "
            << quadratic_reserve << " tail_reserve " << reserve << " total "
            << upper << " denominator " << S << "\n";
  if (upper < S) {
    std::cout << "CERTIFIED minimum modulus at most " << k - 1 << "\n";
    return 0;
  }
  std::cout << "No certificate at this cutoff\n";
  return 1;
}
