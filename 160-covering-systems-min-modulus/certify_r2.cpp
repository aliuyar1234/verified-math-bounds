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
void lower_evolve(Vec &mass, const Law &law) {
  Vec next(mass.size());
  for (size_t h = 1; h < mass.size(); ++h) {
    U m = mass[h];
    if (!m)
      continue;
    next[h] = add(next[h], prod(m, law.zeroLo, false));
    for (auto &f : law.terms) {
      size_t dest = h * f.d;
      dest = std::min(dest, mass.size() - 1);
      next[dest] = add(next[dest], prod(m, f.probLo, false));
    }
  }
  mass.swap(next);
}
U lower_loss(const Vec &mass, U mean, int p, int a) {
  W cost = W(mean) * DEN;
  U threshold = U(a) * (p - 1);
  for (size_t h = 1; h < mass.size(); ++h)
    cost -= W(mass[h]) * std::min(U(h) * DEN, threshold);
  return up(cost, W(DEN - a) * (p - 1));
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
#include "bellman_r2.h"
#include "conditional_r2.h"
#include "exact_credit_r2.h"
#include "far_tail_r2.h"
#include "late_r2.h"
#include "prefix_r2.h"
#include "rough_exact.h"
#include "scalar_r2.h"
#include "small_bell_r2.h"
int main(int argc, char **argv) {
  if (argc > 2 && std::string(argv[1]) == "--prefix-fixture") {
    std::vector<int> block;
    for (int i = 3; i < argc; i++)
      block.push_back(std::stoi(argv[i]));
    std::cout << prefix_union(std::stoi(argv[2]), block) << "\n";
    return 0;
  }
  if (argc == 2 && std::string(argv[1]) == "--r2-distributions") {
    ScalarTable table;
    table.step(2, 0, factor(2, 0));
    table.step(997, 3800, factor(997, 3800));
    table.step(1009, 2400, factor(1009, 2400));
    U scalar = table.charge(1013, 34);
    SmallRow row{
        37, 600, 13277 / 37, 13277 / 37 / 37, {{1, S / 2}, {2, S / 2}}};
    Vec blank(saved_heights + 1);
    U response = small_response(11, 30, 8, 13278, {row}, blank);
    std::cout << scalar << " " << response << "\n";
    return 0;
  }
  if (argc == 2 && std::string(argv[1]) == "--r2-fixture") {
    int k = 13278, p = 31;
    std::vector<int> primes = sieve(p), caps(p + 1);
    caps[29] = 1200;
    std::vector<int> ds = {1, 2, 3, 6};
    auto value = unified_gain({{6, S, 4}}, ds, primes, k, p, 350, caps);
    Vec row = {0, S / 8, S / 4, S / 20};
    U z = S / 16, b = S / 3;
    auto d =
        diff_step(row, 1, 29, 2700, z, z, b, factor(29, 2700), factor(29, 0));
    std::cout << value << " " << d << "\n";
    return 0;
  }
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
  int k = argc > 1 ? std::atoi(argv[1]) : 13491,
      b = argc > 2 ? std::atoi(argv[2]) : 23;
  int high = argc > 3 ? std::atoi(argv[3]) : 10000000;
  U limit = argc > 4 ? std::strtoull(argv[4], nullptr, 10) : 1000000000000ULL;
  if (argc > 5 || b != 23 || k < 2 || k > 14586 ||
      (high != 1000000 && high != 10000000) || limit > 1000000000000ULL ||
      limit < 1) {
    std::cerr << "require B=23, 2<=K<=14586, high=1000000 or 10000000, "
                 "1<=limit<=1e12\n";
    return 2;
  }
  auto pp = sieve(high);
  std::vector<int> core;
  for (int p : pp)
    if (p <= b)
      core.push_back(p);
  U first = 0;
  std::vector<int> caps(high + 1, 4180);
  {
    const char *override_path = std::getenv("R2_SCHEDULE");
    if (!override_path)
      override_path = "schedule_r2.txt";
    std::ifstream in(override_path);
    for (int p : pp) {
      if (p > 100003)
        break;
      int q, a;
      if (!(in >> q >> a) || q != p || a < 0 || a > 5000)
        throw std::runtime_error("invalid full schedule");
      caps[p] = a;
    }
    std::string junk;
    if (in >> junk)
      throw std::runtime_error("trailing schedule data");
  }
  std::vector<int> smooth;
  for (int d = 1; d < k; d++) {
    int t = d;
    for (int p : core)
      while (t % p == 0)
        t /= p;
    if (t == 1)
      smooth.push_back(d);
  }
  int prefix_end =
      std::getenv("R2_PREFIX") ? std::atoi(std::getenv("R2_PREFIX")) : 7;
  bool swap29 = prefix_end == 1929;
  if (!swap29 && (prefix_end < 2 || prefix_end > 31))
    throw std::runtime_error("invalid prefix");
  std::vector<int> block;
  for (int p : pp) {
    if (p > 31)
      break;
    if (swap29 ? (p <= 19 || p == 29) : p <= prefix_end) {
      block.push_back(p);
      caps[p] = 0;
    }
  }
  int skip = std::max(b, swap29 ? 29 : prefix_end);
  U initial_union = prefix_union(k, block);
  first = initial_union;
  std::vector<int> old = block;
  for (int p : core) {
    if (std::find(block.begin(), block.end(), p) != block.end())
      continue;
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
  int bp = 0, ba = 0, max_a = 0, count = 0;
  std::vector<Base> common_nodes;
  U early_joint = 0;
  common_nodes = nodes;
  auto late = late_slopes(pp, caps, k);
  U bell = 0, core_bell = 0;
  if (!std::getenv("R2_SKIP_BELL")) {
    auto bank = late_bank(pp, caps, k, late, nodes);
    // Large smooth integers contribute via a conservative matching profile.
    // Cache by the full set of small divisors and the initial divisor count.
    std::map<std::pair<int, Vec>, Base> bell_groups;
    for (auto node : nodes) {
      if (node.n > 10000000 || node.tau > saved_heights || !node.weight)
        continue;
      int cap = (k - 1) / 29;
      Vec bits(cap / 64 + 1);
      for (int d = 1; d <= cap; d++)
        if (node.n % d == 0)
          bits[d / 64] |= U(1) << (d % 64);
      auto [it, inserted] =
          bell_groups.try_emplace({node.tau, bits}, Base{node.n, 0, node.tau});
      it->second.weight = add(it->second.weight, node.weight);
    }
    ShortBank shortbank;
    for (int p : pp) {
      if (p >= 503)
        break;
      if (p < 29)
        continue;
      shortbank.rows[p] = short_rows(pp, caps, p, k);
      shortbank.slopes[p] = future_slope(pp, caps, p, k);
    }
    std::map<std::pair<int, Vec>, U> values;
    for (auto &kv : bell_groups) {
      U val = early_bell(pp, caps, k, late, bank, shortbank, kv.second);
      bell = add(bell, prod(kv.second.weight, val, false));
      values[kv.first] = val;
    }
    if (!swap29 && prefix_end <= 23) {
      std::map<U, U> terminal;
      for (auto n : nodes)
        if (n.n <= 10000000 && n.tau <= saved_heights) {
          int cap = (k - 1) / 29;
          Vec bits(cap / 64 + 1);
          for (int d = 1; d <= cap; d++)
            if (n.n % d == 0)
              bits[d / 64] |= U(1) << (d % 64);
          auto it = values.find({n.tau, bits});
          if (it != values.end())
            terminal[n.n] = it->second;
        }
      core_bell = small_backward(pp, core, caps, k, std::move(terminal));
    }
  }
  U late_joint = 0;
  Vec prefix(saved_heights + 1);
  U joint = early_joint;
  Vec common(saved_heights + 1);
  common[1] = S;
  Vec exact(32769);
  exact[1] = S;
  Vec integer_rough(8193);
  integer_rough[1] = S;
  ScalarTable scalar_table;
  U alt_total = 0;
  U unified = 0;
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
    if (p > skip) {
      if (p <= 997)
        alt_total = add(alt_total, lower_loss(exact, mean, p, a));
      else
        alt_total = add(alt_total, scalar_table.charge(p, a));
      if (p <= 63541)
        total = add(total,
                    std::min(loss(full, p, a), lower_loss(exact, mean, p, a)));
      else {
        if (!count) {
          bp = p;
          ba = max_a = a;
        }
        ba = std::min(ba, a);
        max_a = std::max(max_a, a);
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
        if (p < 503)
          unified =
              add(unified, unified_gain(nodes, smooth, pp, k, p, a, caps));
        else
          unified = add(unified, integer_gain(groups, integer_rough, p, a));
      }
    }
    scalar_table.step(p, a, f);
    if (p <= 63541) {
      lower_evolve(exact, f);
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
    if (p > b && p < k) {
      evolve(rough, f, false, true);
      lower_evolve(integer_rough, f);
    }
    W den = W(DEN - a) * (p - 1) * (p - 1);
    W inc = (m2 * DEN * (3 * p - 1) + den - 1) / den;
    m2 += inc;
    W t = p - 1, cubic_den = W(DEN - a) * t * t * t;
    W cubic_num = m3 * DEN * (7 * t * t + 12 * t + 6);
    m3 += cubic_num / cubic_den + (cubic_num % cubic_den != 0);
    if (count && (p - bp >= bp / 400 || p == pp.back())) {
      U l = loss(full, bp, ba);
      l = up(W(l) * (DEN - ba), DEN - max_a);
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
  U more = 0, last_tail = 0;
  if (high == 10000000)
    reserve = std::min(reserve, extended_tail(full, m3, pp, more, last_tail));
  U original_joint = add(joint, late_joint);
  U best_joint = std::max({original_joint, bell, core_bell});
  U upper = add(add(first, std::min(total, alt_total)) -
                    std::max(add(credit, extra), unified) - best_joint,
                reserve);
  std::cout << "K " << k << " base " << first << " prefix_union "
            << initial_union << " scalar " << total << " scalar_integer "
            << alt_total << " credit " << credit << " equal_allocation "
            << extra_equal << " extra " << extra << " early_joint "
            << early_joint << " joint " << joint << " late_joint " << late_joint
            << " quadratic_reserve " << quadratic_reserve << " far " << more
            << " infinite " << last_tail << " unified " << unified << " bell "
            << bell << " core_bell " << core_bell << " best_joint "
            << best_joint << " tail_reserve " << reserve << " total " << upper
            << " denominator " << S << "\n";
  if (upper < S) {
    std::cout << "CERTIFIED minimum modulus at most " << k - 1 << "\n";
    return 0;
  }
  std::cout << "No certificate at this cutoff\n";
  return 1;
}
