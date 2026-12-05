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
#ifndef R4_LOG_HEIGHT
#define R4_LOG_HEIGHT 34
#endif
constexpr int J = 32 * R4_LOG_HEIGHT;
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
      W num = j == end ? W(DEN) * t
                       : (W(DEN) * t > W(a) * (p - 1) * V
                              ? W(DEN) * t - W(a) * (p - 1) * V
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
  U pden = U(p) * (DEN - caps[p]);
  U zero = down(W(S) * (pden - DEN), pden);
  gen_tilt(ps, caps, i + 1, n, tau, limit, prod(prob, zero, false), nodes);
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
  if (W(a) * (p - 1) > DEN)
    throw std::runtime_error("small cutoff not saturated");
  // For n*p>=K the single divisor n makes Z>=1/(p-1)>=delta.
  // Only the following finite list can contribute to the shortfall.
  std::vector<Base> ns;
  gen_tilt(old, caps, 0, 1, 1, (k - 1) / p, S, ns);
  U gap = 0;
  std::vector<U> ds;
  for (auto node : ns) {
    U n = node.n, weight = S;
    for (int q : old) {
      int e = 0;
      while (n % q == 0) {
        n /= q;
        e++;
      }
      U den = U(q) * (DEN - caps[q]);
      if (!e)
        weight = up(W(weight) * (den - DEN), den);
      else {
        W dd = W(den) * q;
        for (int z = 1; z < e; z++)
          dd *= q;
        weight = up(W(weight) * DEN * (q - 1), dd);
      }
    }
    divisor_list(node.n, old, ds);
    U z = 0;
    for (U d : ds) {
      U pe = p;
      while (d * pe < U(k))
        pe *= p;
      z = add(z, down(W(S) * p, W(pe) * (p - 1)));
    }
    if (W(a) * S > W(DEN) * z)
      gap = add(gap, up(W(weight) * (W(a) * S - W(DEN) * z), W(S) * DEN));
  }
  U threshold = down(W(S) * a, DEN),
    removed = threshold > gap ? threshold - gap : 0;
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
#include "bellman_r4.h"
#include "census_r3.h"
#include "conditional_r2.h"
#include "exact_credit_r2.h"
#include "exact_r3.h"
#include "extension_r3.h"
#include "fixtures_r4.h"
#include "grouped_r4.h"
#include "height_r4.h"
#include "hist_r3.h"
#include "late_r4.h"
#include "mask_r4.h"
#include "profiles_r4.h"
#include "parallel_r3.h"
#include "parallel_r4.h"
#include "prefix_r2.h"
#include "primebound_r4.h"
#include "extension_r4.h"
#include "scalar_r2.h"
#include "small_bell_r4.h"
#include "stopping_r3.h"
#include "stopping_r4.h"
#include "regression_r4.h"
int main(int argc, char **argv) {
  if(argc==2 && std::string(argv[1])=="--r4-fixtures"){regression_r4();return 0;}
  if (argc == 2 && std::string(argv[1]) == "--r3-fixtures") {
    fixtures_r3();
    return 0;
  }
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
  int k = argc == 2 ? std::stoi(argv[1]) : 13225;
  constexpr int b = 23, high = 10000000;
  constexpr U limit = 1000000000000ULL;
  if (argc > 2 || k < 12000 || k > 13500) {
    std::cerr << "require 12000 <= K <= 13500\n";
    return 2;
  }
  auto pp = sieve(high);
  std::vector<int> core;
  for (int p : pp)
    if (p <= b)
      core.push_back(p);
  U first = 0;
  std::vector<int> caps(high + 1, 4180);
  std::vector<std::pair<int,int>> farcaps{{100004,4180},{high+1,5000}};
  {
    const char *override_path = std::getenv("R4_SCHEDULE");
    if (!override_path)
      override_path = "schedule_r4.txt";
    std::ifstream in(override_path);
    for (int p : pp) {
      if (p > 100003)
        break;
      int q, a;
      if (!(in >> q >> a) || q != p || a < 0 || a > 5000)
        throw std::runtime_error("invalid full schedule");
      caps[p] = a;
    }
    in >> std::ws;
    if (in.peek() != std::char_traits<char>::eof()) {
      int marker, far;
      if (!(in >> marker >> far) || marker != 0 || far < 0 || far > 5000)
        throw std::runtime_error("invalid far cap");
      farcaps={{100004,far}};
      int lower,value;
      while(in>>lower){
        if(!(in>>value)||lower<=farcaps.back().first||lower>300000000||
           value<0||value>5000)throw std::runtime_error("invalid far band");
        farcaps.push_back({lower,value});
      }
      if(!in.eof())throw std::runtime_error("invalid schedule suffix");
      if(farcaps.size()==1)farcaps.push_back({high+1,5000});
      for(size_t i=0;i<farcaps.size()&&farcaps[i].first<=high;++i){
        int end=i+1<farcaps.size()?std::min(high+1,farcaps[i+1].first):high+1;
        std::fill(caps.begin()+farcaps[i].first,caps.begin()+end,farcaps[i].second);
      }
    }
    std::string junk;
    if (in >> junk)
      throw std::runtime_error("trailing schedule data");
  }
  make_extra_blocks_r4(farcaps);
  std::vector<int> block;
  for (int p : core) {
    if (p > 7 || caps[p])
      break;
    block.push_back(p);
  }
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
  Vec full(4 * J + 1);
  full[0] = S;
  constexpr U cubic_scale = 1024;
  W m3 = cubic_scale;
  std::map<State, U> groups;
  int g1 = -1;
  int bp = 0, ba = 0, count = 0;
  auto late = late_slopes(pp, caps, k);
  U bell = 0, general_bell = 0;
  std::map<U, U> stored_terminal, mask_values;
  auto heights = large_height::sweep(pp, caps, k);
  auto maskstages = mask_core::stages(pp, k);
  {
    auto bank = late_bank(pp, caps, k, late, nodes);
    std::vector<Base> mask_nodes;
    for (auto n : nodes)
      if (n.n <= 500000 && n.weight)
        mask_nodes.push_back(n);
    auto profile_stages = profiles_r4::stages(pp,k);
    Vec mask_results(mask_nodes.size());
    parallel_r4(mask_nodes.size(), [&](size_t i) {
      if(mask_nodes[i].n<=5000) mask_results[i] = mask_core::evaluate(mask_nodes[i], maskstages, caps, k,
                                            heights, bank, late);
      mask_results[i]=std::max(mask_results[i],profiles_r4::evaluate(mask_nodes[i],profile_stages,caps,k,bank,late,mask_nodes[i].n<=600?64:mask_nodes[i].n<=1800?48:mask_nodes[i].n<=10000?18:0));
    });
    for (size_t i = 0; i < mask_nodes.size(); i++)
      mask_values[mask_nodes[i].n] = mask_results[i];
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
    std::vector<Base> reps;
    for (const auto &kv : bell_groups)
      reps.push_back(kv.second);
    Vec results(reps.size()), general(reps.size());
    parallel_r3(reps.size(), [&](size_t i) {
      results[i] =
          early_bell(pp, caps, k, late, bank, shortbank, reps[i], general[i]);
    });
    size_t i = 0;
    for (const auto &kv : bell_groups) {
      general_bell =
          add(general_bell, prod(kv.second.weight, general[i], false));
      U val = results[i++];
      bell = add(bell, prod(kv.second.weight, val, false));
      values[kv.first] = val;
    }
    {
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
      stored_terminal = terminal;

    }
  }
  DivCensus census(nodes, pp, core, k);
  auto early_begin = std::lower_bound(pp.begin(), pp.end(), 29);
  size_t early_count =
      std::lower_bound(pp.begin(), pp.end(), 503) - early_begin;
  Vec early_exclusion(early_count);
  parallel_r3(early_count, [&](size_t i) {
    int p = early_begin[i];
    early_exclusion[i] = census_gain(census, pp, k, p, caps[p], caps);
  });
  Vec exact(32769);
  exact[1] = S;
  Vec integer_rough(8193);
  integer_rough[1] = S;
  ScalarTable scalar_table;
  U alt_total = 0;
  U unified = 0;
  U mean = S;
  int previous_prime=0;
  for (int p : pp) {
    int a = caps[p];
    Law f = factor(p, a);

    if (p > b) {
      if (p <= 997)
        alt_total = add(alt_total, lower_loss(exact, mean, p, a));
      else
        alt_total = add(alt_total, scalar_table.charge(p, a));
      if (p < k) {
        if (p >= 503) {
          int h1 = (k - 1) / p;
          if (h1 != g1) {
            groups = census.groups(h1, 0).at(0);
            g1 = h1;
          }
        }
        if (p < 503)
          unified = add(
              unified,
              early_exclusion[std::lower_bound(early_begin,
                                               early_begin + early_count, p) -
                              early_begin]);
        else
          unified = add(unified, integer_gain(groups, integer_rough, p, a));
      }
    }
    scalar_table.step(p, a, f);
    if (p <= 997) {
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
    if (p <= 100003)
      evolve(full, f, true, full.size() > J + 1);
    else {
      if (count && ba!=a) {
        hist_block(full,bp,previous_prime,count,ba);
        count=0;
      }
      if (!count) {
        bp = p;
        ba = a;
      }
      if (ba != a)
        throw std::runtime_error("cap changes inside histogram block");
      ++count;
      if (p - bp >= bp / 500 || p == pp.back()) {
        hist_block(full, bp, p, count, a);
        count = 0;
      }
    }
    if (p > b && p < k) {

      lower_evolve(integer_rough, f);
    }
    previous_prime=p;
    W t = p - 1, cubic_den = W(DEN - a) * t * t * t;
    W cubic_num = m3 * DEN * (7 * t * t + 12 * t + 6);
    m3 += cubic_num / cubic_den + (cubic_num % cubic_den != 0);
  }
  U more = 0, last_tail = 0, tail_index = 0;
  U reserve = extension_r4(full, m3, farcaps, more, last_tail, tail_index);
  prime_index_r4(pp, tail_index);
  grouped_core::attach_terminal(heights,nodes,core,pp,caps,k,stored_terminal,mask_values);
  W weighted_terminal=0;
  for(auto n:nodes) if(auto it=stored_terminal.find(n.n);it!=stored_terminal.end())
    weighted_terminal+=W(n.weight)*it->second;
  U rough_only=down(weighted_terminal,S);
  U best_joint = small_backward(pp, core, caps, k, std::move(stored_terminal));

  U upper = add(add(first, alt_total) - unified - best_joint, reserve);
  U floor23 = std::max(stopping_floor(pp, caps, k, 23),stopping_floor_r4(pp,caps,k));
  // Interpolate the joint total bound with the scalar-only future bound.
  U stopping =
      add(first,rough_only) > best_joint ? prod(floor23, add(first,rough_only) - best_joint, false) : 0;
  upper -= stopping;
  std::cout << "K " << k << " base " << first << " prefix_union "
            << initial_union << " scalar " << alt_total << " excluded "
            << unified << " general_bell " << general_bell << " bell " << bell
            << " joint " << best_joint << " rough_only " << rough_only << " floor23 "
            << floor23 << " stopping " << stopping << " far " << more
            << " infinite " << last_tail << " total " << upper
            << " denominator " << S << "\n";
  if (upper < S) {
    std::cout << "CERTIFIED minimum modulus at most " << k - 1 << "\n";
    return 0;
  }
  std::cout << "No certificate at this cutoff\n";
  return 1;
}
