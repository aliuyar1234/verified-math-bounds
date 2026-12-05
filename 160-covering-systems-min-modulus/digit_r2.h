#pragma once
// Generalized exponent law after exposing a bounded digit block and its tail.
// Tail probabilities use exact dyadic enclosures. Product exponents are small
// at all calls that materialize an integer power.
struct Chunk {
  int p, s, end, a;
};
struct DigitLaw {
  int p, end;
  std::vector<Chunk> chunks;
  // Returns an enclosure of P(exponent >= e). Further unseen digits cannot
  // match.
  U survival(int e, bool upper) const {
    if (!e)
      return S;
    if (e > end)
      return 0;
    U mass = S;
    for (auto block : chunks) {
      int n = std::min(e, block.end) - block.s;
      if (n <= 0)
        break;
      U den = DEN - block.a;
      mass = upper ? up(W(mass) * DEN, U(p) * den)
                   : down(W(mass) * DEN, U(p) * den);
      for (int j = 1; j < n; j++)
        mass = upper ? up(mass, p) : mass / p;
    }
    return mass;
  }
};
DigitLaw empty_digit(int p) { return {p, 0, {}}; }
struct Atom {
  U n, lo, hi;
  int h;
};
void core_atoms(const std::vector<DigitLaw> &laws, unsigned i, U n, int h, U lo,
                U hi, U limit, std::vector<Atom> &out) {
  if (i == laws.size()) {
    out.push_back({n, lo, hi, h});
    return;
  }
  const auto &l = laws[i];
  U power = 1;
  for (int e = 0; e <= l.end && power <= limit / n; e++) {
    U prevlo = l.survival(e, false), prevhi = l.survival(e, true);
    U nextlo = l.survival(e + 1, false), nexthi = l.survival(e + 1, true);
    U masslo = prevlo > nexthi ? prevlo - nexthi : 0;
    core_atoms(laws, i + 1, n * power, h * (e + 1), prod(lo, masslo, false),
               prod(hi, prevhi - nextlo, true), limit, out);
    if (power > limit / n / l.p)
      break;
    power *= l.p;
  }
}
// Raw moments of the complete or partial product law as Euler factors. For
// the infinite geometric tail use exact sums of the forward differences.
U moment_factor(const DigitLaw &l, int degree) {
  W value = S;
  auto powint = [](U x, int j) {
    W z = 1;
    while (j--)
      z *= x;
    return z;
  };
  for (auto block : l.chunks) {
    for (int e = block.s + 1; e <= std::min(block.end, 64); e++)
      value +=
          W(l.survival(e, true)) * (powint(e + 1, degree) - powint(e, degree));
    if (block.end > 64) {
      // For e=65+j the kth forward difference increases by a factor at
      // most ((67+j)/(65+j))^3 < 9/8 at each step. p>=2.
      W d = powint(66, degree) - powint(65, degree);
      value += up(W(l.survival(65, true)) * d * 8 * l.p, 8 * l.p - 9);
    }
  }
  return narrow(value);
}
U digit_local(int K, const Chunk &block, const std::vector<DigitLaw> &laws,
              U limit) {
  std::vector<DigitLaw> others;
  U activation = S, mean = S;
  std::vector<int> primes;
  for (const auto &l : laws) {
    if (l.p == block.p) {
      activation = l.survival(block.s, true);
      continue;
    }
    if (!l.end)
      continue;
    others.push_back(l);
    primes.push_back(l.p);
    mean = prod(mean, moment_factor(l, 1), true);
  }
  const U p = block.p, a = block.a;
  U oldpw = 1;
  for (int j = 0; j < block.s; j++)
    oldpw *= p;
  int width = block.end - block.s;
  auto weight = [&](U d, bool upper) {
    int e = 1;
    U pe = p;
    while (W(d) * oldpw * pe < U(K)) {
      ++e;
      pe *= p;
    }
    if (e > width)
      return U(0);
    U num =
        upper ? up(W(S) * p, W(pe) * (p - 1)) : down(W(S) * p, W(pe) * (p - 1));
    if (width <= 64) {
      U tail = upper ? S / (p - 1) : up(S, p - 1);
      for (int j = 0; j < width; j++)
        tail = upper ? tail / p : up(tail, p);
      num = num > tail ? num - tail : 0;
    }
    return num;
  };
  U all = weight(K, true);
  mean = prod(mean, all, true);
  for (U d = 1; d * oldpw * p < U(K); d++) {
    U z = d, m = S;
    for (auto &l : others) {
      int e = 0;
      while (z % l.p == 0) {
        ++e;
        z /= l.p;
      }
      if (e)
        m = prod(m, l.survival(e, false), false);
    }
    if (z != 1)
      continue;
    U sub = all > weight(d, true) ? all - weight(d, true) : 0;
    // all is upper. Take the lower endpoint in the subtracted difference.
    U full_lo = weight(K, false), w_hi = weight(d, true);
    sub = full_lo > w_hi ? full_lo - w_hi : 0;
    mean -= prod(m, sub, false);
  }
  if (a) {
    std::vector<Atom> atoms;
    core_atoms(others, 0, 1, 1, S, S, limit, atoms);
    std::vector<U> ds;
    U reduction = 0;
    for (auto v : atoms) {
      if (!v.lo)
        continue;
      divisor_list(v.n, primes, ds);
      U z = 0;
      for (U d : ds)
        z = add(z, weight(d, false));
      reduction =
          add(reduction, prod(v.lo, std::min(z, down(W(S) * a, DEN)), false));
    }
    mean -= reduction;
  }
  return prod(activation, up(W(mean) * DEN, DEN - a), true);
}
