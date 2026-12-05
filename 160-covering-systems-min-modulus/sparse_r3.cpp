#define main r3_library_main
#include "certify_r3.cpp"
#undef main
int main(int argc, char **argv) {
  int k = argc > 1 ? std::stoi(argv[1]) : 13278;
  int cut = argc > 2 ? std::stoi(argv[2]) : 23;
  auto pp = sieve(10000000);
  std::vector<int> caps(10000001, 4180);
  std::ifstream in(argc > 3 ? argv[3] : "schedule_r3.txt");
  int p, a;
  while (in >> p >> a) {
    if (p == 0)
      std::fill(caps.begin() + 100004, caps.end(), a);
    else
      caps.at(p) = a;
  }
  // Upper bound at the unit prefix. E(Z-delta)_+ can only grow if
  // every old divisor except 1 is allowed at every new exponent.
  Vec ordinary(32769);
  ordinary[1] = S;
  Vec hist(4 * J + 1);
  hist[0] = S;
  U mean = S, finite = 0;
  W m3 = 1024;
  for (int p : pp) {
    if (p <= cut)
      continue;
    int a = caps[p];
    if (p <= 50000) {
      // h/(p-1) minus the universally excluded prime powers below k.
      U den = p - 1;
      U excluded = 0;
      for (U pow = p; pow < U(k); pow *= p)
        excluded += S / pow;
      W threshold = W(a) * S + W(DEN) * excluded;
      W cost = W(mean) * DEN;
      W deduct = 0;
      for (size_t h = 1; h < ordinary.size(); h++)
        if (ordinary[h])
          deduct += W(ordinary[h]) * std::min(W(h) * DEN, threshold * den / S);
      U charge = up(cost - deduct, W(den) * (DEN - a));
      finite = add(finite, charge);
    } // the remaining primes are charged in consecutive blocks below
    auto f = factor(p, a);
    if (p <= 50000) {
      lower_evolve(ordinary, f);
      U d = U(DEN - a) * (p - 1);
      mean = up(W(mean) * (d + DEN), d);
    }
    if (p > 100000 && hist.size() > J + 1) {
      Vec coarse(J + 1);
      for (size_t j = 0; j < hist.size(); j++)
        coarse[(j + 3) / 4] = add(coarse[(j + 3) / 4], hist[j]);
      hist.swap(coarse);
    }
    evolve(hist, f, true, hist.size() > J + 1);
    static int start = 0, mn = 0, mx = 0, count = 0;
    if (p > 50000) {
      if (!count)
        start = p, mn = mx = a;
      mn = std::min(mn, a);
      mx = std::max(mx, a);
      ++count;
      if (p - start >= start / 200 || p == pp.back()) {
        finite = add(finite,
                     narrow(W(count) * up(W(loss(hist, start, mn)) * (DEN - mn),
                                          DEN - mx)));
        count = 0;
      }
    }
    W t = p - 1, den = W(DEN - a) * t * t * t,
      z = m3 * DEN * (7 * t * t + 12 * t + 6);
    m3 += z / den + (z % den != 0);
  }
  U ext = 0, rest = 0, index = 0;
  U tail = certified_extension_r3(hist, m3, pp, ext, rest, index);
  prime_index_r3(pp, index);
  std::cout << "prefix " << cut << " finite " << finite << " tail " << tail
            << " total " << add(finite, tail) << " denominator " << S << "\n";
}
