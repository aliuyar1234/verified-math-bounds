#pragma once
#include "exact_credit_r2.h"
#include "exact_r3.h"
#include "hist_r3.h"
#include "mask_r4.h"
#include "small_bell_r4.h"
#include "stopping_r3.h"
void fixtures_r3() {
  for (int p : {503, 997, 5003})
    for (int h : {1, 8, 90, 128, 255, 1400, 3000})
      for (int k : {12501, 13278}) {
        int j = (k - 1) / p, d = std::min(j, 3);
        std::cout << "profile " << h << " " << p << " " << j << " " << d << " "
                  << profile_increment(h, p, 3000, j, d) << "\n";
      }
  for (auto pq : {std::pair{29, 503}, std::pair{5003, 20011}}) {
    auto [p, q] = pq;
    std::vector<int> ps{p, q}, caps(q + 1, 0);
    caps[p] = 3400;
    caps[q] = 3700;
    auto u = large_height::sweep(ps, caps, 13278);
    for (int h : {1, 8, 16, 79, 500, 1024, 1025, 1280, 1500, 2048, 8192}) {
      int b = u.grid.index(h);
      std::cout << "height " << p << " " << q << " " << h << " " << u.grid.lo[b]
                << " " << u.all[b] << " " << u.exit[b] << "\n";
    }
  }
  auto weights = far_activations(503, 509, 2, 3400);
  for (int j = 0; j <= 5; j++)
    std::cout << "block " << j << " " << weights[j] << "\n";
  Vec hist(J + 1);
  hist[0] = S;
  hist_block(hist, 29, 31, 2, 3400);
  for (int j : {0, 32, 50, 51, 64, 80, 96, 128, 160, 192}) {
    U tail = 0;
    for (size_t i = j; i < hist.size(); i++)
      tail = add(tail, hist[i]);
    std::cout << "hist " << j << " " << tail << "\n";
  }
  auto pp = sieve(503);
  auto stages = mask_core::stages(pp, 13278);
  for (auto &stage : stages)
    for (auto x : stage.states)
      std::cout << "mask " << stage.p << " " << x.r << " " << x.s << " "
                << x.miss << " " << x.hit << "\n";
  std::vector<int> primes{29, 31, 37, 43};
  std::vector<int> caps(44, 0);
  std::cout << "stop " << stopping_floor(primes, caps, 13278, 23) << "\n";
  {
    std::vector<int> cap(8, 0);
    cap[3] = 450;
    cap[5] = 700;
    for (U n : {1, 6, 30, 72})
      std::cout << "corepair " << n << " "
                << core_pair_response(n, 7, 13, 420, 13278, {2, 3, 5, 11})
                << "\n";
    std::cout << "small " << small_loss(200, 7, 850, {2, 3, 5}, cap, 10000)
              << "\n";
    auto ps = sieve(503), core = sieve(23);
    std::vector<int> caps(504, 0);
    caps[29] = 1200;
    std::vector<Base> nodes{{6, S, 4}};
    DivCensus census(nodes, ps, core, 13278);
    std::cout << "census " << census_gain(census, ps, 13278, 31, 350, caps)
              << "\n";
    for (int q : {29, 503})
      for (int h : {3, 17, 100, 1000})
        for (int v : {1, 2, 3})
          std::cout << "layer " << h << " " << q << " " << v << " "
                    << large_height::increment(h, q, 1700, 13278, v) << "\n";
    std::cout << "layersum " << higher_bound(145, 9015, 12345, 29) << "\n";
  }
  {
    std::vector<int> ps{29, 31, 37, 43, 47, 503}, caps(504, 0);
    for (int q : ps)
      caps[q] = (q == 503 ? 400 : 900);
    auto u = large_height::sweep(ps, caps, 13278);
    auto stages = mask_core::stages(ps, 13278);
    auto late = late_slopes(ps, caps, 13278);
    for (auto n :
         std::vector<Base>{{1, S, 1}, {6, S, 4}, {30, S, 8}, {72, S, 12}}) {
      EndBank bank{{}, 26};
      bank.rows[profile_id(n.n, 26)] = Vec(saved_heights + 1);
      bank.response[profile_id(n.n,26)]=Vec(saved_heights+1);
      grouped_core::Profile g;
      g.tau = n.tau;
      g.lo.resize(13277 / 29 + 1);
      for (size_t d = 1; d < g.lo.size(); d++)
        g.lo[d] = g.lo[d - 1] + (n.n % d == 0);
      g.hi = g.lo;
      U a = grouped_core::profile_gain(g, ps, caps, 13278, u);
      U b = mask_core::evaluate(n, stages, caps, 13278, u, bank, late);
      std::cout << "chain " << n.n << " " << n.tau << " " << a << " " << b
                << "\n";
    }
  }
  U a = large_height::A;
  for (int right : {0, 300, 1200, 4800, 9000}) {
    U lo = down(W(S) * right, DEN), hi = up(W(S) * right, DEN);
    U zero = a / 7, one = a / 6, two = a / 11;
    auto f = factor(29, 2700), un = factor(29, 0);
    W pos = W(un.terms[0].probLo) * one + W(un.terms[1].probLo) * two;
    W all = W(f.terms[0].probLo) * one + W(f.terms[1].probLo) * two;
    U d = grouped_core::step(zero, pos, all, 29, 2700, lo, hi, 2 * a, f);
    std::cout << "kernel " << right << " " << d << "\n";
  }
}
