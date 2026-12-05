#pragma once
#include "bellman_r4.h"
// Interval lower bounds for the scalar first increment, backward savings,
// and savings on the first exit from the older finite height table.
namespace large_height {
constexpr U A = U(1) << 34;
struct Grid {
  Vec lo{1};
  struct Range {
    int first, last;
  };
  std::vector<std::array<Range, 20>> dest;
  Grid() {
    for (U h = 2; h <= 384; h++)
      lo.push_back(h);
    for (U h = 384; h < (U(1) << 26);) {
      U step = U(1) << (63 - __builtin_clzll(h / 96));
      h += step;
      lo.push_back(h);
    }
    lo.push_back(saved_heights + 1);
    std::sort(lo.begin(), lo.end());
    lo.erase(std::unique(lo.begin(), lo.end()), lo.end());
    dest.resize(lo.size());
    for (size_t i = 0; i < lo.size(); i++)
      for (int d = 2; d < 20; d++) {
        U hi = i + 1 < lo.size() ? lo[i + 1] - 1 : lo[i];
        dest[i][d] = {index(lo[i] * d), index(hi * d)};
      }
  }
  int index(U h) const {
    return int(std::upper_bound(lo.begin(), lo.end(), h) - lo.begin()) - 1;
  }
};
struct History {
  Vec gain, increment, second, third;
};
struct Result {
  Grid grid;
  Vec all, exit;
  std::map<int, History> after;
};
U increment(U h, int p, int a, int k, int layer = 1) {
  U q = p, j = (k - 1) / q, j2 = j / q;
  if (!j) {
    W col=W(h)*DEN, all=(layer+1)*col, threshold=W(a)*(q-1);
    return all>threshold?down(W(A)*std::min(col,all-threshold),W(q-1)*(DEN-a)):0;
  }
  W raw = W(h) * q * q, den = W(q - 1) * q * q;
  W core = W(q - 1) * (q * j + j2), mixed = W(q - 1) * (q * (j / 29) + j2 / 29);
  W debit = (std::min(raw, core) + mixed) * DEN + den * a;
  W newload = W(layer + 1) * raw * DEN;
  W lost = layer == 1 ? mixed : 0;
  if (raw <= lost || newload <= debit)
    return 0;
  return down(W(A) * std::min((raw - lost) * DEN, newload - debit),
              den * (DEN - a));
}
U clipped_load(U h, int p, int k, bool upper) {
  U q = p, j = (k - 1) / q, j2 = j / q;
  W raw = W(h) * q * q, den = W(q - 1) * q * q;
  if (!j) {
    if(h>=q-1)return S;
    return upper?up(W(S)*h,q-1):down(W(S)*h,q-1);
  }
  W excl = W(q - 1) * (upper ? (q * (j > 0) + (j2 > 0)) : (q * j + j2));
  if (raw <= excl)
    return 0;
  if (raw - excl >= den)
    return S;
  return upper ? up(W(S) * (raw - excl), den) : down(W(S) * (raw - excl), den);
}
Result sweep(const std::vector<int> &pp, const std::vector<int> &caps, int k) {
  Grid g;
  size_t n = g.lo.size();
  hybrid_r4::after.clear();
  higher_rows.clear();
  hybrid_r4::grid = g.lo;
  hybrid_r4::small_index.resize(20*saved_heights+1);
  for(size_t h=1;h<hybrid_r4::small_index.size();++h)
    hybrid_r4::small_index[h]=g.index(h);
  Vec J(n), jn(n), J2(n), j2n(n), J3(n), j3n(n), D(n), dn(n), E(n), en(n);
  std::map<int, History> after;
  constexpr int last = 250007;
  auto finish = std::upper_bound(pp.begin(), pp.end(), last);
  auto blocks = far_blocks(pp, caps, last);
  std::vector<std::array<int, 6>> jumps(n);
  for (size_t h = 0; h < n; h++)
    for (int j = 0; j <= 5; j++)
      jumps[h][j] = g.index(g.lo[h] * (1U << j));
  for (auto it = blocks.rbegin(); it != blocks.rend(); ++it) {
    auto [first, q, len, a] = *it;
    auto weight = far_activations(first, q, len, a);
    std::array<U, 6> common{};
    common[0] = weight[0];
    for (int j = 1; j <= 5 && j <= len; j++)
      common[j] = down(W(common[j - 1]) * (len - j + 1) * (first - 1),
                       W(j) * first * q);
    for (size_t i = 0; i < n; i++) {
      W v1 = 0, v2 = 0, v3 = 0;
      for (int j = 0; j <= 5; j++) {
        int dst = jumps[i][j];
        v1 += W(weight[j]) * hybrid_r4::extend(J[dst],g.lo[i]*(U(1)<<j),g.lo[dst]);
        v2 += W(weight[j]) * hybrid_r4::extend(J2[dst],g.lo[i]*(U(1)<<j),g.lo[dst]);
        v3 += W(weight[j]) * hybrid_r4::extend(J3[dst],g.lo[i]*(U(1)<<j),g.lo[dst]);
      }
      jn[i] = hybrid_r4::accumulated(std::max(J[i], down(v1, S)),
                  narrow(W(len) * increment(g.lo[i], q, a, k)));
      j2n[i] = hybrid_r4::accumulated(std::max(J2[i], down(v2, S)),
                   narrow(W(len) * increment(g.lo[i], q, a, k, 2)));
      j3n[i] = hybrid_r4::accumulated(std::max(J3[i], down(v3, S)),
                   narrow(W(len) * increment(g.lo[i], q, a, k, 3)));
      if (i + 1 == n) {
        dn[i] = 0;
        continue;
      }
      W cont = 0;
      for (int j = 0; j <= 5; j++) {
        int l = jumps[i][j], r = g.index((g.lo[i + 1] - 1) * (1U << j));
        U v = D[l];
        for (int z = l + 1; z <= r; z++)
          v = std::min(v, D[z]);
        cont += W(common[j]) * v;
      }
      U hi = clipped_load(g.lo[i + 1] - 1, first, k, true), local = 0;
      if (W(hi) * DEN < W(a) * S) {
        U disc = down(W(S) * (W(a) * S - W(DEN) * hi), W(DEN - a) * (S - hi));
        U b = higher_bound(J[i] / (q - 1), J2[i], J3[i], q);
        U price = down(W(A) * (W(a) * S - W(DEN) * hi), W(S) * (DEN - a));
        local = std::min(price, prod(disc, b, false));
      }
      dn[i] = add(down(cont, S), down(W(len) * weight[0] * local, S));
    }
    J.swap(jn);
    J2.swap(j2n);
    J3.swap(j3n);
    D.swap(dn);
  }
  for (auto it = finish; it != pp.begin();) {
    int p = *--it;
    if (p < 29)
      break;
    if (p <= last_joint_prime)
      hybrid_r4::after.emplace(p,hybrid_r4::Tail{D,J,J2,J3});
    if (p <= 2003) {
      after[p] = {D, J, J2, J3};
      record_higher(p, g.lo, J2, J3);
    }
    int a = caps[p];
    auto full = factor(p, a), uniform = factor(p, 0);
    U c0 = down(W(S) * DEN, DEN - a), c1 = up(W(S) * DEN, DEN - a);
    for (size_t i = 0; i < n; i++) {
      W js = W(J[i]) * full.zeroLo, js2 = W(J2[i]) * full.zeroLo,
        js3 = W(J3[i]) * full.zeroLo, all = W(D[i]) * full.zeroLo,
        ep = W(E[i]) * full.zeroLo, pos = 0, epos = 0;
      for (auto &t : full.terms) {
        if (t.d >= 20)
          break;
        auto [l, r] = g.dest[i][t.d];
        U d = D[l], e = E[l];
        for (int z = l + 1; z <= r; z++) {
          d = std::min(d, D[z]);
          e = std::min(e, E[z]);
        }
        js += W(t.probLo) * hybrid_r4::extend(J[l],g.lo[i]*t.d,g.lo[l]);
        js2 += W(t.probLo) * hybrid_r4::extend(J2[l],g.lo[i]*t.d,g.lo[l]);
        js3 += W(t.probLo) * hybrid_r4::extend(J3[l],g.lo[i]*t.d,g.lo[l]);
        all += W(t.probLo) * d;
        if (size_t(t.d - 2) < uniform.terms.size()) {
          U atom = uniform.terms[t.d - 2].probLo;
          ep += W(atom) * e;
          epos += W(atom) * e;
          pos += W(atom) * d;
        }
      }
      jn[i] = hybrid_r4::accumulated(increment(g.lo[i], p, a, k), down(js, S));
      j2n[i] = hybrid_r4::accumulated(increment(g.lo[i], p, a, k, 2), down(js2, S));
      j3n[i] = hybrid_r4::accumulated(increment(g.lo[i], p, a, k, 3), down(js3, S));
      if (i + 1 == n) {
        dn[i] = en[i] = 0;
        continue;
      }
      U lo = clipped_load(g.lo[i], p, k, false),
        hi = clipped_load(g.lo[i + 1] - 1, p, k, true);
      if (W(lo) * DEN >= W(a) * S)
        dn[i] = down(all, S);
      else {
        U kl = down(W(S) * S, S - lo),
          kh = W(hi) * DEN >= W(a) * S ? c1 : up(W(S) * S, S - hi);
        U plus = down(pos, S);
        auto tilt = [&](U rho) {
          return down(W(D[i]) * (W(p) * S - rho) + W(plus) * rho * p, W(p) * S);
        };
        U price = W(hi) * DEN >= W(a) * S
                      ? 0
                      : down(W(A) * (W(a) * S - W(DEN) * hi), W(S) * (DEN - a));
        U disc = c0 > kh ? c0 - kh : 0;
        U b = higher_bound(J[i] / (p - 1), J2[i], J3[i], p);
        dn[i] =
            std::min(add(std::min(tilt(kl), tilt(kh)), prod(disc, b, false)),
                     add(down(all, S), price));
      }
      if (g.lo[i] > saved_heights || p > last_joint_prime)
        en[i] = dn[i];
      else {
        U kl = W(lo) * DEN >= W(a) * S ? c0 : down(W(S) * S, S - lo),
          plus = down(epos, S);
        auto tilt = [&](U x) {
          return down(W(E[i]) * (W(p) * S - x) + W(plus) * x * p, W(p) * S);
        };
        en[i] = std::max(down(ep, S), std::min(tilt(kl), tilt(c1)));
      }
    }
    J.swap(jn);
    J2.swap(j2n);
    J3.swap(j3n);
    D.swap(dn);
    E.swap(en);
  }
  return {std::move(g), std::move(D), std::move(E), std::move(after)};
}
U extra_credit(const Result &r, const std::vector<Base> &nodes,
               const std::vector<int> &core, const std::vector<int> &caps) {
  W sum = 0;
  for (auto n : nodes) {
    int j = r.grid.index(n.tau);
    U extra = n.n > 10000000 ? std::max(r.exit[j], r.all[j]) : r.exit[j];
    sum += W(n.weight) * extra;
  }
  U result = down(sum, A);
  for (int p : core)
    result = down(W(result) * (DEN - caps[p]), DEN);
  return result;
}
} // namespace large_height
