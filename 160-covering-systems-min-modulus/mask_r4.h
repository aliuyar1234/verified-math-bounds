#pragma once
#include "grouped_r4.h"
namespace mask_core {
constexpr int H = 64;
struct State {
  int r, s, miss, hit;
};
struct Stage {
  int p;
  std::vector<State> states;
};
std::vector<Stage> stages(const std::vector<int> &pp, int k) {
  std::vector<Stage> all;
  std::map<std::pair<int, int>, int> following{{{0, 0}, 0}};
  int next = 503;
  for (auto it = std::lower_bound(pp.begin(), pp.end(), 503);
       it != pp.begin();) {
    int p = *--it;
    if (p < 29)
      break;
    int j = (k - 1) / p, jnext = (k - 1) / next;
    Stage stage{p, {}};
    std::map<std::pair<int, int>, int> current;
    auto put = [&](int r, int s) {
      auto project = [&](bool addp) {
        std::array<int, 3> list{};
        int n = 0;
        for (int v : {r, s, addp ? p : 0})
          if (v && v <= jnext)
            list[n++] = v;
        return n > 2 ? -1 : following.at({list[0], list[1]});
      };
      current[{r, s}] = int(stage.states.size());
      stage.states.push_back({r, s, project(false), project(true)});
    };
    put(0, 0);
    for (int r : pp) {
      if (r >= p || r > j)
        break;
      if (r < 29)
        continue;
      put(r, 0);
      for (int s : pp) {
        if (s >= p || s > j)
          break;
        if (s > r)
          put(r, s);
      }
    }
    following.swap(current);
    all.push_back(std::move(stage));
    next = p;
  }
  return all;
}
struct Cell {
  U d = 0;
  std::array<U, 4> inc{};
};
using Cells = std::array<Cell, H + 1>;
U evaluate(const Base &node, const std::vector<Stage> &stages,
           const std::vector<int> &caps, int k, const large_height::Result &u,
           const EndBank &bank, const SlopeTable &late) {
  constexpr U A = large_height::A;
  constexpr std::array<int, 4> virtuals{29, 43, 67, 113};
  int t = node.tau, M = (k - 1) / 29;
  std::vector<int> cnt(M + 1);
  for (int j = 1; j <= M; j++)
    cnt[j] = cnt[j - 1] + (node.n % j == 0);
  std::array<std::array<int, 20>, H + 1> idx{};
  for (int w = 1; w <= H; w++)
    for (int m = 1; m < 20; m++)
      idx[w][m] = u.grid.index(t * w * m);
  std::vector<Cells> previous(1), now;
  const auto &terminal = bank.rows.at(profile_id(node.n, bank.width));
  auto &initial = u.after.at(stages.front().p);
  for (int w = 1; w <= H; w++) {
    int h = t * w, ix = idx[w][1];
    auto &cell = previous[0][w];
    cell.d = initial.gain[ix];
    U J = initial.increment[ix];
    if (h <= saved_heights) {
      cell.d = std::max(cell.d, down(W(terminal[h]) * A, S));
      J = std::max(
          J, down(W(late.at(stages.front().p)[h]) * (stages.front().p - 1) * A,
                  S));
    }
    if (h <= saved_heights) {
      auto id = profile_id(node.n, bank.width);
      U extra = down(W(bank.response.at(id)[h])*A, slope_scale);
      U base = down(W(late.at(stages.front().p)[h])*(stages.front().p-1)*A,S);
      J = std::max(J, add(base,extra));
    }
    cell.inc.fill(J);
  }
  for (const auto &stage : stages) {
    int p = stage.p, a = caps[p], j = (k - 1) / p, j2 = j / p;
    U den = U(p - 1) * p * p;
    auto law = factor(p, a), uniform = factor(p, 0);
    auto &fallback = u.after.at(p);
    size_t rank = std::upper_bound(virtuals.begin(), virtuals.end(), p) -
                  virtuals.begin() - 1;
    now.resize(stage.states.size());
    for (size_t si = 0; si < stage.states.size(); si++) {
      auto [r, s, miss, hit] = stage.states[si];
      int first = s ? 4 : r ? 2 : 1;
      U sub = U(p - 1) *
              (p * (cnt[j] + (r ? cnt[j / r] : 0) + (s ? cnt[j / s] : 0)) +
               cnt[j2]);
      for (int w = first; w <= H; w++) {
        int h = w * t;
        U raw = U(h) * p * p;
        W pos = 0, fullpos = 0;
        std::array<W, 4> inc{};
        for (const auto &f : law.terms) {
          if (f.d >= 20)
            break;
          int dst = w * f.d, bin = idx[w][f.d];
          bool known = dst <= H && hit >= 0;
          U d = known ? previous[hit][dst].d : fallback.gain[bin];
          fullpos += W(f.probLo) * d;
          if (size_t(f.d - 2) < uniform.terms.size())
            pos += W(uniform.terms[f.d - 2].probLo) * d;
          for (int v = 0; v < 4; v++)
            inc[v] += W(f.probLo) * (known ? previous[hit][dst].inc[v]
                                           : fallback.increment[bin]);
        }
        auto &out = now[si][w];
        auto &zero = previous[miss][w];
        U lo = grouped_core::lower_bound_z(raw, sub, den),
          hi = grouped_core::upper_bound_z(raw, sub, den);
        out.d = grouped_core::step(zero.d, pos, fullpos, p, a, lo, hi,
                                   higher_bound(zero.inc[rank] / (p - 1),
                                                fallback.second[idx[w][1]],
                                                fallback.third[idx[w][1]], p),
                                   law);
        for (int v = 0; v < 4; v++) {
          U mixed = U(p - 1) * p * cnt[j / virtuals[v]];
          W debit = W(std::min(raw, sub) + mixed) * DEN + W(a) * den;
          U l = raw > mixed && W(2) * raw * DEN > debit
                    ? down(W(A) * std::min(W(raw - mixed) * DEN,
                                           W(2) * raw * DEN - debit),
                           W(den) * (DEN - a))
                    : 0;
          out.inc[v] = add(l, down(W(law.zeroLo) * zero.inc[v] + inc[v], S));
        }
      }
    }
    now.swap(previous);
  }
  return previous[0][1].d;
}
} // namespace mask_core
