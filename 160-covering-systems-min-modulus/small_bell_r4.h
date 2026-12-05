#pragma once
#include "bellman_r4.h"
struct SmallRow {
  int q, a, j, j2;
  std::vector<std::pair<int, U>> rough;
};
std::vector<SmallRow> small_rows(const std::vector<int> &pp,
                                 const std::vector<int> &caps, int k,
                                 int stop) {
  Vec dist(257);
  dist[1] = S;
  std::vector<SmallRow> rows;
  for (int q : pp) {
    if (q < 29)
      continue;
    if (q >= stop)
      break;
    int j = (k - 1) / q;
    SmallRow row{q, caps[q], j, j / q, {}};
    for (size_t w = 1; w < dist.size(); w++)
      if (dist[w])
        row.rough.emplace_back(w, dist[w]);
    rows.push_back(std::move(row));
    // Here exact w is used also to upper-bound the number of active primes:
    // discard transitions beyond the table, never fold them into the last cell.
    auto law = factor(q, caps[q]);
    Vec next(dist.size());
    for (size_t w = 1; w < dist.size(); w++)
      if (dist[w]) {
        next[w] = add(next[w], prod(dist[w], law.zeroLo, false));
        for (auto &d : law.terms) {
          if (w * d.d >= dist.size())
            break;
          next[w * d.d] = add(next[w * d.d], prod(dist[w], d.probLo, false));
        }
      }
    dist.swap(next);
  }
  return rows;
}
U early_raw_z(U n, int p, int k, const std::vector<int> &old, bool upper) {
  std::vector<U> ds;
  divisor_list(n, old, ds);
  U z = 0;
  for (U d : ds) {
    U pe = p;
    while (d * pe < U(k))
      pe *= p;
    z = add(z, upper ? up(W(S) * p, W(pe) * (p - 1))
                     : down(W(S) * p, W(pe) * (p - 1)));
  }
  return z;
}
U small_response(int p, U n, int h, int k, const std::vector<SmallRow> &rows,
                 const Vec &beyond) {
  std::vector<int> count((k - 1) / 29 + 1);
  for (int d = 1; d < int(count.size()); d++)
    count[d] = count[d - 1] + (n % d == 0);
  U raw = beyond.empty() ? 0 : beyond[std::min(h, saved_heights)];
  for (auto &row : rows) {
    int q = row.q, a = row.a, j = row.j, j2 = row.j2;
    W acc = 0;
    for (auto [w, mass] : row.rough) {
      int hits = rough_count_r3(w);
      U d0 = count[j] + hits * count[j / 29],
        d1 = count[j / p] + hits * count[j / p / 29];
      U e0 = count[j2] + hits * count[j2 / 29],
        e1 = count[j2 / p] + hits * count[j2 / p / 29];
      U base = U(h) * w * q * q, c0 = U(q - 1) * (q * d0 + e0),
        c1 = U(q - 1) * (q * d1 + e1);
      U den = U(q - 1) * q * q;
      W cost = W(DEN) * (std::min(c0, base) + c1) + W(a) * den;
      if (base > c1 && W(2) * base * DEN > cost)
        acc += W(mass) * std::min(W(base - c1) * DEN, W(2) * base * DEN - cost);
    }
    raw = add(raw, down(acc, W(q - 1) * q * q * (DEN - a)));
  }
  return raw / (p - 1);
}
U small_response_layers(int p, U n, int h, int k, const std::vector<SmallRow>& rows) {
  std::vector<int> count((k-1)/29+1);
  for(size_t d=1;d<count.size();++d)count[d]=count[d-1]+(n%d==0);
  U answer=0;
  auto rough=sieve(503);auto start=std::lower_bound(rough.begin(),rough.end(),29);
  for(const auto& row:rows) {
    int q=row.q,a=row.a;U den=U(q-1)*q*q;
    std::array<std::array<U,9>,5> excluded{};
    U power=1;
    for(int v=0;v<=4;++v){
      int j=row.j/power,j2=row.j2/power;
      excluded[v][0]=U(q-1)*(q*count[j]+count[j2]);
      for(int z=1;z<=8;++z){
        int r=*(start+z-1);
        excluded[v][z]=excluded[v][z-1]+(r<q?U(q-1)*(q*count[j/r]+count[j2/r]):0);
      }
      power*=p;
    }
    std::array<W,5> acc{};
    for(auto [w,mass]:row.rough){
      int hits=rough_count_r3(w);
      U col=U(h)*w*q*q;
      W total=col-std::min(col,excluded[0][hits]);
      for(int v=1;v<=4;v++){
        U added=col-std::min(col,excluded[v][hits]);
        total+=added;
        W th=W(a)*den;
        if(total*DEN>th)acc[v]+=W(mass)*std::min(W(added)*DEN,total*DEN-th);
      }
    }
    // Monotonicity of the true increments allows all v >= 4 to use layer four.
    std::array<U,5> js{};
    for(int v=1;v<=4;v++)js[v]=std::max(js[v-1],down(acc[v],W(den)*(DEN-a)));
    W pp=U(p)*p;
    U local=down(W(js[1])*pp*(p-1)+W(js[2])*p*(p-1)+W(js[3])*(p-1)+js[4],pp*p*(p-1));
    answer=add(answer,local);
  }
  return answer;
}
// Future core stages were absent from the older rough-only response.
U core_pair_response(U n, int p, int q, int a, int k,
                     const std::vector<int> &core) {
  std::vector<U> ds;
  divisor_list(n, core, ds);
  U previous = 0;
  std::array<U, 4> cost{};
  for (int v = 0; v <= 3; v++) {
    U newcolumn = 0;
    for (U d : ds) {
      U pe = q, shift = d;
      for (int j = 0; j < v; j++)
        shift *= p;
      while (W(shift) * pe < U(k))
        pe *= q;
      newcolumn = add(newcolumn, down(W(S) * q, W(pe) * (q - 1)));
    }
    U current = add(previous, newcolumn);
    if (v && W(current) * DEN > W(a) * S)
      cost[v] = down(std::min(W(newcolumn) * DEN, W(current) * DEN - W(a) * S),
                     DEN - a);
    previous = current;
  }
  return down(W(cost[1]) * p * (p - 1) + W(cost[2]) * (p - 1) + cost[3],
              W(p) * p * (p - 1));
}
U small_backward(const std::vector<int> &pp, const std::vector<int> &core,
                 const std::vector<int> &caps, int k, std::map<U, U> next) {
  int least = 0;
  for (int p : core)
    if (caps[p]) {
      least = p;
      break;
    }
  if (!least)
    return 0;
  int stop = (k - 1) / least + 1;
  Vec beyond;
  late_slopes(pp, caps, k, stop, &beyond);
  auto rows = small_rows(pp, caps, k, stop);
  constexpr U limit = 1000000000;
  for (auto it = core.end(); it != core.begin();) {
    int p = *--it, a = caps[p];
    std::vector<int> old(core.begin(), it), tail(it + 1, core.end());
    std::vector<Base> pref, suf;
    gen_tilt(old, caps, 0, 1, 1, limit, S, pref);
    if (a)
      gen_tilt(tail, caps, 0, 1, 1, 1000000, S, suf);
    Vec suffix_height(saved_heights + 1);
    suffix_height[1] = S;
    for (int q : tail)
      lower_evolve(suffix_height, factor(q, caps[q]));
    std::map<int, U> by_tau;
    std::vector<std::pair<int, std::vector<Base>>> before;
    std::vector<int> middle;
    for (int q : tail) {
      std::vector<Base> partial;
      if (a)
        gen_tilt(middle, caps, 0, 1, 1, 300000, S, partial);
      before.emplace_back(q, std::move(partial));
      middle.push_back(q);
    }
    std::map<U, U> cur;
    auto full = factor(p, a), uniform = factor(p, 0);
    for (auto n : pref) {
      Vec vals(100);
      U pw = 1;
      for (int e = 0; e < 98 && pw <= limit / n.n; e++) {
        auto item = next.find(pw * n.n);
        if (item != next.end())
          vals[e + 1] = item->second;
        if (pw > limit / n.n / p)
          break;
        pw *= p;
      }
      U hi = 0, lo = 0, b = 0;
      if (a && n.n * U(p) >= U(k) && W(a) * (p - 1) <= DEN) {
        lo = hi = S;
      } else if (a) {
        hi = early_raw_z(n.n, p, k, old, true);
        lo = early_raw_z(n.n, p, k, old, false);
        if (W(hi) * DEN < W(a) * S) {
          auto found = by_tau.find(n.tau);
          if (found == by_tau.end()) {
            W raw = 0;
            for (int w = 1; w <= saved_heights; w++)
              raw += W(suffix_height[w]) *
                     beyond[std::min(saved_heights, n.tau * w)];
            found = by_tau.emplace(n.tau, down(raw, W(S) * (p - 1))).first;
          }
          b = found->second;
          for (auto m : suf)
            if (m.n <= 1000000 / n.n) {
              U response =
                  small_response_layers(p, n.n * m.n, n.tau * m.tau, k, rows);
              b = add(b, prod(m.weight, response, false));
            }
          for (auto &[q, partial] : before)
            for (auto m : partial)
              if (m.n <= 300000 / n.n)
                b = add(b, prod(m.weight,
                                core_pair_response(n.n * m.n, p, q, caps[q], k,
                                                   core),
                                false));
        }
      }
      U val = diff_step(vals, 1, p, a, lo, hi, b, full, uniform);
      if (val)
        cur[n.n] = val;
    }
    next.swap(cur);
  }
  return next.count(1) ? next.at(1) : 0;
}
