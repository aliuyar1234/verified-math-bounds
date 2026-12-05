#pragma once
#include "parallel_r3.h"
#include <unordered_map>
// Each distinct cutoff column is computed once per core atom.
struct DivCensus {
  std::vector<std::vector<uint16_t>> counts;
  std::vector<uint16_t> masks;
  std::vector<int> idx;
  const std::vector<Base> &nodes;
  DivCensus(const std::vector<Base> &ns, const std::vector<int> &ps,
            const std::vector<int> &core, int k)
      : nodes(ns) {
    int M = (k - 1) / 29;
    std::vector<int> cuts{0};
    for (int p : ps) {
      if (p >= k)
        break;
      if (p < 29)
        continue;
      cuts.push_back((k - 1) / p);
      cuts.push_back((k - 1) / p / p);
    }
    std::sort(cuts.begin(), cuts.end());
    cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());
    idx.assign(M + 1, -1);
    counts.resize(cuts.size());
    for (size_t i = 0; i < cuts.size(); i++) {
      idx[cuts[i]] = i;
      counts[i].resize(ns.size());
    }
    masks.resize(ns.size());
    constexpr size_t chunk = 2048;
    parallel_r3((ns.size() + chunk - 1) / chunk, [&](size_t block) {
      std::vector<U> ds;
      std::vector<uint16_t> row(M + 1);
      for (size_t ix = block * chunk;
           ix < std::min(ns.size(), (block + 1) * chunk); ix++) {
        auto n = ns[ix];
        std::fill(row.begin(), row.end(), 0);
        ds = {1};
        U residual = n.n;
        for (int p : core) {
          size_t base = ds.size();
          U pw = 1;
          while (residual % p == 0) {
            residual /= p;
            if (pw <= U(M)) {
              pw *= p;
              for (size_t i = 0; i < base; i++)
                if (ds[i] * pw <= U(M))
                  ds.push_back(ds[i] * pw);
            }
          }
        }
        uint16_t mask = 0;
        for (U d : ds) {
          row[d] = 1;
          if (d <= 16)
            mask |= uint16_t(1U << (d - 1));
        }
        masks[ix] = mask;
        for (int d = 1; d <= M; d++)
          row[d] += row[d - 1];
        for (size_t i = 0; i < cuts.size(); i++)
          counts[i][ix] = row[cuts[i]];
      }
    });
  }
  std::map<uint32_t, std::map<State, U>> groups(int j, int j2) const {
    std::unordered_map<U, U> sum;
    const auto &s1 = counts.at(idx.at(j)), &s2 = counts.at(idx.at(j2));
    uint32_t mask = (1U << (j / 29)) - 1;
    for (size_t i = 0; i < nodes.size(); i++)
      if (nodes[i].weight) {
        if (nodes[i].tau >= (1 << 20) || s1[i] >= 512 || s2[i] >= 32)
          throw std::runtime_error("census key width");
        U key = (((U(masks[i] & mask) << 20) | U(nodes[i].tau)) << 9 | s1[i])
                    << 5 |
                s2[i];
        sum[key] = add(sum[key], nodes[i].weight);
      }
    std::map<uint32_t, std::map<State, U>> all;
    for (auto [packed, w] : sum) {
      U key = packed;
      int e = key & 31;
      key >>= 5;
      int d = key & 511;
      key >>= 9;
      int tau = key & ((1U << 20) - 1);
      key >>= 20;
      all[uint32_t(key)][{tau, d, e}] = w;
    }
    return all;
  }
};
