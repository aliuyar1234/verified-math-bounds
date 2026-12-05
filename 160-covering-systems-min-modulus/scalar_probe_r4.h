#pragma once
// Size-weighted exact integer heights through P0; independent 2^i*3^j
// configurations thereafter. Discarding any atom lowers the expected
// minimum subtracted from the exact first moment.
class ScalarProbeR4 {
  static constexpr int P0 = 1999, H0 = 4194304, I = 48, J3 = 4;
  Vec weight, work, prefix, tail;
  std::vector<int> active;
  std::array<std::array<U, J3 + 1>, I + 1> later{};
  U mean = S;

public:
  ScalarProbeR4() : weight(H0 + 1), work(H0 + 1) {
    weight[1] = S;
    active = {1};
    later[0][0] = S;
  }
  U charge(int p, int a) const {
    if (p <= P0)
      throw std::runtime_error("premature scalar query");
    U threshold = U(a) * (p - 1);
    U subtract = 0;
    for (int i = 0; i <= I; i++) {
      U d = U(1) << i;
      for (int j = 0; j <= J3; j++, d *= 3)
        if (later[i][j]) {
          W den = W(DEN) * d;
          U h = std::min(U(H0), down(threshold, den));
          U m = add(prefix[h], down(W(tail[h]) * threshold, den));
          subtract = add(subtract, prod(later[i][j], m, false));
        }
    }
    return up(W(mean - subtract) * DEN, W(DEN - a) * (p - 1));
  }
  void step(int p, int a, const Law &law) {
    U den = U(DEN - a) * (p - 1);
    mean = up(W(mean) * (den + DEN), den);
    if (p <= P0) {
      std::vector<int> found;
      auto put = [&](int h, U v) {
        if (!v)
          return;
        if (!work[h])
          found.push_back(h);
        work[h] = add(work[h], v);
      };
      for (int h : active) {
        U v = weight[h];
        put(h, prod(v, law.zeroLo, false));
        for (auto &f : law.terms) {
          if (h > H0 / f.d)
            break;
          put(h * f.d, prod(v, f.probLo * f.d, false));
        }
        weight[h] = 0;
      }
      weight.swap(work);
      active.swap(found);
      if (p == P0) {
        prefix.resize(H0 + 1);
        tail.resize(H0 + 1);
        for (int h = 1; h <= H0; h++)
          prefix[h] = add(prefix[h - 1], weight[h]);
        for (int h = H0; h >= 1; h--)
          tail[h - 1] = add(tail[h], weight[h] / h);
        Vec().swap(weight);
        Vec().swap(work);
      }
    } else {
      decltype(later) next{};
      for (int i = 0; i <= I; i++)
        for (int j = 0; j <= J3; j++)
          if (later[i][j]) {
            U v = later[i][j];
            next[i][j] = add(next[i][j], prod(v, law.zeroLo, false));
            for (auto &f : law.terms) {
              int d = f.d, ti = i, tj = j;
              while (d % 2 == 0) {
                ++ti;
                d /= 2;
              }
              while (d % 3 == 0) {
                ++tj;
                d /= 3;
              }
              if (d == 1 && ti <= I && tj <= J3)
                next[ti][tj] =
                    add(next[ti][tj], prod(v, f.d * f.probLo, false));
            }
          }
      later = next;
    }
  }
};
