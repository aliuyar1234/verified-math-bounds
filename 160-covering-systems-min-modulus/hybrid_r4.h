#pragma once
// Universal interval savings after p, on the grid used by the broad sweep.
namespace hybrid_r4 {
struct Tail { Vec gain, slope, second, third; };
inline Vec grid;
inline std::vector<int> small_index;
inline std::map<int,Tail> after;
int index(U h) {
  if(h < small_index.size()) return small_index[h];
  return int(std::upper_bound(grid.begin(),grid.end(),h)-grid.begin()-1);
}
constexpr U A = U(1)<<34;
constexpr U increment_limit = U(1)<<62;
U extend(U value,U actual,U lower) {
  return narrow(std::min(W(increment_limit),W(value)*actual/lower));
}
U accumulated(W source,W continuation) {
  return narrow(std::min(W(increment_limit),source+continuation));
}
U scaled(U v) { return narrow(W(v)*(S/A)); }
U slope(U v,int p) { return down(W(v)*(S/A),p-1); }
}
