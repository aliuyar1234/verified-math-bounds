#pragma once
// Shared finite sieve for the histogram and the backward blocks.
const std::vector<int>& extension_primes_r4() {
  static const auto primes=sieve(300000000);
  return primes;
}
void make_extra_blocks_r4(const std::vector<std::pair<int,int>>& caps) {
  const auto& primes=extension_primes_r4();
  size_t band=0;
  auto it=std::upper_bound(primes.begin(),primes.end(),10000000);
  while(it!=primes.end()){
    int first=*it;
    while(band+1<caps.size()&&caps[band+1].first<=first)++band;
    int end=first+first/240;
    if(band+1<caps.size())end=std::min(end,caps[band+1].first-1);
    auto stop=std::upper_bound(it,primes.end(),end);
    extra_blocks_r4.push_back({first,*(stop-1),int(stop-it),caps[band].second});
    it=stop;
  }
}
// The next block has one common cap and starts after the primary finite sum.
U extension_r4(Vec hist,W m3,const std::vector<std::pair<int,int>>& caps,
               U& finite,U& rest,U& last_index) {
  constexpr int start=10000000,top=300000000;
  const auto& primes=extension_primes_r4();
  auto it=std::upper_bound(primes.begin(),primes.end(),start);
  auto band=std::upper_bound(caps.begin(),caps.end(),std::pair{start,10000});
  if(band==caps.begin())throw std::runtime_error("missing extension schedule");
  --band;
  while(it!=primes.end()){
    int first=*it;
    while(band+1!=caps.end()&&(band+1)->first<=first)++band;
    int a=band->second,end=first+first/240;
    if(band+1!=caps.end())end=std::min(end,(band+1)->first-1);
    auto stop=std::upper_bound(it,primes.end(),end);
    int n=int(stop-it),last=*(stop-1);
    hist_block(hist,first,last,n,a);
    finite=add(finite,narrow(W(n)*loss(hist,first,a)));
    // The full third moment is bounded uniformly with c <= 2.
    U den=10*U(first-1);
    if(141*U(n)>=den)throw std::runtime_error("wide extension");
    m3=(m3*den+(den-141*n)-1)/(den-141*n);
    it=stop;
  }
  last_index=primes.size();
  rest=up(W(S)*320*m3,W(1024)*27*14*14*(280-141)*last_index*last_index);
  return add(finite,rest);
}
