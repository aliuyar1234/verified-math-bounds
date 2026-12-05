#pragma once
// A lower bound on the same padded continuation, starting with no core divisors except 1.
U stopping_floor_r4(const std::vector<int>& primes,const std::vector<int>& caps,int k) {
  constexpr U Q=U(1)<<34;
  large_height::Grid grid;
  Vec f(grid.lo.size()), next(f.size());
  auto first=std::lower_bound(primes.begin(),primes.end(),29);
  for(auto it=std::upper_bound(primes.begin(),primes.end(),100003);it!=first;){
    int p=*--it,a=caps[p],j=(k-1)/p,j2=j/p;
    int eligible=std::min(it,std::upper_bound(first,it,j))-first;
    auto uniform=factor(p,0),full=factor(p,a);
    U den=U(p-1)*p*p;
    for(size_t i=0;i<f.size();++i){
      U h=grid.lo[i],hits=63-__builtin_clzll(h);
      U c0=(j>0)+std::min(hits,U(eligible));
      U rem=U(p-1)*(p*c0+U(j2>0));
      W raw=W(h)*p*p-rem;
      // For the tilt, only the part up to one matters. Hinge costs use the full rational load.
      U z=raw>=den?S:down(raw*S,den);
      bool over=W(z)*DEN>=W(a)*S;
      U rho=over?down(W(S)*DEN,DEN-a):down(W(S)*S,S-z);
      U ghi=raw*DEN>W(a)*den?down(W(Q)*(raw*DEN-W(a)*den),W(den)*(DEN-a)):0;
      // Use increments against the exact normalized zero atom.
      W b=0;
      for(auto &d:uniform.terms){
        if(d.d>=20)break;
        int dest=grid.dest[i][d.d].first;
        b+=W(d.probLo)*(f[dest]-f[i]);
      }
      U un=down(b,S);
      U branch=add(ghi,add(f[i],prod(rho,un,false)));
      W numer=W(f[i])*S+W(down(W(S)*DEN,DEN-a))*un;
      W cost=W(Q)*a*den;
      W aff=W(Q)*DEN*raw;
      if(aff>=cost)branch=std::max(branch,add(down(numer,S),down(aff-cost,W(den)*(DEN-a))));
      else {
        U debit=up(cost-aff,W(den)*(DEN-a)), base=down(numer,S);
        if(base>=debit)branch=std::max(branch,base-debit);
      }
      next[i]=i?std::max(next[i-1],branch):branch;
    }
    f.swap(next);
  }
  return narrow(W(f.front())*(S/Q));
}
