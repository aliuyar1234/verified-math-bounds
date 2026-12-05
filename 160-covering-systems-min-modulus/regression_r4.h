#pragma once
void regression_r4() {
  const int k=13278;
  std::vector<int> ps{29,31,37,43,47,503},caps(504);
  for(int p:ps)caps[p]=p==503?400:900;
  std::vector<Base> ns{{1,S,1},{6,S,4},{30,S,8},{72,S,12}};
  auto u=large_height::sweep(ps,caps,k);
  auto late=late_slopes(ps,caps,k);
  auto bank=late_bank(ps,caps,k,late,ns);
  auto states=profiles_r4::stages(ps,k);
  for(auto n:ns)for(int w:{0,6,12,24}) {
    U v=profiles_r4::evaluate(n,states,caps,k,bank,late,w);
    std::cout<<"profilechain "<<n.n<<" "<<n.tau<<" "<<w<<" "<<v<<"\n";
  }
  for(const auto& st:profiles_r4::stages(sieve(503),k))
    for(auto m:st.states)
      std::cout<<"triple "<<st.p<<" "<<m.r<<" "<<m.s<<" "<<m.t<<" "<<m.zero<<" "<<m.yes<<"\n";
  for(int n:{1,6,30,72})for(int q:{53,113,199,499})
    for(int e:{0,1,2})for(int f:{0,1}){
      int j=(k-1)/q,small=j/q;std::vector<int> cnt((k-1)/29+1);
      int tau=0;for(int d=1;d<=n;d++)tau+=n%d==0;
      for(size_t d=1;d<cnt.size();d++)cnt[d]=cnt[d-1]+(n%d==0);
      U old=n;for(int z=0;z<e;z++)old*=29;if(f)old*=31;
      int d1=0,d2=0;for(int d=1;d<=j;d++)if(old%d==0){++d1;d2+=d<=small;}
      auto z=profiles_r4::local(tau*(e+1)*(f+1),q,1700,q*d1+d2,q*d1+d2,j,cnt);
      for(size_t i=0;i<profiles_r4::virtuals.size();i++) {
        int r=profiles_r4::virtuals[i];if(r==29||r==31)continue;
        std::cout<<"jets "<<n<<" "<<e<<" "<<f<<" "<<q<<" "<<r<<" "<<z.lo<<" "<<z.hi;
        for(auto g:z.inc[i])std::cout<<" "<<g;std::cout<<"\n";
      }
    }
  for(int anchor:{1,7,128,1000})for(int h=anchor;h<=anchor+4;h++)
    for(U v:{U(0),U(129),hybrid_r4::increment_limit-3})
      std::cout<<"extend "<<v<<" "<<h<<" "<<anchor<<" "<<hybrid_r4::extend(v,h,anchor)<<"\n";
  for(int a:{0,30,1200}) {
    std::vector<int> primes{29,31};std::vector<int> cap(32,a);
    std::cout<<"floor "<<a<<" "<<stopping_floor_r4(primes,cap,1200)<<"\n";
  }
  for(int p:{2,3,7,23})for(U n:{1,6,30,72})for(int q:{37,67,503}) {
    int tau=0; for(U v=1;v<=n;++v)tau+=(n%v==0);
    int j=13277/q;
    SmallRow row{q,600,j,j/q,{{1,S/2},{2,S/2}}};
    std::cout<<"corelayers "<<p<<" "<<n<<" "<<q<<" "
             <<small_response_layers(p,n,tau,13278,{row})<<"\n";
  }
  {
    Vec hist(J+1);
    hist[0]=S;
    hist_block(hist,503,503,1,1000);
    hist_block(hist,509,509,1,4600);
    for(int cut=0;cut<=128;cut+=8) {
      U sum=0;
      for(size_t j=cut;j<hist.size();j++)sum=add(sum,hist[j]);
      std::cout<<"twobands "<<cut<<" "<<sum<<"\n";
    }
  }
  for(int cap:{0,3000,5000}){
    Vec v(J+1);
    v[32*30]=S/100;
    std::cout<<"wide "<<cap<<" "<<loss(v,100000007,cap)<<"\n";
  }
}
