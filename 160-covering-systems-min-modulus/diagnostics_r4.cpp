// Optional exact sensitivity checks, independent of the certificate decision.
#define main archived_certificate_r4
#include "certify_r4.cpp"
#undef main
#include "scalar_probe_r4.h"
void scalar_probe_r4() {
  auto primes=sieve(10000000);
  std::vector<int> cap(10000001);
  std::ifstream in("schedule_r3.txt");
  int p,a;
  while(in>>p>>a) {
    if(p)cap.at(p)=a;
    else std::fill(cap.begin()+100004,cap.end(),a);
  }
  ScalarTable baseline; ScalarProbeR4 enlarged;
  Vec exact(32769);exact[1]=S;
  U first=0,second=0,mean=S;
  for(int q:primes){
    auto f=factor(q,cap[q]);
    if(q>23){
      U v=q<=1999?lower_loss(exact,mean,q,cap[q]):0;
      first=add(first,q<=997?v:baseline.charge(q,cap[q]));
      second=add(second,q<=1999?v:enlarged.charge(q,cap[q]));
    }
    baseline.step(q,cap[q],f); enlarged.step(q,cap[q],f);
    if(q<=1999){
      lower_evolve(exact,f);
      U d=U(DEN-cap[q])*(q-1);
      mean=up(W(mean)*(d+DEN),d);
    }
  }
  std::cout<<"baseline "<<first<<" enlarged "<<second<<" denominator "<<S<<"\n";
}
void boundary_probe_r4(){const int k=13278;auto pp=sieve(199);auto core=sieve(23);std::vector<int> cap(200);std::ifstream in("schedule_r4.txt");for(int p:pp){int q,a;in>>q>>a;cap[p]=a;}
std::vector<Base> ns;gen_tilt(core,cap,0,1,1,1000000000000,S,ns);DivCensus census(ns,pp,core,k);std::vector<int> old;U cost=0,empt=S,mean=S;Vec h(32769);h[1]=S;
for(int p:pp){int a=cap[p];auto law=factor(p,a);
if(p<=23){cost=add(cost,small_loss(k,p,a,old,cap,0));old.push_back(p);}else{
 U scalar=lower_loss(h,mean,p,a),excluded=census_gain(census,pp,k,p,a,cap);U term=scalar-excluded;cost=add(cost,term);if(p==29)std::cout<<"rough29 "<<term<<" core29 "<<small_loss(k,29,a,core,cap,0)<<std::endl;}
empt=prod(empt,law.zeroLo,false);lower_evolve(h,law);U d=U(DEN-a)*(p-1);mean=up(W(mean)*(d+DEN),d);
if(p==23||p==59||p==101||p==199)std::cout<<"cut "<<p<<" empty_lower "<<empt<<" scalar_prefix "<<cost<<std::endl;
}}

int main(int argc,char**argv){
  if(argc==2 && std::string(argv[1])=="--boundaries"){boundary_probe_r4();return 0;}
  if(argc==2 && std::string(argv[1])=="--scalar") {scalar_probe_r4();return 0;}
  int k=13278;auto pp=sieve(k);auto core=sieve(23);std::vector<int> caps(k+1);
  std::ifstream in(argc>1?argv[1]:"schedule_r4.txt");
  for(int p:pp){int q,a;if(!(in>>q>>a)||q!=p)return 2;caps[p]=a;}
  U max_credit=0;
  for(int p:pp)if(p>=29&&p<k){
    U j=(k-1)/p,d=j*p+j/p;
    max_credit=add(max_credit,up(W(S)*d*DEN,W(p)*p*(DEN-caps[p])));
    // Sufficient height at which the whole excluded debit is credited even for tau=1.
    U sat=up(W(p-1)*(W(caps[p])*p*p+W(DEN)*d),W(DEN)*p*p);
    if(sat>U(p<503?1024:8192))return 3;
  }
  for(U lim:{1000000000000ULL,10000000000000ULL}){
    std::vector<Base> ns;gen_tilt(core,caps,0,1,1,lim,S,ns);
    DivCensus sc(ns,pp,core,k);U mass=0,total=0;for(auto n:ns)mass+=n.weight;
    Vec rough(8193);rough[1]=S;int last=-1;std::map<State,U> grp;
    for(int p:pp)if(p>=29&&p<k){if(p<503)total=add(total,census_gain(sc,pp,k,p,caps[p],caps));
      else {int j=(k-1)/p;if(j!=last)grp=sc.groups(j,0).at(0),last=j;
        total=add(total,integer_gain(grp,rough,p,caps[p]));}lower_evolve(rough,factor(p,caps[p]));}
    std::cout<<"core_limit "<<lim<<" atoms "<<ns.size()<<" missing_mass "<<S-mass
             <<" maximum_missing_credit "<<prod(S-mass,max_credit,true)
             <<" excluded "<<total<<std::endl;
  }
}
