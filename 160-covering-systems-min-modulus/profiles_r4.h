#pragma once
#include "mask_r4.h"
// Full-reference increments and joint savings carry different units from probabilities.
// All cells use 2^34; exponent probabilities and the two load endpoints use 2^54.
namespace profiles_r4 {
constexpr U A = hybrid_r4::A;
constexpr std::array<int,22> virtuals{29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127};
struct Cell {
  U saving=0;
  // For each virtual prime, the next three scalar hinge increments.
  std::array<std::array<U,3>,virtuals.size()> increments{};
};
struct Mask { int r,s,t,zero,yes; };
struct Stage {int p; std::vector<Mask> states;};
std::vector<Stage> stages(const std::vector<int>& pp,int k){
  std::vector<Stage> out;
  std::map<std::array<int,3>,int> follow{{{0,0,0},0}};
  int next=503;
  auto first=std::lower_bound(pp.begin(),pp.end(),29);
  for(auto it=std::lower_bound(pp.begin(),pp.end(),503); it!=first;){
    int p=*--it,j=(k-1)/p,cut=(k-1)/next;
    Stage stage{p,{}};
    std::map<std::array<int,3>,int> cur;
    auto put=[&](int r,int s,int t){
      auto project=[&](bool hit){
        std::array<int,3> key{};
        unsigned n=0;
        for(int x:{r,s,t,hit?p:0}) if(x && x<=cut){
          if(n==3)return -1;
          key[n++]=x;
        }
        return follow.at(key);
      };
      cur[{r,s,t}]=stage.states.size();
      stage.states.push_back({r,s,t,project(false),project(true)});
    };
    put(0,0,0);
    for(auto ir=first;ir<it&&*ir<=j;++ir){
      put(*ir,0,0);
      for(auto is=ir+1;is<it&&*is<=j;++is){
        put(*ir,*is,0);
        for(auto iz=is+1;iz<it&&*iz<=j;++iz)put(*ir,*is,*iz);
      }
    }
    out.push_back(std::move(stage)); follow.swap(cur); next=p;
  }
  return out;
}
struct Sources {
  U lo,hi;
  std::array<std::array<U,3>,virtuals.size()> inc{};
};
Sources local(int h,int p,int a,int lower,int upper,int j,const std::vector<int>& cnt,size_t bands=virtuals.size()) {
  U den=U(p-1)*p*p, raw=U(h)*p*p, old=U(p-1)*upper;
  Sources src{grouped_core::lower_bound_z(raw,old,den),
              grouped_core::upper_bound_z(raw,U(p-1)*lower,den)};
  for(size_t i=0;i<bands;++i){
    U mixed=U(p-1)*p*cnt[j/virtuals[i]];
    W debit=W(std::min(raw,old)+mixed)*DEN+W(a)*den;
    for(int v=0;v<3;v++){
      U rem=v==0?mixed:0;
      W total=W(v+2)*raw*DEN;
      if(raw>rem && total>debit)
        src.inc[i][v]=down(W(A)*std::min(W(raw-rem)*DEN,total-debit),W(den)*(DEN-a));
    }
  }
  return src;
}
template<class Next> Cell step(const Sources& src, int p,int a,int rank,const Law& law,
             const Law& un,const Cell& zero,size_t bands,Next next){
  Cell out; W all=0,pos=0;
  std::array<std::array<W,3>,virtuals.size()> sums{};
  for(auto &f:law.terms){
    const Cell& child=next(f.d);
    all+=W(f.probLo)*child.saving;
    if(size_t(f.d-2)<un.terms.size())pos+=W(un.terms[f.d-2].probLo)*child.saving;
    for(size_t b=0;b<bands;++b)for(int v=0;v<3;v++)
      sums[b][v]+=W(f.probLo)*child.increments[b][v];
  }
  U resp=higher_bound(zero.increments[rank][0]/(p-1),zero.increments[rank][1],zero.increments[rank][2],p);
  out.saving=grouped_core::step(zero.saving,pos,all,p,a,src.lo,src.hi,resp,law);
  for(size_t b=0;b<bands;++b)for(int v=0;v<3;v++)
    out.increments[b][v]=add(src.inc[b][v],down(W(law.zeroLo)*zero.increments[b][v]+sums[b][v],S));
  std::fill(out.increments.begin()+bands,out.increments.end(),out.increments[bands-1]);
  return out;
}
void merge(Cell& a,const Cell& b){
  a.saving=std::max(a.saving,b.saving);
  for(size_t i=0;i<virtuals.size();++i)for(int v=0;v<3;++v)
    a.increments[i][v]=std::max(a.increments[i][v],b.increments[i][v]);
}
Cell broad(const hybrid_r4::Tail& row,int h){
  int ix=hybrid_r4::index(h);
  Cell v; v.saving=row.gain[ix];
  const std::array<U,3> values{
    hybrid_r4::extend(row.slope[ix],h,hybrid_r4::grid[ix]),
    hybrid_r4::extend(row.second[ix],h,hybrid_r4::grid[ix]),
    hybrid_r4::extend(row.third[ix],h,hybrid_r4::grid[ix])};
  v.increments.fill(values);
  return v;
}
U evaluate(const Base& n,const std::vector<Stage>& ps,const std::vector<int>& caps,
           int k,const EndBank& bank,const SlopeTable& late,int maskH) {
  // Positive transitions leaving the generic row are valued on the broad grid.
  const int H=n.n>40000?48:256;
  int t=n.tau,id=profile_id(n.n,bank.width),jmax=(k-1)/29;
  std::vector<int> cnt(jmax+1);
  for(int j=1;j<=jmax;j++)cnt[j]=cnt[j-1]+(n.n%j==0);
  std::vector<Cell> gen(H+1),gn(H+1),old(maskH+1),now;
  std::vector<unsigned char> attainable(H+1);
  attainable[1]=1;
  for(int w=1;w<=H;w++)if(attainable[w])
    for(int d=2;d<=16&&w*d<=H;d++)attainable[w*d]=1;
  for(int w=1;w<=H;w++)if(attainable[w]){
    int h=w*t; Cell c=broad(hybrid_r4::after.at(ps.front().p),h);
    if(h<=saved_heights){
      c.saving=std::max(c.saving,bank.rows.at(id)[h]/(S/A));
      U base=down(W(late.at(ps.front().p)[h])*(ps.front().p-1)*A,S);
      U projected=add(base,down(W(bank.response.at(id)[h])*A,slope_scale));
      for(auto& jet:c.increments)for(int v=0;v<3;v++)
        jet[v]=std::max({jet[v],bank.layers.at(id)[v][h],projected});
    }
    gen[w]=c;if(w<=maskH)old[w]=c;
  }
  std::vector<Cell> fallback(H*16+1);
  for(size_t st=0;st<ps.size();st++){
    auto &s=ps[st];int p=s.p,a=caps[p],j=(k-1)/p,j2=j/p;
    // For virtual primes greater than j, no mixed exclusion survives at this
    // or any later stage. Their complete scalar increment rows coincide.
    size_t bands=std::min(virtuals.size(),size_t(std::upper_bound(virtuals.begin(),virtuals.end(),j)-virtuals.begin()+1));
    int rank=std::upper_bound(virtuals.begin(),virtuals.end(),p)-virtuals.begin()-1;
    auto f=factor(p,a),un=factor(p,0);
    if(f.terms.back().d>16)throw std::runtime_error("rough support exceeds multiplier sieve");
    std::vector<unsigned char> ready(fallback.size());
    const auto &broad_row=hybrid_r4::after.at(p);
    for(auto &term:f.terms)
      for(int w=H/term.d+1;w<=H;++w)if(attainable[w]){
        int dst=w*term.d;
        if(!ready[dst]) {
          fallback[dst]=broad(broad_row,dst*t);
          ready[dst]=1;
        }
      }
    std::array<int,10> extra{};
    for(int i=1;i<=8;i++) extra[i]=extra[i-1]+(ps.size()>=st+1+i?cnt[j/ps[ps.size()-i].p]:0);
    int previous=st+1<ps.size()?ps[st+1].p:0;
    int base=p*cnt[j]+cnt[j2];
    for(int w=1;w<=H;w++)if(attainable[w]){
      int lower=base+(w>1&&previous?p*cnt[j/previous]:0);
      int upper=base+p*extra[rough_count_r3(w)];
      auto src=local(w*t,p,a,lower,upper,j,cnt,bands);
      gn[w]=step(src,p,a,rank,f,un,gen[w],bands,[&](int d)->const Cell&{
        int dst=w*d;return dst<=H?gen[dst]:fallback[dst];});
    }
    if(!maskH){gen.swap(gn);continue;}
    std::vector<std::vector<Sources>> cache(1+3*cnt[j/29],std::vector<Sources>(maskH+1));
    for(size_t count=0;count<cache.size();count++)
      for(int w=1;w<=maskH;w++)
        cache[count][w]=local(w*t,p,a,base+p*count,base+p*count,j,cnt,bands);
    now.resize(s.states.size()*(maskH+1));
    for(size_t si=0;si<s.states.size();si++){
      auto [r,c,b,z,y]=s.states[si];
      int minw=b?8:c?4:r?2:1;
      // The three identities exhaust the old rough divisors that can fit below j.
      int exact=(r?cnt[j/r]:0)+(c?cnt[j/c]:0)+(b?cnt[j/b]:0);
      for(int w=minw;w<=maskH;w++){
        int hits=(r!=0)+(c!=0)+(b!=0);
        if(!attainable[w]||rough_count_r3(w)<hits)continue;
        Cell &out=now[si*(maskH+1)+w];
        const auto &src=cache[exact][w];
        out=step(src,p,a,rank,f,un,old[z*(maskH+1)+w],bands,[&](int d)->const Cell&{
          int dst=w*d;if(y>=0&&dst<=maskH)return old[y*(maskH+1)+dst];
          return dst<=H?gen[dst]:fallback[dst];});
        merge(out,gn[w]);
      }
    }
    gen.swap(gn);old.swap(now);
  }
  return maskH?old[1].saving:gen[1].saving;
}
}
