// Untrusted converter. Extract a backwards slice of unit propagation for
// every goal, in forward inference order. The resulting terms are checked
// again, independently of this program, in the Lean kernel.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
#include <utility>
#include <algorithm>
using Id=uint32_t;
using Row=std::vector<Id>;
static Id readVar() {
    Id x=0;
    for (int n=0;n<32;n+=7) {
        int c=getchar();
        if (c<0) throw std::runtime_error("EOF");
        x |= (c&127u)<<n;
        if(c<128) return x;
    }
    throw std::runtime_error("overflow");
}
static FILE *out;
static void emit(Id x) { if(fwrite(&x,4,1,out)!=1) throw std::runtime_error("write"); }
int main() {
    out=fopen(getenv("OUTPUT"),"wb");
    if(!out) return 1;
    Id vars=readVar(),source=readVar(),steps=readVar();
    std::vector<Row> db(1);
    std::vector<Id> count(source+steps+1),sum(count.size());
    std::vector<Row> edges(2*vars+2);
    std::vector<Id> why(edges.size()),needed(edges.size()),dead(edges.size());
    Row ids,units,trail;
    std::vector<std::pair<Id,Id>> slice;
    long long total=0,apps=0;
    emit(source); emit(steps);
    auto install=[&](Id id) {
        ids.push_back(id);
        count[id]=db[id].size();
        sum[id]=0;
        for(auto x:db[id]) { edges[x].push_back(id); sum[id]^=x; }
        if(count[id]==1) units.push_back(id);
    };
    for(Id i=1;i<=source+steps;i++) {
        if(i>source && (i-source-1)%64==0) {
            for(auto j:ids) for(auto x:db[j]) edges[x].clear();
            ids.clear(); units.clear();
            Id n=readVar(),j=0;
            while(n--) { j+=readVar(); if(!j || j>=i) return 2; install(j); }
        }
        Id len=readVar(),x=0;
        auto& row=db.emplace_back();
        emit(len);
        while(len--) { x=readVar()+(i>source?x:0); row.push_back(x); emit(x); }
        if(i<=source) continue;
        Id bad=0;
        auto setFalse=[&](Id l,Id r) {
            if(dead[l^1]) bad=r;
            else if(!dead[l]) { trail.push_back(l); dead[l]=1; why[l]=r; }
        };
        for(auto t:row) setFalse(t,0);
        for(auto j:units) { setFalse(db[j][0]^1,j); if(bad) break; }
        size_t used=0;
        while(!bad && used<trail.size()) {
            auto t=trail[used++];
            for(auto j:edges[t]) {
                sum[j]^=t;
                if(--count[j]==1 && !bad) setFalse(sum[j]^1,j);
                if(!count[j] && !bad) bad=j;
            }
        }
        if(!bad) { fprintf(stderr,"failed at %u\n",i); return 3; }
        auto mark=[&](Id r,Id pivot) {
            slice.emplace_back(r,pivot);
            apps+=db[r].size();
            for(auto l:db[r]) if(l!=pivot) {
                if(!dead[l]) throw std::runtime_error("bad implication");
                needed[l]=1;
            }
        };
        mark(bad,0);
        for(size_t t=trail.size(); t-->0;) {
            auto l=trail[t];
            if(needed[l] && why[l]) mark(why[l],l^1);
            if(t<used) for(auto j:edges[l]) { count[j]++; sum[j]^=l; }
            dead[l]=needed[l]=0;
        }
        emit(slice.size()); total+=slice.size();
        for(auto it=slice.rbegin();it!=slice.rend();++it) { emit(it->first); emit(it->second); }
        trail.clear(); slice.clear(); install(i);
    }
    if(!db.back().empty() || getchar()!=EOF || fclose(out)) return 4;
    printf("%u sources %u goals %lld reasons %lld literal applications\n",source,steps,total,apps);
}
