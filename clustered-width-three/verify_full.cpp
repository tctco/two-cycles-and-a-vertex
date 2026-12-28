// Independent exhaustive verification of every one of 2^22 interior subsets.
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
using U = uint32_t;
constexpr std::array<U,22> adjacency = {
 446,1,2097401,2097173,109,981,52,1064741,1054369,3488,64384,
 1664,1074560,906368,242688,1008640,974848,114688,106496,106496,4480,12};
constexpr std::array<U,3> ports = {7,2097165,3};
int main(){
 std::array<int,4> best{};
 for(U s=0;s<(1u<<22);++s){
  auto q=s; bool valid=true;
  while(q){
   U r=q&-q, seen=0;
   while(r){
    U bit=r&-r; r^=bit; seen|=bit;
    r |= adjacency[__builtin_ctz(bit)] & q & ~seen;
    if(__builtin_popcount(seen)>3){valid=false;break;}
   }
   if(!valid)break;
   q &= ~seen;
  }
  if(!valid)continue;
  const int c=__builtin_popcount(s);
  best[0]=std::max(best[0],c);
  for(unsigned i=0;i<ports.size();++i)
   if(!(s&ports[i]))best[i+1]=std::max(best[i+1],c);
 }
 assert((best==std::array<int,4>{11,10,10,10}));
 for(auto x:best)std::cout<<x<<" ";
 std::cout<<"\n";
}
