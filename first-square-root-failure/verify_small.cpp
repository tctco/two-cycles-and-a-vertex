// Enumerate labeled graphs whose induced cluster number is at most 3.
// Build the graph by adding one vertex; reject if any new 4-set is a cluster.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Graph = std::array<unsigned,10>;
bool adjacent(const Graph& g,int a,int b) { return (g[a]>>b)&1u; }
bool cluster4(const Graph& g,int a,int b,int c,int d) {
    int v[]={a,b,c,d};
    for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) for(int k=j+1;k<4;k++)
        if(adjacent(g,v[i],v[j])+adjacent(g,v[j],v[k])+adjacent(g,v[i],v[k])==2)
            return false;
    return true;
}
int main() {
    const std::uint64_t expected[]={1,2,8,49,392,3457,26512,108472,121240,0};
    std::vector<Graph> live(1);
    for(int n=1;n<=10;n++){
        std::vector<Graph> next;
        for(const auto& old:live) for(unsigned mask=0;mask<(1u<<(n-1));mask++){
            Graph g=old;
            g[n-1]=mask;
            for(int i=0;i<n-1;i++) if((mask>>i)&1u) g[i]|=1u<<(n-1);
            bool ok=true;
            for(int i=0;i<n-1&&ok;i++) for(int j=i+1;j<n-1&&ok;j++)
              for(int k=j+1;k<n-1&&ok;k++) if(cluster4(g,i,j,k,n-1)) ok=false;
            if(ok) next.push_back(g);
        }
        live.swap(next);
        std::cout << n << " " << live.size() << "\n";
        assert(live.size()==expected[n-1]);
    }
}
