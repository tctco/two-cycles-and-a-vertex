#include <algorithm>
#include <immintrin.h>
#include <cstdint>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int NEG=-100000; int P,Q;
using R=array<int,31>; using B=array<int,59>;
int id[8][5],bid[16][5];vector<pair<int,int>>S,T;
int add(int a,int b){return a==NEG||b==NEG?NEG:a+b;}
int pop(int m){return __builtin_popcount(m);}
int cap(int m){return m?5-pop(m):0;}
void initialize(){for(int m=0;m<8;m++)for(int b=0;b<=cap(m);b++){id[m][b]=S.size();S.emplace_back(m,b);}
for(int m=0;m<16;m++)for(int b=0;b<=cap(m);b++){bid[m][b]=T.size();T.emplace_back(m,b);}}
int restrictMask(int m,int j){int a=0,k=0;for(int u=0;u<4;u++)if(u!=j){if(m&(1<<u))a|=1<<k;k++;}return a;}
template<class A> bool le(const A&a,const A&b){size_t i=0;for(;i+8<=a.size();i+=8){auto x=_mm256_loadu_si256((const __m256i*)(a.data()+i));auto y=_mm256_loadu_si256((const __m256i*)(b.data()+i));if(_mm256_movemask_epi8(_mm256_cmpgt_epi32(x,y)))return false;}for(;i<a.size();i++)if(a[i]>b[i])return false;return true;}
R parallel(const R&a,const R&b){R z;z.fill(NEG);for(int i=0;i<31;i++){auto[m,k]=S[i];for(int h=0;h<=k;h++)for(int l=0;l<=k-h;l++)z[i]=max(z[i],add(a[id[m][h]],b[id[m][l]]));}return z;}
B project(const R&a,int j){B z;for(int i=0;i<59;i++){auto[m,k]=T[i];int u=restrictMask(m,j);z[i]=a[id[u][u?k:0]];}return z;}
B merge(const B&a,const B&b){B z;z.fill(NEG);for(int i=0;i<59;i++){auto[m,k]=T[i];for(int h=0;h<=k;h++)for(int l=0;l<=k-h;l++)z[i]=max(z[i],add(a[bid[m][h]],b[bid[m][l]]));}return z;}
R intro(const B&a){R z;z.fill(NEG);for(int i=0;i<31;i++){auto[m,k]=S[i];for(int v=0;v<=1;v++){int y=m|(v<<3),b=m?k-v:(v?4:0);if(b<0)continue;z[i]=max(z[i],add(a[bid[y][b]],Q*v-P));}}return z;}
template<class A>vector<A>read(const char*path){ifstream f(path);vector<A>pool;A a;while(f>>a[0]){for(int j=1;j<a.size();j++)f>>a[j];pool.push_back(a);}return pool;}
template<class A>int witness(const vector<A>&pool,const A&z){for(int i=0;i<pool.size();i++)if(le(pool[i],z))return i;return -1;}
int main(int argc,char**argv){P=atoi(argv[1]);Q=atoi(argv[2]);initialize();auto r=read<R>("absroot.txt");auto b=read<B>("absbag.txt");ofstream file("abswitness.txt");
for(auto&a:r)for(auto&s:r){int w=witness(r,parallel(a,s));assert(w>=0);file<<w<<'\n';}
cerr<<"parallel verified\n";
for(auto&a:r)for(auto&s:r){int w=witness(b,merge(project(a,0),project(s,1)));assert(w>=0);file<<w<<'\n';}
cerr<<"pair verified\n";
for(auto&a:b)for(auto&s:r){int w=witness(r,intro(merge(a,project(s,2))));assert(w>=0);file<<w<<'\n';}
cerr<<"intro verified\n";
}



