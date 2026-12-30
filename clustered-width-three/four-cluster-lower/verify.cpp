#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int P=13,Q=25,NEG=-100000,GOOD=3*P;
using R=array<int,24>;
using B=array<int,44>;
int id[8][5],bid[16][5];
vector<pair<int,int>> S,T;
int add(int a,int b){return a==NEG||b==NEG?NEG:a+b;}
int pop(int m){return __builtin_popcount(m);}
int cap(int m){return m?4-pop(m):0;}
void initialize(){for(int m=0;m<8;m++)for(int b=0;b<=cap(m);b++){id[m][b]=S.size();S.emplace_back(m,b);}
for(int m=0;m<16;m++)for(int b=0;b<=cap(m);b++){bid[m][b]=T.size();T.emplace_back(m,b);}
assert(S.size()==24&&T.size()==44);}
int restrictMask(int m,int j){int a=0,k=0;for(int u=0;u<4;u++)if(u!=j){if(m&(1<<u))a|=1<<k;k++;}return a;}
template<class A> bool le(const A&a,const A&b){for(size_t i=0;i<a.size();i++)if(a[i]>b[i])return false;return true;}
template<class A> bool insert(vector<A>&pool,A x){for(auto&a:pool)if(le(a,x))return false;
pool.erase(remove_if(pool.begin(),pool.end(),[&](auto&a){return le(x,a);}),pool.end());pool.push_back(x);return true;}
R parallel(const R&a,const R&b){R z;z.fill(NEG);for(int i=0;i<24;i++){auto[m,k]=S[i];for(int h=0;h<=k;h++)for(int l=0;l<=k-h;l++)z[i]=max(z[i],add(a[id[m][h]],b[id[m][l]]));}return z;}
B project(const R&a,int j){B z;for(int i=0;i<44;i++){auto[m,k]=T[i];int u=restrictMask(m,j);z[i]=a[id[u][u?k:0]];}return z;}
B merge(const B&a,const B&b){B z;z.fill(NEG);for(int i=0;i<44;i++){auto[m,k]=T[i];for(int h=0;h<=k;h++)for(int l=0;l<=k-h;l++)z[i]=max(z[i],add(a[bid[m][h]],b[bid[m][l]]));}return z;}
R intro(const B&a){R z;z.fill(NEG);for(int i=0;i<24;i++){auto[m,k]=S[i];for(int v=0;v<=1;v++){int y=m|(v<<3),b=m?k-v:(v?3:0);if(pop(y)>4||b<0)continue;z[i]=max(z[i],add(a[bid[y][b]],Q*v-P));}}return z;}
void keep(vector<R>&pool,R z){if(z[0]>=GOOD)return;z[0]=max(z[0],0);for(auto&x:z)if(x<-GOOD)x=NEG;insert(pool,z);}
int rootScore(const R&a){int v=NEG;for(int i=0;i<24;i++)v=max(v,add(a[i],Q*pop(S[i].first)-GOOD));return v;}
R directIntro(const R&a,const R&b,const R&c){R z;z.fill(NEG);for(int i=0;i<24;i++){auto[m,k]=S[i];for(int v=0;v<=1;v++){int y=m|(v<<3),budget=m?k-v:(v?3:0);if(pop(y)>4||budget<0)continue;int x=restrictMask(y,0),t=restrictMask(y,1),w=restrictMask(y,2);for(int h=0;h<=budget;h++)for(int l=0;l<=budget-h;l++)for(int r=0;r<=budget-h-l;r++){int val=add(add(a[id[x][x?h:0]],b[id[t][t?l:0]]),c[id[w][w?r:0]]);z[i]=max(z[i],add(val,Q*v-P));}}}return z;}
bool covered(const vector<R>&pool,R z){if(z[0]>=GOOD)return true;z[0]=max(z[0],0);for(auto&a:pool)if(le(a,z))return true;return false;}
int main(int argc,char**argv){initialize();ifstream f(argv[1]);vector<R>pool;R r;while(f>>r[0]){for(int i=1;i<24;i++)f>>r[i];pool.push_back(r);}assert(!pool.empty());R zero{};assert(covered(pool,zero));for(auto&a:pool){assert(rootScore(a)>=0);assert(a[0]>=0&&a[0]<GOOD);}
long long pfull=0,ifull=0,pearly=0,iearly=0;ofstream w("witness1325.txt");for(size_t i=0;i<pool.size();i++){auto&a=pool[i];for(size_t j=0;j<pool.size();j++){auto&b=pool[j];
if(a[0]+b[0]>=GOOD)pearly++;else{pfull++;assert(covered(pool,parallel(a,b)));}
for(auto&c:pool){if(a[0]+b[0]+c[0]>=GOOD+P)iearly++;else{ifull++;auto z=directIntro(a,b,c);assert(covered(pool,z));assert(z==intro(merge(merge(project(a,0),project(b,1)),project(c,2))));}}}}
cout<<"verified "<<pool.size()<<" profiles, parallel early/full "<<pearly<<"/"<<pfull<<"; introduce early/full "<<iearly<<"/"<<ifull<<endl;}

