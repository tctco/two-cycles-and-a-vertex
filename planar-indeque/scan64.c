#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define MAX 60
static uint64_t adj[MAX], bad[MAX][MAX];
static int n,k;
static int pc(uint64_t x){return __builtin_popcountll(x);}
static int bit(uint64_t x){return __builtin_ctzll(x);}
static uint64_t single(uint64_t x){return x & -x;}
static int rec(uint64_t S,uint64_t cand,int need){
  if(need<=1) return pc(cand)>=need;
  if(pc(cand)<need) return 0;
  while(cand){
    uint64_t q=single(cand);cand^=q;int a=bit(q);uint64_t c=cand;
    for(uint64_t ss=S;ss;ss&=ss-1)c&=~bad[a][bit(ss)];
    if(rec(S|q,c,need-1))return 1;
    if(pc(cand)<need)break;
  }
  return 0;
}
static void init(void){
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
    uint64_t m=adj[a]&(1ull<<b)?adj[a]^adj[b]:adj[a]&adj[b];
    m&=~((1ull<<a)|(1ull<<b));bad[a][b]=bad[b][a]=m;
  }
}
static int read_g6(char *line){
  if(line[0]=='>'||line[0]=='\n')return 0;
  n=line[0]-63;if(n<1||n>MAX)return -1;
  memset(adj,0,sizeof adj);int q=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,q++){
    int val=line[1+q/6]-63;if(val<0 || val>=64)return -1;
    if(val&(1<<(5-q%6))){adj[i]|=1ull<<j;adj[j]|=1ull<<i;}
  }
  return n;
}
int main(int argc,char **argv){
  if(argc!=2){fprintf(stderr,"Usage: scan target_size < graph6\n");return 2;}k=atoi(argv[1]);
  char line[512];unsigned long count=0,fail=0;uint64_t total_edges=0;
  while(fgets(line,sizeof line,stdin)){
    int r=read_g6(line);if(r<0)return 2;if(!r)continue;
    int m=0;for(int u=0;u<n;u++)m+=pc(adj[u]);m/=2;total_edges+=m;
    init();count++;
    if(!rec(0,(1ull<<n)-1,k)){printf("FAIL n=%d k=%d edges=%d graph6=%s",n,k,m,line);fail++;fflush(stdout);}
  }
  fprintf(stderr,"scanned %lu graphs; fail %lu; total edges %llu\n",count,fail,(unsigned long long)total_edges);
  return 0;
}
