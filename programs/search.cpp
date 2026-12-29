// exact clumsy packing number, own program, compared with the formula: search g N  (g=L,M(flips),T; all a,b up to N)
#include <bits/stdc++.h>
using namespace std; typedef vector<uint64_t> B;
int run(char g,int a,int b){
 vector<pair<int,int>> s;
 if(g=='T'){for(int i=0;i<=2*a;i++)s.push_back({i,0});for(int j=1;j<=b;j++)s.push_back({a,j});}
 else{for(int i=0;i<=a;i++)s.push_back({i,0});for(int j=1;j<=b;j++)s.push_back({0,j});}
 int n=s.size();
 set<vector<int>> P;vector<vector<int>> pl;vector<int> ori;int first=0;
 for(int r=0;r<(g=='M'?8:4);r++){
  auto t=s;for(int k=0;k<r%4;k++)for(auto&p:t)p={-p.second,p.first};
  if(r>=4)for(auto&p:t)p.first=-p.first;
  for(int dx=-n;dx<=2*n;dx++)for(int dy=-n;dy<=2*n;dy++){
   vector<int> c;bool ok=1;for(auto&p:t){int x=p.first+dx,y=p.second+dy;if(x<0||y<0||x>=n||y>=n){ok=0;break;}c.push_back(y*n+x);}
   if(!ok)continue;sort(c.begin(),c.end());if(P.insert(c).second)pl.push_back(c);}
  if(!r)first=pl.size();
 }
 int M=pl.size(),W=(M+63)/64;vector<vector<int>> at(n*n);
 for(int i=0;i<M;i++)for(int c:pl[i])at[c].push_back(i);
 vector<B> C(M,B(W));for(int i=0;i<M;i++)for(int c:pl[i])for(int j:at[c])C[i][j>>6]|=1ull<<(j&63);
 auto has=[&](int i,int j){return C[i][j>>6]>>(j&63)&1;};
 // U = unblocked set; need k more
 function<bool(const B&,int)> rec=[&](const B&U,int k){
  int u=-1;for(int w=0;w<W;w++)if(U[w]){u=w*64+__builtin_ctzll(U[w]);break;}
  if(u<0)return true; if(!k)return false;
  // a jam must contain a piece hitting u, itself unblocked
  if(k==1){for(int w=0;w<W;w++){uint64_t x=C[u][w]&U[w];while(x){int j=w*64+__builtin_ctzll(x);x&=x-1;bool ok=1;for(int v=0;v<W;v++)if(U[v]&~C[j][v]){ok=0;break;}if(ok)return true;}}return false;}
  for(int j=0;j<M;j++)if((U[j>>6]>>(j&63)&1)&&has(u,j)){B V=U;for(int v=0;v<W;v++)V[v]&=~C[j][v];if(rec(V,k-1))return true;}
  return false;};
 for(int k=1;k<=5;k++){
  for(int i=0;i<first;i++){B U(W);for(int j=0;j<M;j++)if(!has(i,j))U[j>>6]|=1ull<<(j&63);if(rec(U,k-1))return k;}
 }
 return 9;}
int f(char g,int a,int b){
 if(g!='T'){int r=2+(b>a+1)+(b>2*a+2);if(g=='L'&&a==1&&(b==3||b==5))r--;return r;}
 bool D=(2*a<=3*b+1&&b<=2*a+1)||(3*a+1<=b&&b<=4*a+1);return D?2:(a>2*b+1||b>6*a+2)?4:3;}
int main(int c,char**v){if(c!=3||strlen(v[1])!=1||!strchr("LMT",v[1][0])){fprintf(stderr,"usage: search g N   (g = L, M or T; M is an L piece that may be flipped)\n");return 1;}
 char g=v[1][0];int N=atoi(v[2]);int ok=0,bad=0;
 for(int m=1;m<=N;m++){for(int a=1;a<=m;a++)for(int s=0;s<(g=='T'&&a<m?2:1);s++){int A=s?m:a,Bb=s?a:m;int r=run(g,A,Bb);if(r==f(g,A,Bb))ok++;else{bad++;printf("BAD %c a=%d b=%d true %d formula %d\n",g,A,Bb,r,f(g,A,Bb));}fflush(stdout);}
 printf("%c up to %d: ok %d bad %d\n",g,m,ok,bad);fflush(stdout);}}
