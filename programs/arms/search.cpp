// all jams with exactly k pieces (up to order): search p q b k limit
// Prints one jam per line and nothing if there is none. If the search is not complete, it says so and the exit code is not 0.
#include <bits/stdc++.h>
using namespace std;typedef bitset<6000> B;
int main(int c,char**a){if(c!=6){fprintf(stderr,"usage: search p q b k limit\n");return 1;}
 bool stopped=false;int p=atoi(a[1]),q=atoi(a[2]),b=atoi(a[3]),K=atoi(a[4]);long lim=atol(a[5]);int W=p+q,N=W+b+1;
 struct P{int r,x,y;};vector<P> v;vector<vector<int>> cells;
 for(int r=0;r<4;r++){int w=r%2?b:W,h=r%2?W:b;for(int x=0;x+w<N;x++)for(int y=0;y+h<N;y++){set<int> s;auto add=[&](int i,int j){s.insert((x+i)*N+y+j);};
  for(int i=0;i<=W;i++){if(r==0)add(i,0);if(r==1)add(b,i);if(r==2)add(i,b);if(r==3)add(0,i);}
  for(int i=0;i<=b;i++){if(r==0)add(p,i);if(r==1)add(i,p);if(r==2)add(q,i);if(r==3)add(i,q);}
  v.push_back({r,x,y});cells.emplace_back(s.begin(),s.end());}}
 int n=v.size();if(n>6000){fprintf(stderr,"TOO LARGE: %d placements, at most 6000 are possible\n",n);return 3;}
 vector<B> at(N*N),cf(n);for(int i=0;i<n;i++)for(int z:cells[i])at[z][i]=1;
 size_t mx=0;for(int i=0;i<n;i++){for(int z:cells[i])cf[i]|=at[z];mx=max(mx,cf[i].count());}
 set<vector<int>> out;vector<int> ch;auto t0=chrono::steady_clock::now();
 function<void(B)> go=[&](B f){if((long)out.size()>=lim)return;
  if(chrono::steady_clock::now()-t0>chrono::seconds(20)){stopped=true;return;}
  int l=K-ch.size();if(f.none()){if(!l){auto s=ch;sort(s.begin(),s.end());out.insert(s);}return;}
  if(!l||f.count()>mx*l)return;int t=f._Find_first();
  // most useful target: just the first free placement
  for(int i=cf[t]._Find_first();i<6000;i=cf[t]._Find_next(i))if(f[i]){ch.push_back(i);go(f&~cf[i]);ch.pop_back();}};
 B f;for(int i=0;i<n;i++)f[i]=1;go(f);
 for(auto&s:out){for(int i:s)printf("%d %d %d ",v[i].r,v[i].x,v[i].y);puts("");}
 if(stopped){fprintf(stderr,"INCOMPLETE: stopped after 20 seconds, jams may be missing\n");return 2;}}
