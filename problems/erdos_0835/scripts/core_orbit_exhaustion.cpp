// Exclude a volume-49152 trade on 17 moving and 15 fixed points.
// Compile with g++ -O3 -std=c++17; run profiles 0 0, 0 1, 1 1.
// Expected: 536764488 configurations total, 137 first-slice survivors, zero complete survivors.
#include <bits/stdc++.h>
using namespace std;
constexpr int P=17, U=(1<<P)-1;
int orbit[1<<P]; unsigned int stamp[1<<P],used[1<<P],token=0;
const int matchings[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};
int pop(int s){return __builtin_popcount((unsigned)s);}
int low(int x){return __builtin_ctz((unsigned)x);}
int rot(int x){return ((x<<1)&U)|(x>>16);}
vector<int> elts(int x){vector<int> out;for(;x;x&=x-1)out.push_back(low(x));return out;}
int norm(int m){int b=m; auto s=elts(m);for(int a=1;a<P;++a)for(int t=0;t<P;++t){int x=0;for(int p:s)x|=1<<((a*p+t)%P);b=min(b,x);}return b;}
array<int,3> prodSum(const vector<int>&a){
 array<int,3> out{};
 for(int j=0;j<3;j++){auto p=matchings[j];out[j]=(a[p[0]]*a[p[1]]+a[p[2]]*a[p[3]])%P;}
 return out;
}
struct Core{vector<int> plus,minus;};
Core core(const vector<int>&x,const vector<int>&y,const array<int,3>&p,int fixedMask){
 Core c{};
 for(int a=0;a<3;++a)for(int b=0;b<3;++b)if(a!=b)
  for(int e=0;e<2;++e)for(int f=0;f<2;++f){
   auto X=matchings[a];auto Y=matchings[p[b]];
   int m=(1<<x[X[2*e]])|(1<<x[X[2*e+1]])|(1<<y[Y[2*f]])|(1<<y[Y[2*f+1]]);
   if((m&~U)!=fixedMask)continue;
   if((b-a+3)%3==1)c.plus.push_back(m&U);else c.minus.push_back(m&U);
  }
 assert(c.plus.size()==c.minus.size());return c;
}
vector<pair<int,int>> finitePairs;
long long examined[6]{}, passedFirst[6]{}, allPassed[6]{};
bool testSlice(const Core &C,const vector<pair<int,int>>& Q,int common){
 ++token;
 int s=Q.size();
 for(int j=0;j<(1<<s);j++){
  int m=common;for(int i=0;i<s;i++)m|=1<<((j&(1<<i))?Q[i].second:Q[i].first);
  auto &a=(pop(j)&1)?C.minus:C.plus;
  for(int b:a){int id=orbit[m|b];if(stamp[id]==token)return false;stamp[id]=token;}
 }
 for(int j=0;j<(1<<s);j++){
  int m=common;for(int i=0;i<s;i++)m|=1<<((j&(1<<i))?Q[i].second:Q[i].first);
  auto &a=(pop(j)&1)?C.plus:C.minus;
  for(int b:a){int id=orbit[m|b];if(stamp[id]!=token||used[id]==token)return false;used[id]=token;}
 }
 return true;
}
void searchPairs(const vector<Core>& cores,int available,int mixed){
 const Core& C=cores.front();
 if(!available){
  int s=finitePairs.size();
  examined[s]++;
  if(!testSlice(C,finitePairs,0))return;
  passedFirst[s]++;
  for(const auto & cc:cores){
   if(&cc!=&C&&!testSlice(cc,finitePairs,0))return;
   for(int m=mixed;m;m=(m-1)&mixed)if(!testSlice(cc,finitePairs,m))return;
  }
  allPassed[s]++;
  return;
 }
 int x=low(available);available^=1<<x;
 searchPairs(cores,available,mixed|(1<<x));
 for(int todo=available;todo;todo&=todo-1){int y=low(todo);finitePairs.push_back({x,y});searchPairs(cores,available^(1<<y),mixed);finitePairs.pop_back();}
}
int main(int argc,char**argv){
 int a=0,b=0;
 if(argc>1)a=atoi(argv[1]);
 if(argc>2)b=atoi(argv[2]);
 assert(0<=a&&a<=1&&0<=b&&b<=1);
 for(int m=0;m<=U;m++){int t=m;orbit[m]=m;for(int i=1;i<P;i++){t=rot(t);orbit[m]=min(orbit[m],t);}}
 int c1=0,coreCount=0;
 const int fixed=(a?(1<<17):0)|(b?(1<<18):0);
 for(int X=0;X<=U;X++)if(pop(X)==4-a&&X==norm(X)){
  c1++;auto x=elts(X);if(a)x.push_back(17);
  for(int Y=(U^X);Y;Y=(Y-1)&(U^X))if(pop(Y)==4-b){
   auto y=elts(Y);if(b)y.push_back(18);
   array<int,3> p={0,1,2};
   do{
    coreCount++;
    vector<Core> checks;
    for(int fm=fixed;;fm=(fm-1)&fixed){auto c=core(x,y,p,fm);if(!c.plus.empty()) checks.push_back(move(c));if(!fm)break;}
    searchPairs(checks,U^(X|Y),0);
   }while(next_permutation(p.begin(),p.end()));
  }
 }
 cout<<"profile "<<a<<","<<b<<"; Q1 affine reps "<<c1<<"; coupled cores "<<coreCount<<"\n";
 for(int i=0;i<6;i++)cout<<"finite pairs="<<i<<" matchings "<<examined[i]<<" first slice "<<passedFirst[i]<<" all slices "<<allPassed[i]<<"\n";
}
