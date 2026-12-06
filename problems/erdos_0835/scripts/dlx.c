/* Generic exact cover (Knuth's Algorithm X with dancing links), all items primary.
   Build: cc -O2 -o dlx dlx.c
   Input (stdin): nitems noptions, then one line per option: len item1 ... itemlen.
   Usage: ./dlx [maxnodes] [seed]; prints "SOLUTION i1 i2 ..." (option indices),
   "NONE nodes=..." if the search is exhaustive, or "LIMIT nodes=..." if maxnodes is hit.
   Example: python3 cyclic_large_set.py emit 2 19 17 | ./dlx  finds a cyclic LS(2,3,19)
   in a few seconds. On the cyclic LSQS(20) (emit 3 20 17) it returned nothing in
   5 minutes, and it does not find a plain SQS(16) in 60 seconds: it is too weak for
   order 20, and a SAT solver is needed there. */
#include <stdio.h>
#include <stdlib.h>
typedef struct { int L,R,U,D,C,opt; } Node;
Node *n; int *S; int nn=0, nitems, nopts; long long nodes=0, maxnodes; int *sol; int depth=0; int *fin; int fdepth=0;
static void cover(int c){ n[n[c].R].L=n[c].L; n[n[c].L].R=n[c].R;
  for(int i=n[c].D;i!=c;i=n[i].D) for(int j=n[i].R;j!=i;j=n[j].R){ n[n[j].D].U=n[j].U; n[n[j].U].D=n[j].D; S[n[j].C]--; } }
static void uncover(int c){ for(int i=n[c].U;i!=c;i=n[i].U) for(int j=n[i].L;j!=i;j=n[j].L){ S[n[j].C]++; n[n[j].D].U=j; n[n[j].U].D=j; }
  n[n[c].R].L=c; n[n[c].L].R=c; }
static int search(void){
  if(n[0].R==0){ for(int i=0;i<depth;i++) fin[i]=sol[i]; fdepth=depth; return 1; }
  if(++nodes>maxnodes) return -1;
  int c=-1, best=1<<30;
  for(int j=n[0].R;j!=0;j=n[j].R) if(S[j]<best){best=S[j];c=j; if(best<=1)break;}
  if(best==0) return 0;
  cover(c);
  for(int r=n[c].D;r!=c;r=n[r].D){
    sol[depth++]=n[r].opt;
    for(int j=n[r].R;j!=r;j=n[j].R) cover(n[j].C);
    int res=search();
    for(int j=n[r].L;j!=r;j=n[j].L) uncover(n[j].C);
    depth--;
    if(res!=0){ uncover(c); return res; }
  }
  uncover(c); return 0;
}
int main(int argc,char**argv){
  maxnodes = argc>1? atoll(argv[1]) : 1000000000LL; unsigned seed= argc>2? atoi(argv[2]):0;
  if(scanf("%d %d",&nitems,&nopts)!=2) return 1;
  int rd=0;
  int cap=nitems+1+ 64*nopts+10; n=calloc(cap,sizeof(Node)); S=calloc(nitems+1,sizeof(int)); sol=calloc(nitems+1,sizeof(int)); fin=calloc(nitems+1,sizeof(int));
  for(int i=0;i<=nitems;i++){ n[i].L=(i+nitems)%(nitems+1); n[i].R=(i+1)%(nitems+1); n[i].U=n[i].D=i; n[i].C=i; }
  nn=nitems+1;
  int *ord=malloc(nopts*sizeof(int)); int **opt=malloc(nopts*sizeof(int*)); int *olen=malloc(nopts*sizeof(int));
  for(int o=0;o<nopts;o++){ rd+=scanf("%d",&olen[o]); opt[o]=malloc(olen[o]*sizeof(int)); for(int t=0;t<olen[o];t++){rd+=scanf("%d",&opt[o][t]);} ord[o]=o; }
  if(seed){ srand(seed); for(int i=nopts-1;i>0;i--){int j=rand()%(i+1); int t=ord[i]; ord[i]=ord[j]; ord[j]=t;} }
  for(int oo=0;oo<nopts;oo++){ int o=ord[oo]; int first=-1;
    for(int t=0;t<olen[o];t++){ int c=opt[o][t]+1; int x=nn++;
      n[x].C=c; n[x].opt=o; n[x].D=c; n[x].U=n[c].U; n[n[c].U].D=x; n[c].U=x; S[c]++;
      if(first<0){ first=x; n[x].L=n[x].R=x; } else { n[x].R=first; n[x].L=n[first].L; n[n[first].L].R=x; n[first].L=x; } } }
  int r=search();
  if(r==1){ printf("SOLUTION"); for(int i=0;i<fdepth;i++) printf(" %d",fin[i]); printf("\n"); }
  else if(r==0) printf("NONE nodes=%lld\n",nodes); else printf("LIMIT nodes=%lld\n",nodes);
  return 0;
}
