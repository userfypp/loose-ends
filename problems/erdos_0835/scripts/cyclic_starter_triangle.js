function exists(rows,cols,budget){
 const L=[],R=[],U=[],D=[],C=[],S=[];
 for(let i=0;i<=cols;i++){L[i]=i-1;R[i]=i+1;U[i]=D[i]=i;S[i]=0;}L[0]=cols;R[cols]=0;
 let ix=cols;
 for(const row of rows){const begin=ix+1;for(const j of row){const n=++ix,c=j+1;C[n]=c;S[c]++;U[n]=U[c];D[n]=c;D[U[c]]=n;U[c]=n;L[n]=n-1;R[n]=n+1;}R[ix]=begin;L[begin]=ix;}
 function cover(c){R[L[c]]=R[c];L[R[c]]=L[c];for(let i=D[c];i!==c;i=D[i])for(let j=R[i];j!==i;j=R[j]){D[U[j]]=D[j];U[D[j]]=U[j];S[C[j]]--;}}
 function uncover(c){for(let i=U[c];i!==c;i=U[i])for(let j=L[i];j!==i;j=L[j]){S[C[j]]++;D[U[j]]=j;U[D[j]]=j;}R[L[c]]=c;L[R[c]]=c;}
 let nodes=0;
 function go(){if(++nodes>budget)return -1;if(!R[0])return 1;let c=R[0];for(let j=R[c];j;j=R[j])if(S[j]<S[c])c=j;if(!S[c])return 0;cover(c);for(let i=D[c];i!==c;i=D[i]){for(let j=R[i];j!==i;j=R[j])cover(C[j]);const r=go();if(r!==0)return r;for(let j=L[i];j!==i;j=L[j])uncover(C[j]);}uncover(c);return 0;}
 return go();
}function starterSieve(masks){
 const starters=[];
 const ep=(u,v)=>(Math.min(u,v)-1)*16+(Math.max(u,v)-1);
 function make(U,used,match){
   if(U===0){const bm=match.reduce((s,[x,y])=>s|(1n<<BigInt(ep(x,y))),0n);starters.push({match,bm});return;}
   const b=U&-U,x=31-Math.clz32(b);
   let V=U^b;
   while(V){const z=V&-V,y=31-Math.clz32(z);V^=z;const s=y-x,d=Math.min(s,17-s),b2=1<<d;
    if(!(used&b2))make(U^b^z,used|b2,[...match,[x,y]]);
   }
 }
 make((1<<17)-2,0,[]);
 if(starters.length!==3857)throw Error('starter count mismatch: '+starters.length);
 const ts=[], to=[], ed=new Set();
 for(let u=0;u<17;u++)for(let v=u+1;v<17;v++){ed.add(u*17+v);for(let w=v+1;w<17;w++){
   const b=[u,v,w],m=a=>a.reduce((s,x)=>s|(1<<x),0);
   const k=Math.min(...Array.from({length:17},(_,t)=>m(b.map(x=>(x+t)%17))));
   if(!to.includes(k))to.push(k);
   ts.push({b,orb:to.indexOf(k),edges:[u*17+v,u*17+w,v*17+w]});
 }}
 if(ts.length!==680||ed.size!==136||to.length!==40)throw Error('bad dimensions');
 let attempts=0,qc=0,admitted=0,tri={SAT:0,UNSAT:0,UNKNOWN:0};
 const edgeId=(u,v)=>Math.min(u,v)*17+Math.max(u,v);
 function forPair(a,b,allowed){
   qc++;
   const mask=new Uint8Array(289);
   for(const S of [a,b])for(const [x,y] of S.match)mask[edgeId(x,y)]=1;
   const covered=new Uint8Array(289+40);
   for(const {edges,orb} of allowed)if(edges.every(e=>!mask[e])){
      covered[289+orb]=1;for(const e of edges)covered[e]=1;
   }
   for(const e of ed)if(!mask[e]&&!covered[e])return false;
   for(let o=289;o<329;o++)if(!covered[o])return false;
   let n=40;const E=new Map();for(const e of ed)if(!mask[e])E.set(e,n++);
   if(n!==160)throw Error("wrong number of triangle columns");
   const rows=allowed.filter(({edges})=>edges.every(e=>!mask[e])).map(({edges,orb})=>[orb,...edges.map(e=>E.get(e))]);
   const result=exists(rows,n,4000);tri[result===1?'SAT':result===0?'UNSAT':'UNKNOWN']++;
   return result!==0;
 }
 function search(same,cross,hasOne,C){
   const lists=[[],[]];
   for(const t of ts)lists[t.b.reduce((a,x)=>a^((C>>x)&1),0)].push(t);
   const mem=[new Map(),new Map()];
   function pass(a,b,p){
      if(a.bm&b.bm)return false;
      const key=a.bm|b.bm;const T=mem[p];if(!T.has(key))T.set(key,forPair(a,b,lists[p]));return T.get(key);
   }
   attempts++;

   if(hasOne){
     for(const a of same)for(let i=0;i<cross.length;i++)if(pass(a,cross[i],0)) for(let j=i+1;j<cross.length;j++)if(pass(a,cross[j],0)&&pass(cross[i],cross[j],1))return [a.match,cross[i].match,cross[j].match];
   }else{
     for(let i=0;i<same.length;i++)for(let j=i+1;j<same.length;j++)if(pass(same[i],same[j],0)) for(let k=j+1;k<same.length;k++)if(pass(same[i],same[k],0)&&pass(same[j],same[k],0))return [same[i].match,same[j].match,same[k].match];
   }
   return null;
 }
 const finite=(1<<17)-1,pop=x=>{let n=0;while(x){x&=x-1;n++;}return n},excluded=[],data=[];
 for(const mask of masks){const one=pop(mask>>>17)===1;const universe=mask&finite;
  const cs=Array.from({length:17},(_,i)=>i).filter(c=>Boolean(mask&(1<<c))===one);
  const valid=[];
  for(const c of cs){
    const C=((universe>>>c)|(universe<<(17-c)))&finite;
    const same=[],cross=[];
    for(const s of starters){
      const dif=s.match.reduce((t,[a,b])=>t+(((C>>a)^(C>>b))&1),0);
      if(dif===0)same.push(s);
      else if(one&&dif===8)cross.push(s);
    }
    if(search(same,cross,one,C))valid.push(c);
  }
  if(!valid.length)excluded.push(mask);
  data.push({mask,total:cs.length,pass:valid.length,valid});
 }
 return {attempts,qc,tri,starters:starters.length,excluded,qualified:data.reduce((s,r)=>s+r.pass,0),total:data.reduce((s,r)=>s+r.total,0),data};
}
const masks=process.argv.slice(2).map(Number); console.log(JSON.stringify(starterSieve(masks),null,2));
