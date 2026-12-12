// Reconstruct binary cyclic SQS(20) mixed-cover instances from checked batch generators.
// Usage: node cyclic_mixed_generate.js EXISTING_DIRECTORY BATCH (1 to 5).
// Writes DIMACS CNFs, exact covers and JSON, including 16 uncompressed cases for batch 1.
'use strict';
const jobs=[
function (process) {
'use strict';
const fs=require('fs');
const bit=(x)=>1<<x; function ks(n,k){let a=[];for(let m=(1<<k)-1;m<1<<n;){a.push(m);let l=m&-m,t=m+l;m=t+(((t^m)/l)>>>2)}return a} function pts(m){let v=[];while(m){let l=m&-m;m-=l;v.push(31-Math.clz32(l))}return v}
function dlx(rows,cols,cb,limit=1e10){const L=[],R=[],U=[],D=[],C=[],S=[],J=[];for(let i=0;i<=cols;i++){L[i]=i-1;R[i]=i+1;U[i]=D[i]=i;S[i]=0}L[0]=cols;R[cols]=0;let ix=cols;rows.forEach((row,k)=>{let begin=ix+1;row.forEach(j=>{let n=++ix,c=j+1;C[n]=c;J[n]=k;S[c]++;U[n]=U[c];D[n]=c;D[U[c]]=n;U[c]=n;L[n]=n-1;R[n]=n+1;});R[ix]=begin;L[begin]=ix});function cv(c){R[L[c]]=R[c];L[R[c]]=L[c];for(let i=D[c];i!=c;i=D[i])for(let j=R[i];j!=i;j=R[j]){D[U[j]]=D[j];U[D[j]]=U[j];S[C[j]]--}}function uc(c){for(let i=U[c];i!=c;i=U[i])for(let j=L[i];j!=i;j=L[j]){S[C[j]]++;D[U[j]]=U[D[j]]=j}R[L[c]]=L[R[c]]=c}let path=[],steps=0;function iter(){if(++steps>=limit)throw 'budget';if(!R[0]){cb(path);return}let c=R[0];for(let j=R[c];j;j=R[j])if(S[j]<S[c])c=j;if(!S[c])return;cv(c);for(let i=D[c];i!=c;i=D[i]){path.push(J[i]);for(let j=R[i];j!=i;j=R[j])cv(C[j]);iter();for(let j=L[i];j!=i;j=L[j])uc(C[j]);path.pop()}uc(c)}iter();return steps}
const quads=ks(10,4),trips=ks(10,3),tid=new Map(trips.map((m,i)=>[m,i])),sq=[];const gen=()=>dlx(quads.map(q=>pts(q).map(x=>tid.get(q^bit(x)))),120,l=>sq.push([...l]));
gen();const O=(1<<17)-1,FULL=(1<<20)-1; const action=(m,a,b)=>pts(m&O).reduce((h,v)=>h|bit((v*a+b)%17),m&~O);const tr=(m)=>(((m&O)<<1)&O)|((m>>16)&1)|(m&~O);let orb=new Int16Array(1<<20).fill(-1),nor=0;for(let q of ks(20,4)){if(orb[q]>=0)continue;let m=q;for(let t=0;t<17;t++){orb[m]=nor;m=tr(m)}nor++}
let masks=ks(17,10).concat(ks(17,9).map(m=>m|bit(17))),seen=new Set(),reps=[];for(let m of masks)if(!seen.has(m)){reps.push(m);for(let a=1;a<17;a++)for(let b=0;b<17;b++)seen.add(action(m,a,b))}
function designs(m){let p=pts(m),qo=quads.map(q=>orb[pts(q).reduce((k,i)=>k|bit(p[i]),0)]);let ans=[];for(let s of sq){let u=new Uint32Array(9),good=true;for(let j of s){const r=qo[j],mask=bit(r&31),w=r>>5;if(u[w]&mask){good=false;break}u[w]|=mask}if(good){u.design=[...s];ans.push(u)}}return ans}
function sieve(m,A,B){return A.flatMap(a=>B.filter(b=>a.every((w,i)=>!(w&b[i]))).map(b=>[a,b]))}

for(let m of [1535,131839]){
 let X=pts(m),Y=pts(FULL^m),pairs=ks(10,2).map(p=>pts(p)),p0=sieve(m,designs(m),designs(FULL^m)),pnum=0;
 for(let [A,B] of p0){
  let oc=new Int16Array(285).fill(-1),n=900;
  for(let r=0;r<285;r++)if(!((A[r>>5]|B[r>>5])&bit(r&31)))oc[r]=n++;
  if(n!==1125)throw Error(n);
  let rows=[],quadsRem=[];
  for(let i=0;i<45;i++)for(let j=0;j<45;j++){
   let [a,b]=pairs[i],[c,d]=pairs[j],data=[X[a],X[b],Y[c],Y[d]], mask=data.reduce((s,x)=>s|bit(x),0), col=oc[orb[mask]];
   if(col>=0){rows.push([i*10+c,i*10+d,450+j*10+a,450+j*10+b,col]);quadsRem.push(data)}
  }
  let cols=Array.from({length:n},()=>[]);
  rows.forEach((row,i)=>row.forEach(j=>cols[j].push(i+1)));
  let lines=[];
  for(let l of cols){lines.push(l.join(' ')+' 0');for(let i=0;i<l.length;i++)for(let j=0;j<i;j++)lines.push(-l[i]+' '+(-l[j])+' 0')}
  let id=m+'-'+pnum++;
  function note(s,half){return s.design.map(j=>pts(quads[j]).map(i=>half[i]))}
  const bundle={pure:[...note(A,X),...note(B,Y)],mixed:quadsRem,rows,X,Y,cols:n};
  const dir=process.argv[2]||'.';
  fs.writeFileSync(dir+'/'+id+'.json',JSON.stringify(bundle)+'\n');
  fs.writeFileSync(dir+'/'+id+'.xc',[n+' 0 '+rows.length,...rows.map(x=>'5 '+x.join(' '))].join('\n')+'\n');
  fs.writeFileSync(dir+'/'+id+'.cnf',['p cnf '+rows.length+' '+lines.length,...lines].join('\n')+'\n');
  console.log(id,rows.length,lines.length)
 }
}

},
function (process) {
'use strict';
const fs=require('fs');
const bit=(x)=>1<<x; function ks(n,k){let a=[];for(let m=(1<<k)-1;m<1<<n;){a.push(m);let l=m&-m,t=m+l;m=t+(((t^m)/l)>>>2)}return a} function pts(m){let v=[];while(m){let l=m&-m;m-=l;v.push(31-Math.clz32(l))}return v}
function dlx(rows,cols,cb,limit=1e10){const L=[],R=[],U=[],D=[],C=[],S=[],J=[];for(let i=0;i<=cols;i++){L[i]=i-1;R[i]=i+1;U[i]=D[i]=i;S[i]=0}L[0]=cols;R[cols]=0;let ix=cols;rows.forEach((row,k)=>{let begin=ix+1;row.forEach(j=>{let n=++ix,c=j+1;C[n]=c;J[n]=k;S[c]++;U[n]=U[c];D[n]=c;D[U[c]]=n;U[c]=n;L[n]=n-1;R[n]=n+1;});R[ix]=begin;L[begin]=ix});function cv(c){R[L[c]]=R[c];L[R[c]]=L[c];for(let i=D[c];i!=c;i=D[i])for(let j=R[i];j!=i;j=R[j]){D[U[j]]=D[j];U[D[j]]=U[j];S[C[j]]--}}function uc(c){for(let i=U[c];i!=c;i=U[i])for(let j=L[i];j!=i;j=L[j]){S[C[j]]++;D[U[j]]=U[D[j]]=j}R[L[c]]=L[R[c]]=c}let path=[],steps=0;function iter(){if(++steps>=limit)throw 'budget';if(!R[0]){cb(path);return}let c=R[0];for(let j=R[c];j;j=R[j])if(S[j]<S[c])c=j;if(!S[c])return;cv(c);for(let i=D[c];i!=c;i=D[i]){path.push(J[i]);for(let j=R[i];j!=i;j=R[j])cv(C[j]);iter();for(let j=L[i];j!=i;j=L[j])uc(C[j]);path.pop()}uc(c)}iter();return steps}
const quads=ks(10,4),trips=ks(10,3),tid=new Map(trips.map((m,i)=>[m,i])),sq=[];const gen=()=>dlx(quads.map(q=>pts(q).map(x=>tid.get(q^bit(x)))),120,l=>sq.push([...l]));
gen();const O=(1<<17)-1,FULL=(1<<20)-1; const action=(m,a,b)=>pts(m&O).reduce((h,v)=>h|bit((v*a+b)%17),m&~O);const tr=(m)=>(((m&O)<<1)&O)|((m>>16)&1)|(m&~O);let orb=new Int16Array(1<<20).fill(-1),nor=0;for(let q of ks(20,4)){if(orb[q]>=0)continue;let m=q;for(let t=0;t<17;t++){orb[m]=nor;m=tr(m)}nor++}
let masks=ks(17,10).concat(ks(17,9).map(m=>m|bit(17))),seen=new Set(),reps=[];for(let m of masks)if(!seen.has(m)){reps.push(m);for(let a=1;a<17;a++)for(let b=0;b<17;b++)seen.add(action(m,a,b))}
function designs(m){let p=pts(m),qo=quads.map(q=>orb[pts(q).reduce((k,i)=>k|bit(p[i]),0)]);let ans=[];for(let s of sq){let u=new Uint32Array(9),good=true;for(let j of s){const r=qo[j],mask=bit(r&31),w=r>>5;if(u[w]&mask){good=false;break}u[w]|=mask}if(good){u.design=[...s];ans.push(u)}}return ans}

function pairAll(A,B){let z=[];for(let a of A)for(let b of B){if(a.every((u,k)=>(u&b[k])===0))z.push([a,b])}return z}for(let m of [132351,2559,3069]){
 let X=pts(m),Y=pts(FULL^m),pairs=ks(10,2).map(p=>pts(p)),p0=pairAll(designs(m),designs(FULL^m)),pnum=0;
 const target = new Set(p0.map(([a,b])=>[...a.design.map(j=>pts(quads[j]).reduce((h,k)=>h|bit(X[k]),0)),...b.design.map(j=>pts(quads[j]).reduce((h,k)=>h|bit(Y[k]),0))].sort((a,b)=>a-b).join(','))); if(target.size!==p0.length)throw Error('dup');const maps=[];for(let a=1;a<17;a++)for(let b=0;b<17;b++)for(let pp of [[17,18,19],[18,17,19],[19,18,17],[17,19,18],[18,19,17],[19,17,18]]){let g=[...Array.from({length:17},(_,x)=>(a*x+b)%17),...pp];if(X.every(x=>m&bit(g[x])))maps.push(g)}const seen=new Set; for(let [A,B] of p0){const q=[...A.design.map(j=>pts(quads[j]).map(k=>X[k])),...B.design.map(j=>pts(quads[j]).map(k=>Y[k]))]; const ids=maps.map(g=>q.map(Q=>Q.reduce((h,k)=>h|bit(g[k]),0)).sort((a,b)=>a-b).join(','));if(ids.some(id=>!target.has(id)))throw Error('unclosed');if(seen.has(ids[0]))continue;for(let id of ids)seen.add(id);
  let oc=new Int16Array(285).fill(-1),n=900;
  for(let r=0;r<285;r++)if(!((A[r>>5]|B[r>>5])&bit(r&31)))oc[r]=n++;
  if(n!==1125)throw Error(n);
  let rows=[],quadsRem=[];
  for(let i=0;i<45;i++)for(let j=0;j<45;j++){
   let [a,b]=pairs[i],[c,d]=pairs[j],data=[X[a],X[b],Y[c],Y[d]], mask=data.reduce((s,x)=>s|bit(x),0), col=oc[orb[mask]];
   if(col>=0){rows.push([i*10+c,i*10+d,450+j*10+a,450+j*10+b,col]);quadsRem.push(data)}
  }
  let cols=Array.from({length:n},()=>[]);
  rows.forEach((row,i)=>row.forEach(j=>cols[j].push(i+1)));
  let lines=[];
  for(let l of cols){lines.push(l.join(' ')+' 0');for(let i=0;i<l.length;i++)for(let j=0;j<i;j++)lines.push(-l[i]+' '+(-l[j])+' 0')}
  let id=m+'-'+pnum++;
  function note(s,half){return s.design.map(j=>pts(quads[j]).map(i=>half[i]))}
  const bundle={pure:[...note(A,X),...note(B,Y)],mixed:quadsRem,rows,X,Y,cols:n};
  const dir=process.argv[2]||'.';
  fs.writeFileSync(dir+'/'+id+'.json',JSON.stringify(bundle)+'\n');
  fs.writeFileSync(dir+'/'+id+'.xc',[n+' 0 '+rows.length,...rows.map(x=>'5 '+x.join(' '))].join('\n')+'\n');
  fs.writeFileSync(dir+'/'+id+'.cnf',['p cnf '+rows.length+' '+lines.length,...lines].join('\n')+'\n');
  if(id.endsWith('-0'))console.log(m,p0.length,maps.length);
 }
 console.log('reps',m,pnum);
}

},
function (process) {
'use strict';
const fs=require('fs');
const bit=(x)=>1<<x; function ks(n,k){let a=[];for(let m=(1<<k)-1;m<1<<n;){a.push(m);let l=m&-m,t=m+l;m=t+(((t^m)/l)>>>2)}return a} function pts(m){let v=[];while(m){let l=m&-m;m-=l;v.push(31-Math.clz32(l))}return v}
function dlx(rows,cols,cb,limit=1e10){const L=[],R=[],U=[],D=[],C=[],S=[],J=[];for(let i=0;i<=cols;i++){L[i]=i-1;R[i]=i+1;U[i]=D[i]=i;S[i]=0}L[0]=cols;R[cols]=0;let ix=cols;rows.forEach((row,k)=>{let begin=ix+1;row.forEach(j=>{let n=++ix,c=j+1;C[n]=c;J[n]=k;S[c]++;U[n]=U[c];D[n]=c;D[U[c]]=n;U[c]=n;L[n]=n-1;R[n]=n+1;});R[ix]=begin;L[begin]=ix});function cv(c){R[L[c]]=R[c];L[R[c]]=L[c];for(let i=D[c];i!=c;i=D[i])for(let j=R[i];j!=i;j=R[j]){D[U[j]]=D[j];U[D[j]]=U[j];S[C[j]]--}}function uc(c){for(let i=U[c];i!=c;i=U[i])for(let j=L[i];j!=i;j=L[j]){S[C[j]]++;D[U[j]]=U[D[j]]=j}R[L[c]]=L[R[c]]=c}let path=[],steps=0;function iter(){if(++steps>=limit)throw 'budget';if(!R[0]){cb(path);return}let c=R[0];for(let j=R[c];j;j=R[j])if(S[j]<S[c])c=j;if(!S[c])return;cv(c);for(let i=D[c];i!=c;i=D[i]){path.push(J[i]);for(let j=R[i];j!=i;j=R[j])cv(C[j]);iter();for(let j=L[i];j!=i;j=L[j])uc(C[j]);path.pop()}uc(c)}iter();return steps}
const quads=ks(10,4),trips=ks(10,3),tid=new Map(trips.map((m,i)=>[m,i])),sq=[];const gen=()=>dlx(quads.map(q=>pts(q).map(x=>tid.get(q^bit(x)))),120,l=>sq.push([...l]));
gen();const O=(1<<17)-1,FULL=(1<<20)-1; const action=(m,a,b)=>pts(m&O).reduce((h,v)=>h|bit((v*a+b)%17),m&~O);const tr=(m)=>(((m&O)<<1)&O)|((m>>16)&1)|(m&~O);let orb=new Int16Array(1<<20).fill(-1),nor=0;for(let q of ks(20,4)){if(orb[q]>=0)continue;let m=q;for(let t=0;t<17;t++){orb[m]=nor;m=tr(m)}nor++}
let masks=ks(17,10).concat(ks(17,9).map(m=>m|bit(17))),seen=new Set(),reps=[];for(let m of masks)if(!seen.has(m)){reps.push(m);for(let a=1;a<17;a++)for(let b=0;b<17;b++)seen.add(action(m,a,b))}
function designs(m){let p=pts(m),qo=quads.map(q=>orb[pts(q).reduce((k,i)=>k|bit(p[i]),0)]);let ans=[];for(let s of sq){let u=new Uint32Array(9),good=true;for(let j of s){const r=qo[j],mask=bit(r&31),w=r>>5;if(u[w]&mask){good=false;break}u[w]|=mask}if(good){u.design=[...s];ans.push(u)}}return ans}

function pairAll(A,B){let z=[];for(let a of A)for(let b of B){if(a.every((u,k)=>(u&b[k])===0))z.push([a,b])}return z}const requested=process.argv.slice(3).map(Number); if(!requested.length||requested.some(m=>![132605,131967,1791,4607].includes(m)))throw Error("usage: node make.js destination mask...");
for(let m of requested){
 let X=pts(m),Y=pts(FULL^m),pairs=ks(10,2).map(p=>pts(p)),p0=pairAll(designs(m),designs(FULL^m)),pnum=0;
 const target = new Set(p0.map(([a,b])=>[...a.design.map(j=>pts(quads[j]).reduce((h,k)=>h|bit(X[k]),0)),...b.design.map(j=>pts(quads[j]).reduce((h,k)=>h|bit(Y[k]),0))].sort((a,b)=>a-b).join(','))); if(target.size!==p0.length)throw Error('dup');const maps=[];for(let a=1;a<17;a++)for(let b=0;b<17;b++)for(let pp of [[17,18,19],[18,17,19],[19,18,17],[17,19,18],[18,19,17],[19,17,18]]){let g=[...Array.from({length:17},(_,x)=>(a*x+b)%17),...pp];if(X.every(x=>m&bit(g[x])))maps.push(g)}const seen=new Set; for(let [A,B] of p0){const q=[...A.design.map(j=>pts(quads[j]).map(k=>X[k])),...B.design.map(j=>pts(quads[j]).map(k=>Y[k]))]; const ids=maps.map(g=>q.map(Q=>Q.reduce((h,k)=>h|bit(g[k]),0)).sort((a,b)=>a-b).join(','));if(ids.some(id=>!target.has(id)))throw Error('unclosed');if(seen.has(ids[0]))continue;for(let id of ids)seen.add(id);
  let oc=new Int16Array(285).fill(-1),n=900;
  for(let r=0;r<285;r++)if(!((A[r>>5]|B[r>>5])&bit(r&31)))oc[r]=n++;
  if(n!==1125)throw Error(n);
  let rows=[],quadsRem=[];
  for(let i=0;i<45;i++)for(let j=0;j<45;j++){
   let [a,b]=pairs[i],[c,d]=pairs[j],data=[X[a],X[b],Y[c],Y[d]], mask=data.reduce((s,x)=>s|bit(x),0), col=oc[orb[mask]];
   if(col>=0){rows.push([i*10+c,i*10+d,450+j*10+a,450+j*10+b,col]);quadsRem.push(data)}
  }
  let cols=Array.from({length:n},()=>[]);
  rows.forEach((row,i)=>row.forEach(j=>cols[j].push(i+1)));
  let lines=[];
  for(let l of cols){lines.push(l.join(' ')+' 0');for(let i=0;i<l.length;i++)for(let j=0;j<i;j++)lines.push(-l[i]+' '+(-l[j])+' 0')}
  let id=m+'-'+pnum++;
  function note(s,half){return s.design.map(j=>pts(quads[j]).map(i=>half[i]))}
  const bundle={pure:[...note(A,X),...note(B,Y)],mixed:quadsRem,rows,X,Y,cols:n};
  const dir=process.argv[2]||'.';
  fs.writeFileSync(dir+'/'+id+'.json',JSON.stringify(bundle)+'\n');
  fs.writeFileSync(dir+'/'+id+'.xc',[n+' 0 '+rows.length,...rows.map(x=>'5 '+x.join(' '))].join('\n')+'\n');
  fs.writeFileSync(dir+'/'+id+'.cnf',['p cnf '+rows.length+' '+lines.length,...lines].join('\n')+'\n');
  if(id.endsWith('-0'))console.log(m,p0.length,maps.length);
 }
 console.log('reps',m,pnum);
}

},
function (process) {
'use strict';
const fs=require('fs');
const bit=(x)=>1<<x; function ks(n,k){let a=[];for(let m=(1<<k)-1;m<1<<n;){a.push(m);let l=m&-m,t=m+l;m=t+(((t^m)/l)>>>2)}return a} function pts(m){let v=[];while(m){let l=m&-m;m-=l;v.push(31-Math.clz32(l))}return v}
function dlx(rows,cols,cb,limit=1e10){const L=[],R=[],U=[],D=[],C=[],S=[],J=[];for(let i=0;i<=cols;i++){L[i]=i-1;R[i]=i+1;U[i]=D[i]=i;S[i]=0}L[0]=cols;R[cols]=0;let ix=cols;rows.forEach((row,k)=>{let begin=ix+1;row.forEach(j=>{let n=++ix,c=j+1;C[n]=c;J[n]=k;S[c]++;U[n]=U[c];D[n]=c;D[U[c]]=n;U[c]=n;L[n]=n-1;R[n]=n+1;});R[ix]=begin;L[begin]=ix});function cv(c){R[L[c]]=R[c];L[R[c]]=L[c];for(let i=D[c];i!=c;i=D[i])for(let j=R[i];j!=i;j=R[j]){D[U[j]]=D[j];U[D[j]]=U[j];S[C[j]]--}}function uc(c){for(let i=U[c];i!=c;i=U[i])for(let j=L[i];j!=i;j=L[j]){S[C[j]]++;D[U[j]]=U[D[j]]=j}R[L[c]]=L[R[c]]=c}let path=[],steps=0;function iter(){if(++steps>=limit)throw 'budget';if(!R[0]){cb(path);return}let c=R[0];for(let j=R[c];j;j=R[j])if(S[j]<S[c])c=j;if(!S[c])return;cv(c);for(let i=D[c];i!=c;i=D[i]){path.push(J[i]);for(let j=R[i];j!=i;j=R[j])cv(C[j]);iter();for(let j=L[i];j!=i;j=L[j])uc(C[j]);path.pop()}uc(c)}iter();return steps}
const quads=ks(10,4),trips=ks(10,3),tid=new Map(trips.map((m,i)=>[m,i])),sq=[];const gen=()=>dlx(quads.map(q=>pts(q).map(x=>tid.get(q^bit(x)))),120,l=>sq.push([...l]));
gen();const O=(1<<17)-1,FULL=(1<<20)-1; const action=(m,a,b)=>pts(m&O).reduce((h,v)=>h|bit((v*a+b)%17),m&~O);const tr=(m)=>(((m&O)<<1)&O)|((m>>16)&1)|(m&~O);let orb=new Int16Array(1<<20).fill(-1),nor=0;for(let q of ks(20,4)){if(orb[q]>=0)continue;let m=q;for(let t=0;t<17;t++){orb[m]=nor;m=tr(m)}nor++}
let masks=ks(17,10).concat(ks(17,9).map(m=>m|bit(17))),seen=new Set(),reps=[];for(let m of masks)if(!seen.has(m)){reps.push(m);for(let a=1;a<17;a++)for(let b=0;b<17;b++)seen.add(action(m,a,b))}
function designs(m){let p=pts(m),qo=quads.map(q=>orb[pts(q).reduce((k,i)=>k|bit(p[i]),0)]);let ans=[];for(let s of sq){let u=new Uint32Array(9),good=true;for(let j of s){const r=qo[j],mask=bit(r&31),w=r>>5;if(u[w]&mask){good=false;break}u[w]|=mask}if(good){u.design=[...s];ans.push(u)}}return ans}

function pairAll(A,B){let z=[];for(let a of A)for(let b of B){if(a.every((u,k)=>(u&b[k])===0))z.push([a,b])}return z}const requested=process.argv.slice(3); const maskArg=requested.filter(x=>x!=="--hash-only").map(Number); const hashOnly=requested.includes("--hash-only"); const crypto=require("crypto"); if(maskArg.length===0||maskArg.some(m=>![133375,5117,135423,133629,132603,132479].includes(m)))throw Error("usage: node make.js destination mask... [--hash-only]");
for(let m of maskArg){
 let X=pts(m),Y=pts(FULL^m),pairs=ks(10,2).map(p=>pts(p)),p0=pairAll(designs(m),designs(FULL^m)),pnum=0;
 const target = new Set(p0.map(([a,b])=>[...a.design.map(j=>pts(quads[j]).reduce((h,k)=>h|bit(X[k]),0)),...b.design.map(j=>pts(quads[j]).reduce((h,k)=>h|bit(Y[k]),0))].sort((a,b)=>a-b).join(','))); if(target.size!==p0.length)throw Error('dup');const maps=[];for(let a=1;a<17;a++)for(let b=0;b<17;b++)for(let pp of [[17,18,19],[18,17,19],[19,18,17],[17,19,18],[18,19,17],[19,17,18]]){let g=[...Array.from({length:17},(_,x)=>(a*x+b)%17),...pp];if(X.every(x=>m&bit(g[x])))maps.push(g)}const seen=new Set; for(let [A,B] of p0){const q=[...A.design.map(j=>pts(quads[j]).map(k=>X[k])),...B.design.map(j=>pts(quads[j]).map(k=>Y[k]))]; const ids=maps.map(g=>q.map(Q=>Q.reduce((h,k)=>h|bit(g[k]),0)).sort((a,b)=>a-b).join(','));if(ids.some(id=>!target.has(id)))throw Error('unclosed');if(seen.has(ids[0]))continue;for(let id of ids)seen.add(id);
  let oc=new Int16Array(285).fill(-1),n=900;
  for(let r=0;r<285;r++)if(!((A[r>>5]|B[r>>5])&bit(r&31)))oc[r]=n++;
  if(n!==1125)throw Error(n);
  let rows=[],quadsRem=[];
  for(let i=0;i<45;i++)for(let j=0;j<45;j++){
   let [a,b]=pairs[i],[c,d]=pairs[j],data=[X[a],X[b],Y[c],Y[d]], mask=data.reduce((s,x)=>s|bit(x),0), col=oc[orb[mask]];
   if(col>=0){rows.push([i*10+c,i*10+d,450+j*10+a,450+j*10+b,col]);quadsRem.push(data)}
  }
  let cols=Array.from({length:n},()=>[]);
  rows.forEach((row,i)=>row.forEach(j=>cols[j].push(i+1)));
  let lines=[];
  for(let l of cols){lines.push(l.join(' ')+' 0');for(let i=0;i<l.length;i++)for(let j=0;j<i;j++)lines.push(-l[i]+' '+(-l[j])+' 0')}
  let id=m+'-'+pnum++;
  function note(s,half){return s.design.map(j=>pts(quads[j]).map(i=>half[i]))}
  const bundle={pure:[...note(A,X),...note(B,Y)],mixed:quadsRem,rows,X,Y,cols:n};
  const dir=process.argv[2]||'.';


  const cnf=['p cnf '+rows.length+' '+lines.length,...lines].join('\n')+'\n'; if(hashOnly)console.log(crypto.createHash('sha256').update(cnf).digest('hex')+'  '+id+'.cnf'); else fs.writeFileSync(dir+'/'+id+'.cnf',cnf);
  if(id.endsWith('-0'))console.error(m,p0.length,maps.length);
 }
 console.error('reps',m,pnum);
}

},
function (process) {
'use strict';
const fs=require('fs');
const bit=(x)=>1<<x; function ks(n,k){let a=[];for(let m=(1<<k)-1;m<1<<n;){a.push(m);let l=m&-m,t=m+l;m=t+(((t^m)/l)>>>2)}return a} function pts(m){let v=[];while(m){let l=m&-m;m-=l;v.push(31-Math.clz32(l))}return v}
function dlx(rows,cols,cb,limit=1e10){const L=[],R=[],U=[],D=[],C=[],S=[],J=[];for(let i=0;i<=cols;i++){L[i]=i-1;R[i]=i+1;U[i]=D[i]=i;S[i]=0}L[0]=cols;R[cols]=0;let ix=cols;rows.forEach((row,k)=>{let begin=ix+1;row.forEach(j=>{let n=++ix,c=j+1;C[n]=c;J[n]=k;S[c]++;U[n]=U[c];D[n]=c;D[U[c]]=n;U[c]=n;L[n]=n-1;R[n]=n+1;});R[ix]=begin;L[begin]=ix});function cv(c){R[L[c]]=R[c];L[R[c]]=L[c];for(let i=D[c];i!=c;i=D[i])for(let j=R[i];j!=i;j=R[j]){D[U[j]]=D[j];U[D[j]]=U[j];S[C[j]]--}}function uc(c){for(let i=U[c];i!=c;i=U[i])for(let j=L[i];j!=i;j=L[j]){S[C[j]]++;D[U[j]]=U[D[j]]=j}R[L[c]]=L[R[c]]=c}let path=[],steps=0;function iter(){if(++steps>=limit)throw 'budget';if(!R[0]){cb(path);return}let c=R[0];for(let j=R[c];j;j=R[j])if(S[j]<S[c])c=j;if(!S[c])return;cv(c);for(let i=D[c];i!=c;i=D[i]){path.push(J[i]);for(let j=R[i];j!=i;j=R[j])cv(C[j]);iter();for(let j=L[i];j!=i;j=L[j])uc(C[j]);path.pop()}uc(c)}iter();return steps}
const quads=ks(10,4),trips=ks(10,3),tid=new Map(trips.map((m,i)=>[m,i])),sq=[];const gen=()=>dlx(quads.map(q=>pts(q).map(x=>tid.get(q^bit(x)))),120,l=>sq.push([...l]));
gen();const O=(1<<17)-1,FULL=(1<<20)-1; const action=(m,a,b)=>pts(m&O).reduce((h,v)=>h|bit((v*a+b)%17),m&~O);const tr=(m)=>(((m&O)<<1)&O)|((m>>16)&1)|(m&~O);let orb=new Int16Array(1<<20).fill(-1),nor=0;for(let q of ks(20,4)){if(orb[q]>=0)continue;let m=q;for(let t=0;t<17;t++){orb[m]=nor;m=tr(m)}nor++}
let masks=ks(17,10).concat(ks(17,9).map(m=>m|bit(17))),seen=new Set(),reps=[];for(let m of masks)if(!seen.has(m)){reps.push(m);for(let a=1;a<17;a++)for(let b=0;b<17;b++)seen.add(action(m,a,b))}
function designs(m){let p=pts(m),qo=quads.map(q=>orb[pts(q).reduce((k,i)=>k|bit(p[i]),0)]);let ans=[];for(let s of sq){let u=new Uint32Array(9),good=true;for(let j of s){const r=qo[j],mask=bit(r&31),w=r>>5;if(u[w]&mask){good=false;break}u[w]|=mask}if(good){u.design=[...s];ans.push(u)}}return ans}

function pairAll(A,B){let z=[];for(let a of A)for(let b of B){if(a.every((u,k)=>(u&b[k])===0))z.push([a,b])}return z}const hashOnly=process.argv[3]==='hash'; const crypto=require('crypto');
const allowed={1919:[12,16],1983:[14,15,16],2015:[5]}; for(let m of [1919,1983,2015]){
 let X=pts(m),Y=pts(FULL^m),pairs=ks(10,2).map(p=>pts(p)),p0=pairAll(designs(m),designs(FULL^m)).filter(([A,B])=>B.design.some(j=>{let Q=pts(quads[j]).map(k=>Y[k]);return Q.filter(x=>x>=17).length===3&&Q.some(x=>allowed[m].includes(x))})),pnum=0;
 const target = new Set(p0.map(([a,b])=>[...a.design.map(j=>pts(quads[j]).reduce((h,k)=>h|bit(X[k]),0)),...b.design.map(j=>pts(quads[j]).reduce((h,k)=>h|bit(Y[k]),0))].sort((a,b)=>a-b).join(','))); if(target.size!==p0.length)throw Error('dup');const maps=[];for(let a=1;a<17;a++)for(let b=0;b<17;b++)for(let pp of [[17,18,19],[18,17,19],[19,18,17],[17,19,18],[18,19,17],[19,17,18]]){let g=[...Array.from({length:17},(_,x)=>(a*x+b)%17),...pp];if(X.every(x=>m&bit(g[x])))maps.push(g)}const seen=new Set; for(let [A,B] of p0){const q=[...A.design.map(j=>pts(quads[j]).map(k=>X[k])),...B.design.map(j=>pts(quads[j]).map(k=>Y[k]))]; const ids=maps.map(g=>q.map(Q=>Q.reduce((h,k)=>h|bit(g[k]),0)).sort((a,b)=>a-b).join(','));if(ids.some(id=>!target.has(id)))throw Error('unclosed');if(seen.has(ids[0]))continue;for(let id of ids)seen.add(id);
  let oc=new Int16Array(285).fill(-1),n=900;
  for(let r=0;r<285;r++)if(!((A[r>>5]|B[r>>5])&bit(r&31)))oc[r]=n++;
  if(n!==1125)throw Error(n);
  let rows=[],quadsRem=[];
  for(let i=0;i<45;i++)for(let j=0;j<45;j++){
   let [a,b]=pairs[i],[c,d]=pairs[j],data=[X[a],X[b],Y[c],Y[d]], mask=data.reduce((s,x)=>s|bit(x),0), col=oc[orb[mask]];
   if(col>=0){rows.push([i*10+c,i*10+d,450+j*10+a,450+j*10+b,col]);quadsRem.push(data)}
  }
  let cols=Array.from({length:n},()=>[]);
  rows.forEach((row,i)=>row.forEach(j=>cols[j].push(i+1)));
  let lines=[];
  for(let l of cols){lines.push(l.join(' ')+' 0');for(let i=0;i<l.length;i++)for(let j=0;j<i;j++)lines.push(-l[i]+' '+(-l[j])+' 0')}
  let id=m+'-'+pnum++;
  function note(s,half){return s.design.map(j=>pts(quads[j]).map(i=>half[i]))}
  const bundle={pure:[...note(A,X),...note(B,Y)],mixed:quadsRem,rows,X,Y,cols:n};
  const dir=process.argv[2]||'.';
  
  
  const cnf=['p cnf '+rows.length+' '+lines.length,...lines].join('\n')+'\n'; if(hashOnly)console.log(crypto.createHash('sha256').update(cnf).digest('hex')+'  '+id+'.cnf'); else if(!process.argv[3])fs.writeFileSync(dir+'/'+id+'.cnf',cnf);
  if(id.endsWith('-0'))console.error(m,p0.length,maps.length);
 }
 console.error('reps',m,pnum);
}

},
];
const args=[[],[],[132605,131967,1791,4607],[133375,5117,135423,133629,132603,132479],[]];
const batch=Number(process.argv[3])-1;
if(!jobs[batch]||!process.argv[2]) throw Error("node cyclic_mixed_generate.js DEST BATCH (1 to 5)");
jobs[batch]({argv:[process.argv[0],process.argv[1],process.argv[2],...args[batch].map(String)]});
