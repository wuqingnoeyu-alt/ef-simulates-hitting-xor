import fs from 'node:fs';
import {pathToFileURL} from 'node:url';
import {ER, addWord, neg, constant} from './er_builder.mjs';
import {bounded, compareCongruent, eqWord as wordEqual, leWord, regroup} from './word_fsm_er.mjs';
import {affine, inferCombination, parseCNF, prepare} from './linear_f2_er.mjs';

export function compile(input,certificate,{debug=false}={}) {
  const problem=parseCNF(input), setup=prepare(problem,certificate);
  const {variables:x,n,flats,pairs,width:W}=setup;
  const clauses=problem.clauses.filter(c=>!c.some(x=>c.includes(-x)));
  const b=new ER(problem.nv,clauses,debug);
  const cap=j=>constant(b,W,1n<<BigInt(n-j));
  const add=(a,c)=>addWord(b,a,c);
  const extend=(p,z)=>[...p,z];
  function counts(g,j,p) {
    const K=flats.map(f=>g.all(f.stages[j].masks.map(mask=>affine(g,p,mask))));
    const terms=K.map((k,i)=>Array.from({length:W},(_,a)=>a===flats[i].stages[j].shift?k:neg(g.t)));
    const acc=[constant(g,W,0n)];
    for(const term of terms) acc.push(addWord(g,acc.at(-1),term));
    return {K,terms,acc,sum:acc.at(-1)};
  }
  function lift(j,base,z,fixed,guard) {
    b.eq(z,fixed,[guard]);
    const ps=base.map(a=>[a,a]); ps.push([z,fixed]);
    return counts(b.twin([guard]),j,ps).sum;
  }
  function recurrence(j,p,P,L,R) {
    for(let i=0;i<flats.length;i++) {
      const y=add(L.terms[i],R.terms[i]);
      const test=affine(b,extend(p,-b.t),flats[i].stages[j+1].masks.at(-1)??0n);
      b.eqWord(y,P.terms[i],[],[P.K[i],test]);
      const prev=add(L.acc[i],R.acc[i]), next=add(prev,y);
      addWord(b.twin(),P.acc[i].map((a,k)=>[a,prev[k]]),P.terms[i].map((a,k)=>[a,y[k]]));
      regroup(b,L.acc[i],R.acc[i],L.terms[i],R.terms[i],next,add(L.acc[i+1],R.acc[i+1]));
      b.eqWord(P.acc[i+1],add(L.acc[i+1],R.acc[i+1]));
    }
  }
  function leaf(p,P) {
    for(const {i,j,rows,witness} of pairs) {
      const g=[P.K[i],P.K[j]];
      inferCombination(b,p,rows,witness,g);
      b.rup(g.map(a=>-a));
    }
    let any=-b.t;
    for(let i=0;i<flats.length;i++) {
      const k=P.K[i];
      b.rup([-any,-k]);
      const next=b.or(any,k);
      b.eqWord(P.acc[i+1],Array.from({length:W},(_,a)=>a===0?next:-b.t),[],[any,k]);
      any=next;
    }
    b.rup([leWord(b,P.sum,cap(n))]);
    return any;
  }
  function transition(j,p,P) {
    const L=counts(b,j+1,extend(p,-b.t)), R=counts(b,j+1,extend(p,b.t));
    recurrence(j,p,P,L,R);
    const sum=add(L.sum,R.sum), flags=bounded(b,L.sum,R.sum,cap(j+1));
    const [lP,lS]=compareCongruent(b,P.sum,sum,cap(j));
    b.rup([-flags.leA,-flags.leB,lP]);
    return {L,R,flags,lP,lS};
  }
  function nonOverflow(j,p,P) {
    let q=p, Q=P;
    const start=leWord(b,Q.sum,cap(j));
    let before=start;
    for(let t=j;t<n;t++) {
      const {flags}=transition(t,q,Q);
      const z=flags.leA;
      const l=lift(t+1,q,z,-b.t,-z), r=lift(t+1,q,z,b.t,z);
      const [actual]=leWord(b.twin([-z]),l,cap(t+1).map(v=>[v,v]));
      leWord(b.twin([z]),r,cap(t+1).map(v=>[v,v]));
      b.prove([before,-actual],[],[z]);
      b.rup([start,-actual]);
      before=actual;
      q=extend(q,z);Q=counts(b,t+1,q);
    }
    leaf(q,Q);
    b.rup([start]);
  }

  let p=[], P=counts(b,0,p), isFull=wordEqual(b,P.sum,cap(0));
  b.rup([isFull]);
  for(let j=0;j<n;j++) {
    const {L,R,flags}=transition(j,p,P);
    nonOverflow(j+1,extend(p,-b.t),L);
    nonOverflow(j+1,extend(p,b.t),R);
    b.rup([flags.same]); b.rup([flags.eqA]); b.rup([flags.eqB]);
    const z=x[j];
    const l=lift(j+1,p,z,-b.t,-z), r=lift(j+1,p,z,b.t,z);
    const [full]=wordEqual(b.twin([-z]),l,cap(j+1).map(v=>[v,v]));
    wordEqual(b.twin([z]),r,cap(j+1).map(v=>[v,v]));
    b.prove([full],[],[z]);
    p=extend(p,z);P=counts(b,j+1,p);isFull=full;
  }
  const any=leaf(p,P);
  b.rup([any]);
  for(let i=0;i<flats.length;i++) {
    const f=flats[i], k=P.K[i];
    for(const {witness,l} of f.weak) {
      inferCombination(b,p,f.leaf,witness,[k]);
      b.rup([-k,-l]);
    }
    b.rup([-k]);
  }
  b.rup([]);
  const drat=b.write(), cnf='p cnf '+problem.nv+' '+clauses.length+'\n'+clauses.map(c=>c.length?c.join(' ')+' 0':'0').join('\n')+'\n';
  return {cnf,drat,n,m:flats.length,width:W,extensions:b.last-problem.nv,steps:b.lines.length};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
  try {
    const [cnf,cert,prefix,flag]=process.argv.slice(2);
    if(!prefix||flag&&flag!=='--debug-rup')throw Error('Usage: node compiler/hitting_to_drat.mjs input.cnf certificate.json output-prefix [--debug-rup]');
    const {cnf:source,drat,...stats}=compile(fs.readFileSync(cnf,'utf8'),JSON.parse(fs.readFileSync(cert,'utf8')),{debug:flag==='--debug-rup'});
    fs.writeFileSync(prefix+'.cnf',source);fs.writeFileSync(prefix+'.drat',drat);
    console.log(JSON.stringify(stats));
  } catch(e) { console.error(e.message);process.exitCode=1; }
}
