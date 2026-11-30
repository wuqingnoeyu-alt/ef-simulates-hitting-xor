import {addBit, neg} from './er_builder.mjs';

const bits={t:1,and:(a,b)=>a===1&&b===1?1:-1,or:(a,b)=>a===1||b===1?1:-1,xor:(a,b)=>a===b?-1:1};

function machine(b,words,initial,column) {
  let wires=initial.map(v=>v?b.t:-b.t), states=[initial.map(v=>v?1:-1)];
  const cubes=()=>states.map(s=>b.all(s.map((v,i)=>v*wires[i])));
  let previous=cubes(), member=b.any(previous);
  for(let i=0;i<words[0].length;i++) {
    const inputs=words.map(w=>w[i]), next=column(b,wires,...inputs);
    const reach=new Map();
    for(const s of states) {
      for(let k=0;k<(1<<words.length);k++) {
        const values=words.map((_,v)=>k&(1<<v)?1:-1);
        const row=column(bits,s,...values); reach.set(row.join(','),row);
      }
    }
    const last=member;
    wires=next; states=[...reach.values()]; const nextCubes=cubes(); member=b.any(nextCubes);
    for(const prev of previous) b.prove([-prev,member],[],inputs);
    b.rup([-last,member]); b.rup([member]); previous=nextCubes;
  }
  const conclude=(clause)=>{
    for(const cube of previous) b.rup([-cube,...clause]);
    b.rup(clause);
  };
  return {wires,conclude};
}

function combine(g,[a,b,c,d,e,f,match],x,y,z,w) {
  const [xy,a1]=addBit(g,x,y,a),[zw,b1]=addBit(g,z,w,b),[l,c1]=addBit(g,xy,zw,c);
  const [xz,d1]=addBit(g,x,z,d),[yw,e1]=addBit(g,y,w,e),[r,f1]=addBit(g,xz,yw,f);
  return [a1,b1,c1,d1,e1,f1,g.and(match,neg(g.xor(l,r)))];
}

export function regroup(b,a,c,d,e,left,right) {
  // The state contains a running conjunction of output equality bits.
  const {wires,conclude}=machine(b,[a,c,d,e],[0,0,0,0,0,0,1],combine);
  conclude([wires.at(-1)]);
  b.eqWord(left,right);
}

function le(g,a,b,prev) {
  return g.or(g.and(neg(a),b),g.and(neg(g.xor(a,b)),prev));
}
function eq(g,a,b,prev) { return g.and(neg(g.xor(a,b)),prev); }

export function bounded(b,a,c,h) {
  const col=(g,[u,v,A,B,C,E,F,G],x,y,z)=>{
    const [s,u1]=addBit(g,x,y,u),[w,v1]=addBit(g,z,z,v);
    return [u1,v1,le(g,x,z,A),le(g,y,z,B),le(g,s,w,C),eq(g,s,w,E),eq(g,x,z,F),eq(g,y,z,G)];
  };
  const {wires:[,carry,leA,leB,leSum,same,eqA,eqB],conclude}=machine(b,[a,c,h],[0,0,1,1,1,1,1,1],col);
  conclude([carry,-leA,-leB,leSum]);
  conclude([carry,-leA,-leB,-same,eqA]);
  conclude([carry,-leA,-leB,-same,eqB]);
  return {leA,leB,leSum,same,eqA,eqB};
}
export function leWord(g,a,b) {return a.reduce((p,x,i)=>le(g,x,b[i],p),g.t);}
export function eqWord(g,a,b) {return a.reduce((p,x,i)=>eq(g,x,b[i],p),g.t);}

export function compareCongruent(b,a,c,h,guards=[]) {
  return leWord(b.twin(guards),a.map((x,i)=>[x,c[i]]),h.map(x=>[x,x]));
}
