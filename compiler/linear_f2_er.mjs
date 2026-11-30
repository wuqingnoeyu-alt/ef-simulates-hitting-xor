export const par=v=>{let p=0;while(v){p^=1;v&=v-1n;}return p;};
const bit=i=>1n<<BigInt(i);
const pivot=x=>x.toString(2).length-1;
function echelon(vec) {
  const rows=new Map();
  for(let i=0;i<vec.length;i++) {
    let x=vec[i], source=bit(i);
    while(x) {
      const p=pivot(x), r=rows.get(p);
      if(!r){rows.set(p,[x,source]);break;}
      x^=r[0];source^=r[1];
    }
  }
  return rows;
}
function solve(rows,x) {
  let ans=0n;
  while(x) {
    const r=rows.get(pivot(x)); if(!r)return null;
    x^=r[0];ans^=r[1];
  }
  return ans;
}
function kernel(constraints,width) {
  const rows=echelon(constraints), ps=[...rows.keys()].sort((a,b)=>a-b), v=[];
  for(let p=0;p<width;p++) if(!rows.has(p)) {
    let x=bit(p);
    for(const r of ps) if(par(x&rows.get(r)[0])) x|=bit(r);
    v.push(x);
  }
  return v;
}
function flat(rows,n) {
  const columns=Array.from({length:n},(_,j)=>rows.reduce((w,r,i)=>w|((r>>BigInt(j+1)&1n)<<BigInt(i)),0n));
  const rhs=rows.reduce((w,r,i)=>w|((r&1n)<<BigInt(i)),0n);
  const stages=[]; let u=[];
  for(let j=0;j<=n;j++) {
    for(const x of kernel(columns.slice(j),rows.length))
      if(solve(echelon(u),x)===null) u=[...u,x];
    const rank=rows.length-u.length;
    if(j===0&&u.some(x=>par(x&rhs)))return null;
    const masks=u.map(x=>rows.reduce((w,r,i)=>x&bit(i)?w^r:w,0n));
    if(j&&rank!==stages[j-1].rank&&rank!==stages[j-1].rank-1)throw Error('invalid rank transition');
    stages.push({shift:n-j-rank,masks,rank});
  }
  return stages;
}

export function parseCNF(text) {
  const tokens=text.split(/\r?\n/).map(l=>l.trim()).filter(l=>l&&!/^c(?:\s|$)/.test(l)).join(' ').split(/\s+/);
  if(tokens[0]!=='p'||tokens[1]!=='cnf'||!tokens.slice(2).every(x=>/^-?\d+$/.test(x)))throw Error('invalid DIMACS');
  const [nv,nc,...vals]=tokens.slice(2).map(Number);
  if(!Number.isSafeInteger(nv)||nv<0||nv>1e9||!Number.isSafeInteger(nc)||nc<0)throw Error('invalid DIMACS header');
  const clauses=[];let cur=[];
  for(const x of vals) {
    if(!Number.isSafeInteger(x)||Math.abs(x)>nv)throw Error('DIMACS literal out of range');
    if(!x){clauses.push([...new Set(cur)]);cur=[];}else cur.push(x);
  }
  if(cur.length||clauses.length!==nc)throw Error('invalid DIMACS clause count/terminator');
  return {nv,clauses};
}

export function prepare({nv,clauses},cert) {
  if(!Array.isArray(cert?.flats)||!cert.flats.length)throw Error('expected nonempty flats array');
  const active=new Set(clauses.flat().map(Math.abs));
  for(const f of cert.flats) {
    if(!Number.isInteger(f.clause)||f.clause<1||f.clause>clauses.length||!Array.isArray(f.rows))throw Error('invalid flat or clause index');
    for(const r of f.rows) {
      if(!Array.isArray(r?.vars)||![0,1].includes(r.rhs))throw Error('invalid affine row');
      for(const i of r.vars) {
        if(!Number.isInteger(i)||i<1||i>nv)throw Error('affine variable out of range');
        active.add(i);
      }
    }
  }
  const variables=[...active].sort((a,b)=>a-b), n=variables.length;
  const index=new Map(variables.map((v,i)=>[v,i+1]));
  const mask=v=>bit(index.get(Math.abs(v)));
  const flats=[];
  for(const f of cert.flats) {
    const stages=flat(f.rows.map(r=>r.vars.reduce((m,v)=>m^mask(v),BigInt(r.rhs))),n);
    if(!stages)continue;
    const leaf=stages[n].masks, span=echelon(leaf), d=clauses[f.clause-1];
    const weak=d.map(l=>{
      const goal=mask(l)|(l<0?1n:0n);
      const witness=solve(span,goal);
      if(witness===null)throw Error('flat does not falsify its linked clause');
      return {goal,witness,l};
    });
    flats.push({stages,leaf,weak});
  }
  if(!flats.length)throw Error('no nonempty flats');
  const pairs=[];
  for(let i=0;i<flats.length;i++)for(let j=0;j<i;j++){
    const rows=[...flats[i].leaf,...flats[j].leaf];
    const witness=solve(echelon(rows),1n);
    if(witness===null)throw Error('affine flats overlap');
    pairs.push({i,j,rows,witness});
  }
  if(flats.reduce((v,f)=>v+bit(f.stages[0].shift),0n)!==bit(n))throw Error('volume does not cover the cube');
  return {variables,n,flats,pairs,width:n+Math.ceil(Math.log2(flats.length+1))+2};
}

// Mask bit zero is the constant, high bits are variable coefficients.
export function affine(g,p,mask) {
  let v=typeof g.t==='number'?-g.t:g.t.map(x=>-x);
  for(let i=0;i<p.length;i++)if(mask&bit(i+1)) v=g.xor(v,p[i]);
  if(!(mask&1n))v=typeof v==='number'?-v:v.map(x=>-x);
  return v;
}
export function truthMask(g,p,mask) { return affine(g,p,mask); }
export function xorRelation(b,p,a,c) {
  // Work with violation bits (not equation-satisfaction bits).
  const x=(g,m)=>-affine(b,g,m);
  let left=-b.t,right=-b.t,result=-b.t;
  for(let i=0;i<p.length;i++) {
    const m=bit(i+1), h=p[i];
    const L=a&m?b.xor(left,h):left, R=c&m?b.xor(right,h):right;
    const T=(a^c)&m?b.xor(result,h):result;
    b.eq(b.xor(L,R),T,[],[left,right,h]);
    [left,right,result]=[L,R,T];
  }
  const wanted=x(p,a^c);
  b.eq(b.xor(x(p,a),x(p,c)),wanted,[],[left,right]);
  return wanted;
}
export function inferCombination(b,p,rows,witness,guards) {
  let acc=0n, v=-b.t;
  for(let i=0;i<rows.length;i++)if(witness&bit(i)) {
    const next=xorRelation(b,p,acc,rows[i]), term=-affine(b,p,rows[i]);
    b.rup([...guards.map(x=>-x),-term]);
    b.rup([...guards.map(x=>-x),-next]);
    v=next;acc^=rows[i];
  }
  return v;
}
