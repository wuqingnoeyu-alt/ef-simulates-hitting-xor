// Bounded regression and arithmetic-state checks; not an EF proof checker.
import assert from 'node:assert/strict';

const add = (a,b,c) => [(a+b+c)&1, (a+b+c)>>1];
const cmp = (a,b,c) => a === b ? c : a < b ? -1 : 1;
const uniq = states => [...new Map(states.map(s => [s.join(','),s])).values()];
function machine(name, init, step, end) {
  let states = [init], transitions = 0, width = 0;
  while (true) {
    const next = [];
    for (const state of states)
      for (let i=0; i<8; i++) {
        next.push(step(state, i&1, (i>>1)&1, i>>2));
        ++transitions;
      }
    const reached = uniq(next);
    ++width;
    for (const state of reached) assert.ok(end(state), name+' fails at width '+width+': '+state);
    const current = new Set(states.map(s => s.join(',')));
    if (reached.length === states.length && reached.every(s => current.has(s.join(',')))) {
      console.log(name+': all positive widths (reachable set stabilizes at width '+width+', '+reached.length+' states, '+transitions+' transitions)');
      break;
    }
    assert.ok(width < 64, 'state scan did not stabilize');
    states = reached;
  }
}
function order(s,a,b,h) {
  const [c1,c2,ab,hh,total] = s;
  const [sum,u] = add(a,b,c1), [cap,v] = add(h,h,c2);
  return [u,v,cmp(a,h,ab),cmp(b,h,hh),cmp(sum,cap,total)];
}
function ordered([,carry,a,b,total]) {
  return carry !== 0 || a > 0 || b > 0 || (total <= 0 && (total !== 0 || (a === 0 && b === 0)));
}
machine('bounded addition and saturation', [0,0,0,0,0], order, ordered);
assert.ok(ordered([1,1,-1,0,1]), 'overflow premise should exclude this state');
assert.ok(!ordered([0,0,-1,0,0]), 'strict deficit must exclude equality');
machine('modular associativity', [0,0,0,0,1], ([u,v,w,t,eq],a,b,c) => {
  const [ab,uu] = add(a,b,u), [bc,ww] = add(b,c,w);
  const [left,vv] = add(ab,c,v), [right,tt] = add(a,bc,t);
  return [uu,vv,ww,tt,+Boolean(eq && left === right)];
}, s => s[4] === 1);
machine('modular commutativity and zero', [0,0,0,1], ([u,v,w,eq],a,b) => {
  const [ab,uu] = add(a,b,u), [ba,vv] = add(b,a,v), [az,ww] = add(a,0,w);
  return [uu,vv,ww,+Boolean(eq && ab === ba && az === a)];
}, s => s[3] === 1);

function parity(v) { let p=0; for (; v; v &= v-1) p ^= 1; return p; }
function points(n) { return Array.from({length: 1<<n}, (_,k)=>k); }
function holds(rows,x) { return rows.every(([a,b])=>parity(a&x)===b); }
// Convert prefix bits to the low j bits of x (the variable order of this fixture).
function nested(n,rows) {
  const r=rows.length, all=(1<<n)-1, out=[];
  let basis=[], span=new Set([0]);
  for(let j=0;j<=n;j++) {
    const suffix=all^((1<<j)-1);
    for(let u=1;u<(1<<r);u++) {
      if(span.has(u)) continue;
      let mask=0;
      for(let a=0;a<r;a++) if(u&(1<<a)) mask^=rows[a][0];
      if(mask&suffix) continue;
      basis=[...basis,u];
      span=new Set([...span,...Array.from(span,v=>v^u)]);
    }
    const rank=r-basis.length;
    if(j) {
      assert.ok(rank===out[j-1].rank || rank===out[j-1].rank-1);
      if(rank<out[j-1].rank) {
        const u=basis.at(-1);
        assert.equal(parity(rows.reduce((v,[mask],i)=>v|((((mask>>(j-1))&1) && ((u>>i)&1))<<i),0)),1);
      }
    }
    out.push({rank,basis});
  }
  return out;
}
function prepare(n,rows) {
  const chain=nested(n,rows);
  const inconsistency=chain[0].basis.some(u=>rows.reduce((z,[,b],i)=>z^(b*((u>>i)&1)),0));
  return {rows,chain,inconsistency};
}
function count(n,{rows,chain},j,p) {
  const {rank,basis}=chain[j], mask=(1<<j)-1;
  let rhs=0;
  for(let a=0;a<rows.length;a++) rhs|=(rows[a][1]^parity(rows[a][0]&mask&p))<<a;
  return basis.some(u=>parity(u&rhs))?0:2**(n-j-rank);
}
let pairs=0, pointsChecked=0, badPrefixes=0, fitChecks=0;
function check(n, families, cover) {
  const prepared=families.map(rows=>prepare(n,rows));
  const xs=points(n);
  const layers=prepared.map(flat=>Array.from({length:n+1},(_,j)=>points(j).map(p=>{
    const pred=x=> (x&((1<<j)-1))===p && holds(flat.rows,x);
    const actual=xs.filter(pred).length;
    const value=count(n,flat,j,p);
    assert.equal(value,actual); ++fitChecks;
    return value;
  })));
  for(let j=0;j<n;j++) for(const p of points(j)) for(const layer of layers) {
    assert.equal(layer[j][p],layer[j+1][p]+layer[j+1][p|(1<<j)]); ++pairs;
  }
  const sum=(j,p)=>layers.reduce((s,layer)=>s+layer[j][p],0);
  for(let j=0;j<=n;j++) for(let p of points(j)) if(sum(j,p)>2**(n-j)) {
    ++badPrefixes;
    for(let t=j;t<n;t++) {
      if(sum(t+1,p)<=2**(n-t-1)) p|=1<<t;
      assert.ok(sum(t+1,p)>2**(n-t-1));
    }
    assert.ok(sum(n,p)>1);
  }
  if(cover) {
    assert.equal(sum(0,0),2**n);
    for(const x of xs) {
      for(let j=0;j<=n;j++) assert.equal(sum(j,x&((1<<j)-1)),2**(n-j));
      ++pointsChecked;
    }
  }
  for (let i=0;i<prepared.length;i++) assert.equal(prepared[i].inconsistency,layers[i][0][0]===0);
}
let seed=0x5eed2026;
function rnd(n) { seed ^= seed<<13; seed ^= seed>>>17; seed ^= seed<<5; return (seed>>>0)%n; }
check(0, [[],[[0,1]]], true);
check(1, [[],[[1,0]]], false); // overlap; descent must reach an overfull leaf
check(1, [[[1,0]]], false); // hole with no overlap
assert.equal(points(1).filter(x=>holds([[1,0]],x)).length,1);
check(1, [[[1,0]],[[1,0]]], false); // volume equals cube, but overlap and hole
let matching;
function match(rest, ps=[]) {
  if (!rest.length) {
    if (points(3).slice(1).every(mask=>ps.some(([x,y])=>parity(mask&(x^y))))) matching=ps;
    return;
  }
  for(let i=1;i<rest.length&&!matching;i++) match(rest.filter((_,k)=>k!==0&&k!==i),[...ps,[rest[0],rest[i]]]);
}
match(points(3)); assert.ok(matching);
check(3,matching.map(([x,y])=>points(3).slice(1).filter(a=>!parity(a&(x^y))).map(a=>[a,parity(a&x)])),true);
console.log('non-parity-tree partition (four lines with spanning directions): '+JSON.stringify(matching));
for(let i=0;i<180;i++) {
  const n=i%7;
  check(n,Array.from({length:1+rnd(4)},()=>Array.from({length:rnd(7)},()=>[rnd(1<<n),rnd(2)])),false);
  const leaves=[[]];
  for(let j=0;j<4;j++) {
    const at=rnd(leaves.length), rows=leaves[at], a=rnd(1<<n);
    leaves.splice(at,1,[...rows,[a,0]],[...rows,[a,1]]);
  }
  check(n,leaves,true);
}
assert.ok(badPrefixes>0);
console.log(fitChecks+' oracle-count comparisons; '+pairs+' parent-child identities; '+pointsChecked+' covered assignments; '+badPrefixes+' overfull-prefix descents');
