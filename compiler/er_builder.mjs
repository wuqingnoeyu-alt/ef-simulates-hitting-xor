export class ER {
  constructor(variables, initial, check = false) {
    this.last = variables; this.original = initial;
    this.lines = []; this.gates = new Map(); this.seen = new Set();
    this.check = check ? new RupCheck(initial) : null;
    this.t = ++this.last;
    this.definition([this.t]);
  }
  definition(lits) {
    this.lines.push(lits); this.check?.add(lits);
    this.seen.add(this.normalize(lits).join(','));
  }
  and(x,y) {
    if (x===y || y===this.t) return x;
    if (x===this.t) return y;
    if (x===-y || x===-this.t || y===-this.t) return -this.t;
    if (x>y) [x,y]=[y,x];
    const key=x+','+y;
    if (this.gates.has(key)) return this.gates.get(key);
    const v=++this.last; this.gates.set(key,v);
    this.definition([v,-x,-y]); this.definition([-v,x]); this.definition([-v,y]);
    return v;
  }
  or(x,y) { return -this.and(-x,-y); }
  xor(x,y) { return this.or(this.and(x,-y),this.and(-x,y)); }
  all(lits) { return lits.reduce((a,b)=>this.and(a,b),this.t); }
  any(lits) { return lits.reduce((a,b)=>this.or(a,b),-this.t); }
  normalize(lits) {
    const a=[...new Set(lits)];
    return a.some(x=>a.includes(-x))?null:a.sort((x,y)=>x-y);
  }
  rup(lits) {
    const clause=this.normalize(lits);
    if (!clause) return;
    const key=clause.join(',');
    if (this.seen.has(key)) return;
    if (this.check && !this.check.rup(clause)) throw Error('not RUP at line '+(this.lines.length+1)+': '+clause.join(' '));
    this.lines.push(clause); this.seen.add(key); this.check?.add(clause);
  }
  // Truth-table derivation on an explicit, bounded cut; no general SAT search.
  prove(goal, guards=[], cut=[]) {
    const base=[...goal,...guards.map(l=>-l)];
    const vars=[...new Set(cut.map(Math.abs))].filter(v=>v!==this.t&&!base.includes(v)&&!base.includes(-v));
    if (vars.length>8) throw Error('local proof exceeded fixed cut');
    const go=(i, tail)=>{
      if (i<vars.length) { go(i+1,[...tail,vars[i]]); go(i+1,[...tail,-vars[i]]); }
      this.rup([...base,...tail]);
    };
    go(0,[]);
  }
  eq(x,y,guards=[],cut=[]) {
    if (x===y) return;
    this.prove([-x,y],guards,cut); this.prove([x,-y],guards,cut);
  }
  eqWord(x,y,guards=[],cut=[]) {
    if (x.length!==y.length) throw Error('word width mismatch');
    for(let i=0;i<x.length;i++) this.eq(x[i],y[i],guards,cut);
  }
  twin(guards=[]) {
    const b=this;
    return {
      t:[b.t,b.t],
      and([a,c],[d,e]) {
        const x=b.and(a,d), y=b.and(c,e);
        b.eq(x,y,guards,[a,d]);
        return [x,y];
      },
      or(a,c) { return this.and(a.map(x=>-x),c.map(x=>-x)).map(x=>-x); },
      xor(a,c) { return this.or(this.and(a,c.map(x=>-x)),this.and(a.map(x=>-x),c)); },
      all(lits) {return lits.reduce((a,c)=>this.and(a,c),this.t);}
    };
  }
  write() { return this.lines.map(c=>c.length?c.join(' ')+' 0':'0').join('\n')+'\n'; }
}

// Small diagnostic checker. Production proof validation is independent.
class RupCheck {
  constructor(initial) { this.index=new Map(); this.units=[]; this.empty=false; for(const c of initial)this.add(c); }
  add(c) {
    if (!c.length) this.empty=true;
    if (c.length===1) this.units.push(c[0]);
    for(const x of new Set(c)) {
      if (!this.index.has(x)) this.index.set(x,[]);
      this.index.get(x).push(c);
    }
  }
  rup(goal) {
    if (this.empty) return true;
    const seen=new Set(), queue=[];
    const set=x=>{if(seen.has(-x))return false;if(!seen.has(x)){seen.add(x);queue.push(x);}return true;};
    for(const x of [...goal.map(x=>-x),...this.units]) if(!set(x))return true;
    for(let i=0;i<queue.length;i++) {
      for(const c of this.index.get(-queue[i])??[]) {
        let u=0,done=false;
        for(const x of c) {
          if(seen.has(x)){done=true;break;}
          if(!seen.has(-x)){if(u&&u!==x){done=true;break;}u=x;}
        }
        if(!done&&(!u||!set(u)))return true;
      }
    }
    return false;
  }
}
export const neg=x=>typeof x==='number'?-x:x.map(y=>-y);
export function addBit(g,a,b,c) {
  const axb=g.xor(a,b);
  return [g.xor(axb,c),g.or(g.and(a,b),g.and(axb,c))];
}
export function addWord(g,a,b) {
  let carry=neg(g.t);
  return a.map((x,i)=>{const pair=addBit(g,x,b[i],carry); carry=pair[1]; return pair[0];});
}
export const constant=(g,width,v)=>Array.from({length:width},(_,i)=>v&(1n<<BigInt(i))?g.t:neg(g.t));
