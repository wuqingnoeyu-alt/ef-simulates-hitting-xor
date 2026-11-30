export function examples() {
  const parity=x=>{let p=0;while(x){p^=1;x&=x-1;}return p;};
  const row=(mask,rhs,n)=>({vars:Array.from({length:n},(_,j)=>j+1).filter(x=>mask&(1<<(x-1))),rhs});
  const flat=(rows,clause)=>({rows,clause});
  const out=[];
  const make=(name,n,clauses,flats,nontrivial=false)=>({name,cnf:'p cnf '+n+' '+clauses.length+'\n'+clauses.map(c=>[...c,0].join(' ')).join('\n')+'\n',cert:{flats},nontrivial});
  out.push(make('zero-vars',0,[[]],[flat([],1),flat([{vars:[],rhs:1}],1)]));
  out.push(make('one-split',1,[[1],[-1]],[flat([row(1,0,1)],1),flat([row(1,1,1)],2)]));
  // Three differently split quarters and one unsplit quarter. The same
  // level has both rank-drop and no-rank-drop cases and unequal volumes.
  const mixed=[];
  for (const [x,y,mask] of [[0,0,12],[0,1,4],[1,0,8],[1,1,0]]) {
    const clause=1+2*x+y;
    for (const rhs of mask ? [0,1] : [0]) {
      const rs=[row(1,x,4),row(2,y,4)];
      if(mask)rs.push(row(mask,rhs,4));
      mixed.push(flat(rs,clause));
    }
  }
  out.push(make('four-mixed-pivot-weights',4,[[1,2],[1,-2],[-1,2],[-1,-2]],mixed,true));
  const matching=[[0,1],[2,4],[3,6],[5,7]];
  function lines(n,dense=false,refine=0) {
    const clauses=[],flats=[];
    for(const [x,y] of matching){
      const dir=x^y, masks=Array.from({length:7},(_,i)=>i+1).filter(v=>!parity(v&dir));
      const base=masks.map(v=>row(v,parity(v&x),n));
      const fixed=Array.from({length:3},(_,i)=>i).filter(i=>!(dir&(1<<i))).map(i=>(x&(1<<i)?-1:1)*(i+1));
      const k=x===0?refine:Math.min(1,n-3);
      // Split a single surviving prefix rather than enumerating 2^k refinements.
      const cuts=Array.from({length:k},(_,j)=>[...Array(j).fill(0),1]);
      cuts.push(Array(k).fill(0));
      for(const cut of cuts){
        const rs=[...base],c=[...fixed];
        for(let j=0;j<cut.length;j++){const rhs=cut[j]; rs.push({vars:[j+4],rhs}); c.push((rhs?-1:1)*(j+4));}
        if(dense) {
          const [a,b]=rs;
          rs.push({vars:[...a.vars,...b.vars],rhs:a.rhs^b.rhs},{vars:[],rhs:0},{...a,vars:[...a.vars,1,1]});
          if(n>k+3) rs.push({vars:[n,n],rhs:0});
        }
        clauses.push(c);flats.push(flat(rs,clauses.length));
      }
    }
    return {clauses,flats};
  }
  for(const [name,n,dense,refine] of [
    ['f2-3-non-parity-tree',3,false,0],
    ['f2-3-redundant',3,true,0],
    ['four-high-codim',4,false,1],
    ['four-dense',4,true,1],
    ['five-high-codim',5,false,2],
    ['five-dense',5,true,2],
    ['six-high-codim',6,false,3],
    ['six-dense',6,true,3],
    ['eight-high-codim',8,false,4],
    ['eight-dense',8,true,4]
  ]) {
    const {clauses,flats}=lines(n,dense,refine);
    if(n===8)clauses.push([8,-8]); // extra tautological clause, not a witness
    out.push(make(name,n,clauses,flats,n>=4));
  }
  const {clauses,flats}=lines(4,true,1);
  clauses.push([1,-1]);
  flats.push(flat([{vars:[1],rhs:0},{vars:[1],rhs:1}],clauses.length));
  out.push(make('irrelevant-tautology-and-empty',4,clauses,flats,true));
  return out;
}
