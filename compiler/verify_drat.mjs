import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {performance} from 'node:perf_hooks';
import {compile} from './hitting_to_drat.mjs';
import {examples} from './benchmarks.mjs';

const args=process.argv.slice(2), localOnly=args.includes('--local');
const dratCheck=process.env.DRAT_TRIM??'drat-trim';
const cake=process.env.CAKE_LPR??'cake_lpr';
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'hitting-xor-'));
const put=(n,s)=>{const p=path.join(dir,n);fs.writeFileSync(p,s);return p;};
const run=(bin,vals)=>{
  const t=performance.now();
  const r=spawnSync(bin,vals,{encoding:'utf8',timeout:240000,maxBuffer:4*1024*1024});
  if(r.error)throw r.error;
  return {status:r.status,log:r.stdout+'\n'+r.stderr,ms:Math.round(performance.now()-t)};
};
const accepted=r=>r.status===0&&/^s VERIFIED(?: UNSAT)?\s*$/m.test(r.log);
const trivial=r=>r.status===1&&/^c trivial UNSAT\s*$/m.test(r.log)&&/^s VERIFIED\s*$/m.test(r.log);
const dratOK=r=>accepted(r)||trivial(r);
function elaborate(cp,dp,lp) {
  const r=run(dratCheck,[cp,dp,'-L',lp]);
  assert.ok(dratOK(r),'DRAT-to-LRAT: '+r.log);
  if(fs.statSync(lp).size===0&&trivial(r)){
    // DRAT-trim returns early on an input empty clause without writing a trace.
    const source=fs.readFileSync(cp,'utf8').trimEnd().split('\n').slice(1);
    const i=source.indexOf('0')+1;
    assert.ok(i,'no explicit empty input clause for trivial LRAT');
    fs.writeFileSync(lp,(source.length+1)+' 0 '+i+' 0\n');
  }
  assert.ok(fs.statSync(lp).size>0,'missing LRAT proof');
  return r;
}
try{
  const summary=[];
  for(const example of examples()) {
    const {name,cnf,cert}=example;
    const t=performance.now();
    const a=compile(cnf,cert,{debug:localOnly&&!name.includes('high')&&!name.includes('dense')});
    const ms=Math.round(performance.now()-t);
    const again=compile(cnf,cert);
    assert.equal(again.drat,a.drat);
    assert.equal(again.cnf,a.cnf);
    const line={name,n:a.n,m:a.m,W:a.width,extensions:a.extensions,steps:a.steps,compileMs:ms};
    if(!localOnly) {
      const cp=put(name+'.cnf',a.cnf), dp=put(name+'.drat',a.drat), lp=path.join(dir,name+'.lrat');
      // Forward mode validates every addition, not just the backwards core.
      const forward=run(dratCheck,[cp,dp,'-f']);
      assert.ok(dratOK(forward),name+' forward DRAT: '+forward.log);
      const elaborated=elaborate(cp,dp,lp);
      const second=run(cake,['--CML_HEAP_SIZE=512','--CML_STACK_SIZE=128',cp,lp]);
      assert.ok(accepted(second),name+' CakeML LRAT: '+second.log);
      Object.assign(line,{dratMs:forward.ms,lratMs:elaborated.ms,cakeMs:second.ms});
    }
    summary.push(line); console.log(JSON.stringify(line));
  }
  const one=examples().find(s=>s.name==='one-split');
  assert.throws(()=>compile('p cnf 1 1\n1 0\n',one.cert),/clause index/);
  const overlap={flats:[{clause:1,rows:[{vars:[1],rhs:0}]},{clause:1,rows:[{vars:[1],rhs:1}]}]};
  const empty='p cnf 1 1\n0\n';
  const flip=structuredClone(overlap);flip.flats[1].rows[0].rhs=0;
  assert.throws(()=>compile(empty,flip),/overlap/);
  assert.throws(()=>compile(empty,{flats:[overlap.flats[0],overlap.flats[0]]}),/overlap/);
  assert.throws(()=>compile(empty,{flats:[overlap.flats[0]]}),/volume/);
  assert.throws(()=>compile(one.cnf,{flats:[...one.cert.flats.slice(0,1),{clause:2,rows:[{vars:[1],rhs:0}]}]}),/does not falsify/);
  assert.throws(()=>compile('p cnf 1 1\n1 -1 0\n',{flats:[{clause:1,rows:[]}]}),/does not falsify/);
  const mixed=examples().find(s=>s.name==='four-mixed-pivot-weights');
  const sameVolumeOverlap=structuredClone(mixed.cert);
  sameVolumeOverlap.flats[1]=structuredClone(sameVolumeOverlap.flats[0]);
  assert.throws(()=>compile(mixed.cnf,sameVolumeOverlap),/overlap/);
  const wrongLink=structuredClone(mixed.cert);
  wrongLink.flats[0].clause=2;
  assert.throws(()=>compile(mixed.cnf,wrongLink),/does not falsify/);
  if(!localOnly) {
    const a=compile(one.cnf,one.cert);
    const src=put('original.cnf',a.cnf), dp=put('original.drat',a.drat);
    const weak=put('satisfiable.cnf','p cnf 1 1\n1 0\n');
    const lp=path.join(dir,'original.lrat');
    elaborate(src,dp,lp);
    assert.ok(!dratOK(run(dratCheck,[weak,dp,'-f'])),'DRAT checker accepted proof against SAT input');
    assert.ok(!accepted(run(cake,['--CML_HEAP_SIZE=512','--CML_STACK_SIZE=128',weak,lp])),'CakeML accepted LRAT against SAT input');
  }
  if(process.env.BENCHMARK_JSON)fs.writeFileSync(process.env.BENCHMARK_JSON,JSON.stringify(summary,null,2)+'\n');
  console.log(summary.length+' positive, 8 input rejection checks'+(localOnly?' (local only)':', both independent checkers reject SAT mutation'));
} finally { for(const file of fs.readdirSync(dir))fs.unlinkSync(path.join(dir,file));fs.rmdirSync(dir); }
