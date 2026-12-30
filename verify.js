// Self-contained JavaScript, ES2020. Integer checks only. No imports or network.
// Each row reports r, L, R, h, s, comparisons, Q, C(r), C(r+96).
"use strict";
// The plain text block below also appears verbatim in main.tex.
// The first line of each record contains r, h, U, V. A dash denotes an empty word.
const records = `
31 16 1a0c6986a8d09a26 -
4f26a29cf4042102ec9852ee8f6aa2183cc4e946ec141226
cfaeaa1c7c0ca18ae418dae60fe2aa98b4cc69cee4949a2e

32 16 492a0a3aa925972e -
84f4e7e75d2c42762d699ba6c0782fa3d9ec8672eda59fe6
0cfc676f55acca7eade193264870af2bd16c0e7a6d2d9766

63 32 de4c650e601c52a20ba2e298f804 0d2a
e54aa05c9ae2cb66621c384c258628d05aaa0baa6210f88c
ed4220dc1262cbeee21c3844a586a0505a2203226a18f084

64 32 49aa4e72e9a153a28c7 84a76a16d53ea
ca3af116402b22d251f6e4430afe75de84a76a965d3e2847
423af11e482b22da51fe64c30a7efdde0427e296d5b620cf

95 0 d07f -
204851b85978ccaa5354bb726004d57095f48ceed71c7776
a0c05938d1704c225bd4337ae08cddf01dfc0c66df9cff7e

96 0 519f -
9ce27c7466f81e02d67a0ad290aab8f026bc1a4212fec216
9462f47ce67016825e728a5a982a30f8a63412c29af6429e
`;
const data = records.trim().split(/\r?\n\r?\n/).map(record => {
  const [r,h,head,v,b,c,...extra] = record.split(/\s+/);
  if(extra.length || b.length !== 48 || c.length !== 48) throw Error("bad record");
  return {r:Number(r),h:Number(h),head,tail:v==="-" ? "" : v,block:b+c};
});
function valid(table) {
  if (!Array.isArray(table) || table.length !== 6) return false;
  return [31,32,63,64,95,96].every((r,i) => {
    const d = table[i];
    return !!d && d.r === r && Number.isSafeInteger(d.h) && d.h >= 0 && d.h <= r+1
      && [d.head,d.block,d.tail].every(w => typeof w === "string" && !/[^0-9a-f]/.test(w))
      && d.block.length === 96 && d.head.length+d.tail.length <= r;
  });
}

function verify(data) {
  if (!valid(data)) throw Error("bad input");
  const p = 96;
  function check(ok) { if (!ok) throw Error("certificate failed"); }
  const seq = (n, f) => Array.from({length:n}, (_, j) => f(j));
  const decode = s => Array.from(s, c => parseInt(c, 16));
  const next = a => seq(a.length-1, j => (a[j]+a[j+1]) % 16);
  const zeros = () => Array(16).fill(0);

  function triangle(a) {
    const n = a.length, counts = zeros();
    while (a.length) {
      for (const x of a) counts[x]++;
      a = next(a);
    }
    check(counts.every(x => 32*x === n*(n+1)));
    return counts[0];
  }

  check(data.map(v => v.r).join(",") === "31,32,63,64,95,96");
  return data.map(({r,h,head,block,tail}) => {
    check(/^[0-9a-f]+$/.test(head+block+tail));
    const U = decode(head), B = decode(block), V = decode(tail);
    const L = U.length, R = V.length, s = r-L-R;
    check(B.length === p && s >= 0 && s+1 >= h);
    check(Number.isInteger(h) && h >= 0);
    const Z = j => B[((j % p)+p) % p];
    const X = j => j<L ? U[j] : Z(j-L);
    const Y = j => j<R ? V[R-1-j] : Z(s-1-(j-R));
    const q = zeros();
    let comparisons = 0;
    for (const [F,b] of [[X,L],[Y,R],[Z,0]]) {
      const width = b+p;
      let a = seq(width+h+p,F);
      for (let i=0; i<h; i++) a = next(a);
      const saved = a.slice(0,width);
      for (let i=0; i<p; i++) {
        if (F===Z) for (let j=0; j<p; j++) q[a[j]]++;
        a = next(a);
      }
      check(a.length===width && a.every((z,j) => z===saved[j]));
      comparisons += width;
    }
    check(q.every(x => x===576));
    const count = n => triangle(U.concat(seq(n-L-R,Z),V));
    return [r,L,R,h,s,comparisons,q[0],count(r),count(r+p)];
  });
}

function verifyBinomial(table) {
  if (!valid(table)) throw Error("bad input");
  const p = 96, comb = [];
  // Exact binomial coefficients are computed over the integers before reduction.
  for(let i=0;i<=193;i++) {
    let b=1n, a=[];
    for(let s=0;s<=i;s++) {
      a.push(Number(b%16n));
      b = b * BigInt(i-s) / BigInt(s+1);
    }
    comb.push(a);
  }
  const term=(X,i,j)=>{
    let z=0; for(let s=0;s<=i;s++) z+=comb[i][s]*X(j+s);
    return z%16;
  };
  const assert=(test,detail)=>{if(!test)throw Error(detail)};
  const decode=s=>Array.from(s,x=>"0123456789abcdef".indexOf(x));
  const seq=table.map(d=>d.r);
  assert(seq.join(",")==="31,32,63,64,95,96","residue representatives");
  const log=[];
  for(const {r,h,head,block,tail} of table) {
    const A=decode(head),B=decode(block),C=decode(tail);
    const L=A.length,R=C.length,m=r-L-R;
    assert(![...A,...B,...C].includes(-1)&&B.length===p,"bad word");
    assert(Number.isInteger(h)&&h>=0&&m>=0&&m>=h-1,"bad dimensions");
    const V=j=>B[((j%p)+p)%p];
    const X=j=>j<L?A[j]:V(j-L);
    const Y=j=>j<R?C[R-1-j]:V(m-1-(j-R));
    let checked=0;
    for(const [row,k] of [[X,L],[Y,R],[V,0]]) {
      for(let j=0;j<k+p;j++) {
        assert(term(row,h+p,j)===term(row,h,j),"period "+r+" "+j);
        checked++;
      }
    }
    const q=Array(16).fill(0);
    for(let i=h;i<h+p;i++)for(let j=0;j<p;j++)q[term(V,i,j)]++;
    assert(q.every(z=>z===576),"square "+r);
    const result=[];
    for(const n of [r,r+p]) {
      const counts=Array(16).fill(0);
      const row=j=>j>=n-R?C[j-(n-R)]:X(j);
      for(let i=0;i<n;i++)for(let j=0;j<n-i;j++){
        const k=n-1-i-j;
        const value=term(row,i,j);
        assert(value===(term(X,i,j)+term(Y,i,k)-term(V,i,j-L)+16)%16,"decomposition");
        counts[value]++;
      }
      assert(counts.every(z=>z*32===n*(n+1)),"triangle "+n);
      result.push(counts[0]);
    }
    log.push([r,L,R,h,m,checked,q[0],...result]);
  }
  return log;
}

const viaAddition = verify(data);
const viaBinomial = verifyBinomial(data);
if (JSON.stringify(viaAddition) !== JSON.stringify(viaBinomial)) {
  throw Error("independent checks disagree");
}
// Compare the lower-modulus words with the printed historical patterns.
// Comparing a full middle period and the fixed ends suffices.
function checkReductions(table) {
  for (const {r,head,tail,block} of table) for (let t=0; t<=1; ++t) {
    const n=r+96*t;
    const row=head+block.repeat(2).slice(0,n-head.length-tail.length)+tail;
    const project=m=>Array.from(row,x=>parseInt(x,16)%m).join("");
    if (r<=64) {
      const prior = r%2 ? "1200210"+"220101222032222103000210".repeat(8)
                         : "01220232"+"212113220030232311200232".repeat(8);
      if(project(4)!==prior.slice(0,n)) throw Error("mod 4, r="+r);
    } else {
      const prior = r===95 ? "111000001110".repeat(7+8*t)+"11100001101"
                            : "010100010100".repeat(7+8*t)+"010100011111";
      if([...project(2)].reverse().join("")!==prior) throw Error("mod 2, r="+r);
    }
  }
}
checkReductions(data);
console.log(JSON.stringify(viaAddition));
console.log("PASS");
