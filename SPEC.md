# Affine Hitting certificate and proof interface

## Input

Use DIMACS CNF and UTF-8 JSON, for example a refutation of the CNF with clauses `1 0` and `-1 0`:

```json
{"flats":[
  {"clause":1,"rows":[{"vars":[1],"rhs":0}]},
  {"clause":2,"rows":[{"vars":[1],"rhs":1}]}
]}
```

Clause references are one-based, in the original input order. A row is the XOR of the positive DIMACS variable IDs in `vars`, equaling `rhs` (0 or 1). Repeated row variables cancel in pairs. The empty row with RHS 0 is redundant; RHS 1 makes that flat empty. Empty systems represent the whole cube. Empty flats are discarded; an empty CNF clause can be falsified by any flat. A tautological CNF clause cannot be falsified by a nonempty flat. The emitted DIMACS drops tautological clauses and removes repeated literals but does not import any certificate clauses; proving this subset unsatisfiable implies the original CNF is unsatisfiable.

Only active variables enter the counting circuits, in increasing order. A variable unused by both inputs is a free coordinate in all flats and multiplies all volumes by the same factor. The proof retains original DIMACS variable IDs; new variables start strictly above the original header bound (up to 10^9 on input). Invalid references, invalid rows, overlapping flats, incomplete coverage and nonweakening flats are rejected before proof output.

## Output and trust boundary

```sh
node compiler/hitting_to_drat.mjs original.cnf certificate.json out
drat-trim out.cnf out.drat -f
drat-trim out.cnf out.drat -L out.lrat
cake_lpr out.cnf out.lrat
```

The dependency-free emitter produces textual DIMACS and DRAT, with deterministic extension numbers and LF line endings; LRAT is elaborated by the separately supplied DRAT-trim. The checkers are test tools, not compiler dependencies. Files use the output prefix and are written only after the input is validated. No SAT solver, search oracle, certificate axioms, or truth-table expansion over problem variables is used.

The proof uses a fresh true variable and fresh AND definitions. For a fresh output y of a ∧ b, the three clauses are emitted in order `y -a -b`, `-y a`, `-y b` with the extension literal first. Subsequent consequences are RUP; the optional diagnostic checker tests those, and external checkers independently validate the DRAT/LRAT. Every RUP consequence has a polynomial-size resolution derivation with weakening by replaying and reversing its propagation conflict. Bounded branching inside the emitter is only on a fixed-arity cut in one local gate template, not on the original formula's assignments. Consequently the DRAT presentation does not depend on any general RAT power beyond extension definitions.

The compiler uses unsigned width W = n + ceil(log2(m+1)) + 2, where m is the number of nonempty flats. All equalities of count sums may be proved modulo 2^W. For the saturation and order comparison template, both summands are at most h and h+h has zero carry; hence the bounded pair sum cannot wrap. To select a child, the implementation transports the two circuit equalities under z=0 and z=1 separately, which is the bitwise MUX relation.

## Tests

`node compiler/verify_drat.mjs --local` exercises the fixture generator, determinism and malformed certificates without requiring the independent checkers. Run `bash compiler/verify_drat.sh` for the independent suite, with `DRAT_TRIM` and `CAKE_LPR` pointing at executables (or on PATH). Set `BENCHMARK_JSON` to write the per-case results. For lower-level instrumentation on a small instance, add `--debug-rup` to the compiler CLI.


## Lean v0.3 size encoding

The formal theorem uses an internal sparse Boolean stream, separate from the DIMACS/JSON and DRAT files above. A natural number is a unary tag for its **binary bit width**, then that many binary digits least-significant first. Every list uses a `1` marker before each element and a `0` terminator. The input contains the raw variable-arena bound, the nested CNF lists with signed literals, and nested flat/row lists with an RHS bit and the list of true coefficient positions.

The output contains the original bound and ordered live-name dictionary, the compact arena bound, and the compact proof operations. Original names are recovered by dictionary lookup; extension name `i` is mapped to `originalBound + (i - dictionary.length)`. The compact operation opcodes are `00` (weakening from a clause reference to a serialized clause), `01` (resolution from two clause references and a signed pivot), `10` (fresh AND gate), and `11` (fresh truth unit). Indices in those operations refer to compact names and the newest-first clause context, not numeric raw IDs. Lean proves round-trip replay for the packages it constructs and bounds their complete bit length. See [FORMALIZATION.md](FORMALIZATION.md).
