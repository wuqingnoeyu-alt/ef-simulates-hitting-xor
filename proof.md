# An explicit Extended Frege simulation of affine hitting refutations

Research note for review. The proof below gives a uniform mathematical construction. The repository includes a clausal proof emitter and independent replay on finite fixtures. Lean v0.3 formalizes the Extended Resolution simulation and the encoded-size bound in the checkpoint below; it does not formalize Extended Frege or a verified runtime bound. See [FORMALIZATION.md](FORMALIZATION.md).

**Theorem.** Given a CNF and a valid Hitting(⊕) refutation in the sense of Filmus, Hirsch, Riazanov, Smal and Vinyals, one can construct an Extended Frege refutation in deterministic polynomial time. The construction uses no polynomial identity testing. Consequently Extended Resolution also p-simulates Hitting(⊕) on CNF refutations, by the standard EF–ER translation.

## 1. Input and what must be proved

Let the input variables be $x_1,\dots,x_n$, with distinct variables renumbered consecutively, including any used by the certificate. Write the falsifying set of the $i$th affine clause as a flat $A_i=\{x:M_i x=b_i\}$ over $\mathbb F_2$. An input clause $D_i$ is falsified everywhere on $A_i$. The flats are pairwise disjoint and cover the cube. All matrices and clauses have explicit encodings. The polynomial bound is in the total encoding length $L$ of the CNF and certificate.

The compiler discards inconsistent systems. At least one flat remains even for $n=0$. It uses Gaussian elimination to compute ranks, bases, pairwise inconsistency witnesses for the combined systems, and row combinations implying the equations that falsify the literals of $D_i$. For the literal-inclusion version of the definition, the last witnesses are immediate. Allowing semantic weakening gives a polynomially interconvertible encoding: append the implied literal equations to the affine system, without changing its solution set. Any such implied equation is a row combination, since the system is consistent. The compiler need not justify Gaussian elimination inside EF; below it emits propositional derivations from concrete identities. For totality on arbitrary input, it can reject failing rank, pairwise, weakening, or volume checks, and emit no claimed refutation.

A nonempty flat cannot falsify a tautological input clause: a clause containing both a literal and its negation would require incompatible coordinate values under the weakening check. Inconsistent flats may be discarded and tautological source clauses can be omitted from the emitted DIMACS without affecting satisfiability.

The point is to *derive symbolically* that at least one flat contains the free assignment $x$, with polynomial-size propositional reasoning. Checking the volume sum outside EF, or simply stating the semantic soundness of the cover, is not that derivation.

## 2. Local prefix counts

For a prefix $p$ of length $j$, let $B_{i,j}$ be the remaining-column matrix, $r_{i,j}$ its rank, and $U_{i,j}$ a basis of its left kernel, a subspace of the **row-index** space. Let
$$
K_{i,j}(p)=\bigwedge_{u\in U_{i,j}}[u\cdot(b_i+M_{i,\le j}p)=0],
\qquad C_{i,j}(p)=2^{n-j-r_{i,j}}K_{i,j}(p).
$$
Empty conjunctions are true. By linear algebra these are the consistency bit and the number of extensions in $A_i$. Encode each consistency bit using XOR and AND gates. A count is this single bit in a fixed position, padded with zeros. Put $S_j(p)=\sum_i C_{i,j}(p)$ and $H_j=2^{n-j}$. Use unsigned words of width $W=n+\lceil\log_2(m+1)\rceil+2$, for $m$ remaining flats. In particular the exact count sums and their paired child sums fit. In the EF proof, equalities of sums may be established **modulo** $2^W$; only the bounded-pair inequalities in §3 need explicit unsigned no-wrap reasoning.

Choose nested bases as columns are removed. If the removed column is $a$ and the rank does not drop, the old basis still spans the kernel. Every old test is identical at $p0$ and $p1$, since $u\cdot a=0$. The child coefficient is half the parent coefficient. If the rank drops by one, extend the old basis by any $u$ in the new kernel with $u\cdot a=1$. Its class modulo the old kernel is unique; the vector need not be unique. The new parity test is complementary at $p0,p1$, while all old tests are unchanged. Exactly one child is consistent if the parent is, and neither is if the parent is not. The child coefficient then equals the parent coefficient. In either case,
$$
C_{i,j}(p)=C_{i,j+1}(p0)+C_{i,j+1}(p1).
\tag{1}
$$
For the proof lines, expand each fixed mask into one affine XOR of the prefix bits. Use the active support of the mask, sorted by variable index, with the constant XOR last. An old basis row has coefficient zero for the removed suffix column and reuses the same test gate on both child prefixes. For a newly added row the child coordinate is the final active variable, and plugging 0 and 1 gives complementary tests. Use propositional gate identities and the two cases for the consistency bit (and in the rank-drop case for the new test). The word identity then has only constant many nonconstant bits, with a carry in the identical-halves case. Repeated modular associativity and commutativity regroup the terms of (1), giving
$$
S_j(p)=S_{j+1}(p0)+S_{j+1}(p1) \pmod{2^W}.
\tag{2}
$$

At $j=n$, the suffix matrix has no columns, so the kernel is the whole row-index space. Every coordinate vector is a combination of the chosen basis vectors; conversely each basis vector is a combination of coordinate vectors. Therefore $K_{i,n}(x)$ is propositionally equivalent to the original system of equations. To emit the needed implications, combine the corresponding parity tests by XOR and normalize to a canonical ordered list of variables and one constant. Each normalization can use adjacent swaps, reassociation, and cancellation on the expanded lists of polynomial length; there is no need for a linear-time reorder bound. The same operations, on the polynomial-length lists specified by the pairwise witnesses, derive $\neg(K_{i,n}\land K_{k,n})$ for each $i\ne k$, since the jointly assumed equations would imply $0=1$.

To derive $S_n\le1$, keep the running disjunction $O_i=K_{1,n}\lor\cdots\lor K_{i,n}$ next to the running word sum. The pairwise clauses yield $\neg(O_{i-1}\land K_{i,n})$ by distribution, which can be derived one disjunct at a time. If the preceding sum equals the zero-padded bit $O_{i-1}$, its sum with $K_{i,n}$ is the padded bit $O_i$; the two input bits are never both 1. This yields both $S_n\le1$ and $S_n=1\to O_m$.

## 3. The EF proof generator at the circuit seam

Work with a fixed Frege calculus and fresh extension variables for circuit gates. A fixed finite truth-table consequence on a bounded number of variables has a fixed Frege derivation. Instantiating those derivations with extension literals, and referring to earlier derived lines, is the only constant-size step used below.

**Word-template lemma.** A constant number of ripple-carry additions, unsigned comparisons and word equalities on $W$-bit words admits a uniform polynomial-size EF proof of any valid implication between their output flags, provided the circuit combines these operations columnwise with a fixed wiring pattern. Overflow flags may be included. Word-level selectors can be proved separately under their Boolean selection bit.

*Proof.* Read all input words one bit-column at a time, least significant first. The state records one carry bit per binary adder, whether each equality has failed, and the three-valued comparison result for each comparator. At a column where two bits differ, comparison is overwritten with the comparison of those bits; otherwise it is unchanged. Each adder outputs its sum bit and next carry; downstream adders can consume those output bits in the same column in topological order. This is a fixed finite-state machine, not a single machine whose state grows with word width. Include any fixed number of propagated Boolean flags if needed. Compute reachable state sets from the all-initial state by enumerating all bit patterns of one input column. For constant words one can instead fix that column's input bits. In the circuit encoding, each membership assertion is a disjunction of a bounded number of conjunctions of state-bit literals. From the previous membership and the constant-width gate definitions for the column, derive the new membership using a fixed truth-table derivation. Repeat for $W$ columns. The reachable terminal states satisfy the implication, so one last bounded truth-table derivation proves it. Gates and proof lines use polynomial total encoding length, including variable names. Word-level MUX uses one elementary implication per bit, under the selected Boolean value. This also proves congruence for substituted words by a topological pass over the target circuit. ∎

For clarity, the only nontrivial order templates needed are these. Write $a\boxplus b$ for modular addition, and assume that the final carry of $h+h$ is zero. Then
$$
\begin{aligned}
a\le h,\ b\le h&\ \Longrightarrow\ a\boxplus b\le h\boxplus h,\\
a\le h,\ b\le h,\ a\boxplus b=h\boxplus h&\ \Longrightarrow\ a=b=h.
\end{aligned}
$$
Their word-level validity follows because both sums are exact under these premises: the two inputs are unsigned and at most h, so their integer sum is at most h+h, which is below the word modulus. A strict deficit in either input makes the sum strictly smaller. The lemma yields short *propositional proofs* of these implications, not passes on a list of test vectors. Equality transitivity, modular associativity and commutativity, and zero insertion are also fixed-arity word templates. This handles cancellation and reassociation without a large arithmetic axiom or a SAT oracle.

## 4. Excluding overfull prefixes without expanding a tree

Fix a depth $j$ and a circuit tuple $p$ of that length. Start with $q_j=p$. At every later depth $t<n$, compute both child sums at $q_t0,q_t1$ and extend $q_t$ by the bit
$$
z_t =
\begin{cases}
0&\text{if }S_{t+1}(q_t0)>H_{t+1},\\
1&\text{otherwise.}
\end{cases}
\qquad q_{t+1}=(q_t,z_t).
$$
If $S_t(q_t)>H_t$, at least one child is overfull: otherwise the first order template and (2) give $S_t(q_t)\le H_t$. Here $H_{t+1}+H_{t+1}=H_t$ fits exactly. By the selection rule the chosen child is overfull. In EF the two cases for $z_t$ identify the chosen child sum with $S_{t+1}(q_{t+1})$ by gate congruence, so this follows as a short implication at each depth. Equivalently, make a word whose bits are two-to-one multiplexers of the corresponding child bits, with selector z. Under each selector value, every bit of that word agrees with the corresponding fixed child bit, as does the circuit on the symbolic prefix with z appended. Gate congruence thus gives equality to the MUX word with no expansion into two recursive paths.

Chain these implications, keeping the one initial premise $S_j(p)>H_j$ as the antecedent. At depth $n$ the implication contradicts the leaf bound $S_n\le1$ instantiated at the selected tuple $q_n$. Hence $S_j(p)\le H_j$. For $j=n$ the leaf proof alone suffices. This uses only one shared tuple at each depth. To instantiate an earlier circuit derivation on new wires, replay its gate definitions in order with fresh names and the new input wires, and instantiate its Frege steps by that renaming. This preserves freshness and costs its circuit/proof size; it never expands a wire's defining function as a tree. The argument does not use an EF induction axiom or a semantic inference rule.

## 5. Saturation along the original assignment

At the root each flat is nonempty and $S_0()=\sum_i 2^{n-r_{i,0}}=2^n=H_0$. These are constant circuits: evaluate their gates, and derive their output literal values from the gate definitions. Starting at the root and following the bits of the original symbolic $x$, derive saturation of the next prefix. At each step apply §4 to both children of the current prefix, use (2) and the second order template to infer both are saturated, and select according to the next bit of $x$. At the leaf, $S_n(x)=1$ implies $O_m(x)$. The row witnesses also give $K_{i,n}(x)\to\neg D_i(x)$; using the input clause $D_i$, derive $\neg K_{i,n}(x)$. This contradicts the derived disjunction of the $K_{i,n}$. For $n=0$ there are no descent or saturation steps, and the constant/leaf argument applies directly.

## 6. Uniformity, size and relation to prior work

All indices, bases and witnesses are computed by polynomial-time linear algebra on explicit matrices. The proof generator emits polynomially many operations per prefix tuple: at most the input's number of rows and columns for the local masks, a polynomial-length expanded XOR list for each row identity, polynomially many swaps/cancellations, and polynomially many $W$-bit templates for regrouping sums and handling $O(m^2)$ leaf witnesses. More explicitly, each expanded parity identity has at most $O(L^2)$ monomials before cancellation and takes at most quadratic many local swaps and reassociations. Each descent has at most $n$ local recurrence/circuit instances and one leaf proof. Saturation uses at most $2n$ such descents. No loop enumerates all prefixes or all full assignments; sparse variable labels are renumbered before any loop in $n$. This bounds the time and encoded proof length by a fixed polynomial in $L$. Standard EF–ER p-equivalence then gives ER refutations. The accompanying emitter implements the construction in a clausal extension-and-RUP presentation (see SPEC.md); it does not use a general-purpose EF-to-ER compiler.

[Filmus et al., *Proving Unsatisfiability with Hitting Formulas*, full version §1.2 and Definition 2.11](https://eccc.weizmann.ac.il/report/2023/016/) ([arXiv:2302.06241v2](https://arxiv.org/abs/2302.06241v2)) give a noncommutative-PIT route for ordinary Hitting and explicitly leave EF simulation of the affine variant open there. [Chede, Chew and Shukla, *Circuits, Proofs and Propositional Model Counting*, Definition 15 and Lemma 17](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.18) already use local prefix recurrences to verify a running count in CLIP. We do not claim the recurrence or bounded-width arithmetic as novel. The construction here is the combination of explicit affine rank/consistency proofs with a shared, adaptive descent and saturation, producing a propositional refutation rather than a certificate for the running count. Priority beyond this comparison is not asserted. For the standard p-equivalence of Extended Frege and Extended Resolution, see Robert A. Reckhow, *On the Lengths of Proofs in the Propositional Calculus*, PhD thesis, University of Toronto, 1976; [Stephen A. Cook and Robert A. Reckhow, *The Relative Efficiency of Propositional Proof Systems*, Journal of Symbolic Logic 44 (1979), 36–50](https://doi.org/10.2307/2273702); or [Jan Krajíček, *Proof Complexity*, Cambridge University Press, 2019](https://doi.org/10.1017/9781108242066).

This is a translation **given** a certificate. It does not find short proofs for arbitrary unsatisfiable CNFs, yield a SAT algorithm, or imply a result about P versus NP.

### Lean v0.3 checkpoint

Lean v0.3 now checks the full size statement. [`ER.affineSparsePolynomialRefutation`](lean/HittingXor/SparsePolynomial.lean) produces a typed Extended Resolution derivation, constructs its compact bitstream, decodes and replays that stream to the exact final clause arena, and bounds the total with the binary dictionary and arena header by `2^84 · L^23`, where `L` is the sparse original input bit length. The kernel also proves that the inverse naming recovers the original CNF and assigns extensions distinct raw identifiers. See [FORMALIZATION.md](FORMALIZATION.md) for the precise scope. The formalization does not include Extended Frege or a verified runtime bound. The separate JavaScript DRAT emitter remains independently regression-tested, not a program extracted from Lean.
