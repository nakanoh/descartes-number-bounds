[日本語 README](README.ja.md)

# A finite lower bound for Descartes numbers and a counting bound for squares

Lean 4.36.0 and Mathlib v4.36.0. The finite search and the counting bound are proved independently.

## Results

Let $m,w$ be odd natural numbers with $w$ composite, and let $\sigma(m)$ denote the sum of the positive divisors of $m$.
`Descartes.unique_bounded` proves that exactly one pair satisfies

$$
\sigma(m)(w+1)=2mw,\quad m\le 10^{16}
$$

The unique solution in this range is

$$
(m,w)=(9018009,22021).
$$

The proof requires no coprimality assumption on $m,w$ and imposes no upper bound on $w$.
For the known example, we also prove $m=3003^2=(3\cdot7\cdot11\cdot13)^2$,
$w=19^2\cdot61$, $\sigma(m)=18035199$, $mw=198585576189$, and all the conditions in the original formulation.

The original formulation comes from [a pinned commit of formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/DescartesNumber.lean).
`Example.lean` includes [Nat.Composite](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean) and the 3 original definitions. The attributes and linters from the upstream repository are unnecessary. `sig_eq` relates the local divisor sum to Mathlib's `ArithmeticFunction.sigma 1`.

| Lean declaration | Meaning |
|---|---|
| `Descartes.non_example_bound` | Under the broader definition, any pair other than the known pair satisfies $m>10^{16}$ |
| `DescartesNumber.descartes_non_example_factor_gt_ten_pow_twelve` | $m>10^{12}$, with the same hypotheses and conclusion as in the original formulation. This result has a dedicated computational proof |
| `DescartesNumber.descartes_non_example_factor_gt_ten_pow_sixteen` | $m>10^{16}$ under the original hypotheses |
| `DescartesNumber.descartes_number_unique_bounded` | If the product $n=mw$ in the original formulation is at most $9\cdot10^{16}$, then $n=198585576189$. This follows from $w\ge9$ |
| `Descartes.density_bound` | Counting bound with coefficient 4 using real logarithms |
| `Descartes.density_bound_three` | Improved coefficient of 3 under the same hypotheses |

The unrestricted statement `DescartesNumber.descartes_number_unique` remains open. This repository does not declare that statement.

## Counting bound

$R_2(X)$ counts the integers $a$ in the range $1\le a\le X$ for which some positive integer $w$ satisfies the equation above with $m=a^2$. The count includes even $a$, and $w$ need not be composite. $\Psi(X,Y)$ counts the integers in the same interval whose prime factors are all at most $Y$. For integers $2\le Y\le X$,

$$
R_2(X)\le \Psi(X,Y)+\frac{X}{Y}
 \left(1+\frac{3\log X}{\log(Y+1)}\right).
$$

`DensityBound.lean` also proves an integer bound that replaces $X/Y$ with $\lfloor X/(Y+1)\rfloor$ and the ratio of logarithms with its floor.
Remove one copy of a prime factor $q$ greater than $Y$ and write $a=cq$. All candidates arising from divisibility, including the case $q\mid c$, are distinct large prime factors of the product on the left of the inequality

$$
c\min\{\sigma(c^2),2c^2\}\le 2c^3
$$

Indeed, when $q\nmid c$, the known part has positive deficiency, so $\sigma(c^2)<2c^2$.
For all other $q$, the gap lemma leaves at most one odd integer as a candidate. Set $k=\lfloor\log_{Y+1} X\rfloor$. Since $c<(Y+1)^k$, the product above is less than $(Y+1)^{3k+1}$. Thus there are at most $1+3k$ candidates for each $c$. Bounding the cardinality of the union also covers the case where several choices of $q$ are possible.
`DensityLog.lean` proves the comparisons in an ordered field, and `DensityReal.lean` provides the properties of `Real.log`.

## How the proof connects to the search

| Modules | Results and methods |
|---|---|
| Base, Necessity | $d=2m-\sigma(m)>0$, $dw=\sigma(m)$, $d(w+1)=2m$. For odd solutions, $m$ is a square, $d$ is odd, $d\mid m$, $w\equiv1\pmod4$, and $w\ge9$. Every positive square, including an even square, has an odd divisor sum |
| LastPrimeLemma | For $m=MN$, $\gcd(M,N)=1$, and $N>1$, we have $D=2M-S>0$ with $S=\sigma(M)$. Both $w$ and each remaining prime exceed $S/D$. When $N=q^e$, $e\ge2$, and the divisor sum of the full number is odd, either $q\mid S$ or $S/D<q<S/D+3/2$ |
| Ratios | Defines $z=S/D$ over the rationals and also proves the two strict interval bounds, the identity for the ratio of divisor sums, and the chain of Bernoulli inequalities in fractional form |
| Pruning, Interval | $E=S/\gcd(S,M)$ divides $Nw$. The product left after removing the prime factors in $[L,R]$ with multiplicity divides $w$. A bound for the two-prime case, a Bernoulli bound, pruning with floors using any positive lower bound $W\le w$, and a quadratic inequality for the last prime power |
| Algorithm | A verifier using the four basic arithmetic operations on natural numbers, powers, greatest common divisors, and Bool. It uses no externally generated tables |
| SearchLoops, Branches | The loops cover every admissible prime and exponent, and the branch termination rules are sound |
| CertifiedSearch | `check_sound` extracts the smallest prime factor of the remaining square root with its full multiplicity and proceeds by induction on the search depth. `bounded` translates the result back to the original equation |
| Certificate12, Certificate14, Segments, Certificate16 | Checks closed Boolean expressions with `decide +kernel` and proves that all residue classes are covered |
| Example, Results, Main | The known example, the results for each range, and the theorems corresponding to the original formulation |

The verifier compares ratios using integer expressions obtained by clearing positive denominators. For example, the upper endpoint of the gap gives $2Dq<2S+3D$, and the quadratic condition is $Dq^2\le M+S(q+1)$.
We represent $R=\lfloor T/\sqrt M\rfloor$ by `room T M = Nat.sqrt (T^2 / M)`. The search starts with $R=T$ at the root and updates $R$ to $\lfloor R/u\rfloor$ each time it extracts $u=p^e$.

* For the last prime, the search considers the prime factors of $S$ and the odd candidate among $\lfloor S/D\rfloor+1,\lfloor S/D\rfloor+2$. If $s$ and $n!$ are coprime, then $s$ has no divisor from $2$ through $n$. This fact lets the search skip a whole batch of trial divisions.
* On branches with at least two primes left, the search uses $p^2\le R$ and $pD\le2kM+\lfloor pS/W\rfloor$. Here $k$ satisfies $R<p^{k+1}$, and $W=\max(9,\lfloor S/D\rfloor+1)$. A common lower bound for all prime factors from that point onward justifies the cutoff. The mandatory divisor and the quadratic condition are also proved independently. The search runs to completion without using them for pruning at runtime.
* On branches with several primes left, the search skips composite multiples of 2, 3, or 5 and checks the remaining composites as extra candidates. On the path of a genuine solution, the proof establishes primality and coprimality before applying multiplicativity of the divisor sum. The extra trials cannot cause the search to miss a solution.
* When the known part first reaches or exceeds the split threshold, the search assigns it to a partition using $(M+S)\bmod k$ and then explores that entire subtree. Here $k$ is the number of partitions, independent of the exponent in the Bernoulli bound. Verification fails if a depth or trial limit prevents the search from continuing. If the search cannot find an exponent for the Bernoulli bound within the limit, it keeps the branch.

## Search ranges and measurements

$T$ is the upper bound on the square root of $m$. A node is a call to `check`, including calls that return immediately. In a single tree, every occurrence of each candidate is counted, with no deduplication. With partitioning, the counts include repeated visits to upper branches and to nodes that return immediately because they belong to another partition.

| Upper bound on $m$ | $T$ | Single-tree nodes | Last-prime candidates | Last-prime power trials | Partitions | Total node visits across partitions | Build time for computational modules |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^{12}$ | $10^6$ | 731 | 591 | 784 | 1 | 731 | 11.730 s |
| $10^{14}$ | $10^7$ | 3,130 | 2,281 | 2,794 | 17 | 13,674 | 117.248 s |
| $10^{16}$ | $10^8$ | 15,007 | 9,563 | 10,977 | 83 | 252,151 | 874.347 s |

`tools/Count.lean` is a separate program for measuring node counts. When counting prime factors, it continues trial division without using the factorial shortcut. The measurements play no role in the theorem statements or proofs. The times were measured after the dependencies were prepared and can vary with system load. The first row includes compilation of the verifier itself.

The first run at the $10^{16}$ bound ran out of memory. The final build distributed the 83 partitions across 11 files and compiled them sequentially. At $10^{18}$, the single tree grows to 78,722 nodes, about 5.2 times the count for the preceding bound. Given this increase and the earlier memory failure, we measured only the search size for this range. We have no kernel-checked uniqueness proof for it.

## Reproducing the verification

The project pins [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) and [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The distribution omits dependency binaries. Run the following commands from the repository root in a standard elan and Git environment.

```bash
export LEAN_NUM_THREADS=1
lake exe cache get
lake build --wfail Descartes.Certificate12
lake build --wfail Descartes.Certificate14
lake build --wfail Descartes.Certificate16
lake build --wfail
lake env lean Audit.lean
lake env lean -s65536 --run tools/Count.lean
```

Once the dependencies are ready, `bash verify.sh` runs the build, the axiom audit, the counts, and the rechecks of individual modules. We recommend sequential verification to limit memory use. The top-level `Descartes.lean` only imports `Descartes.Main`.

### Verification records

- All 30 proof and computation modules and the import-only `Descartes.lean` built with 0 warnings and no errors.
- `logs/axioms.log` contains the `#print axioms` output for all 153 public theorems. Each theorem depends on a subset of the axioms `propext`, `Classical.choice`, and `Quot.sound`. The theorems verifying the 83 individual partitions depend on no axioms. The project uses no new axioms or unproved declarations.
- `logs/leanchecker.log` records the individual rechecks. All 30 modules were checked individually. The batch run terminated abnormally, so we specified each module in a separate process.
- `logs/base-clean.log` records a rebuild from a separate directory at the $10^{14}$ stage. The final version reuses verified modules. The time in `logs/build.log` is for the integrated build after construction of the computational proofs.
- `logs/12.log`, `logs/14.log`, and `logs/16.log` record the build times for the respective ranges. `logs/counts.log` records the search sizes. `maxrss_kib` is the maximum resident memory observed for child processes during execution. The shell annotations used for measurement do not affect the proofs.
- In this verification environment, we installed the existing Mathlib cache for the pinned commit locally and built the missing modules from the matching source. To check the Lake configuration for distribution, we used `--packages` to point to local dependencies of the same versions. A fresh download over the network is a separate step. The source was unchanged for distribution.

## Comparison with prior work

The table gives the bounds each source reports for the ordinary factor $m$. The sources differ in their definitions and verification methods. The Lean proofs do not assume any of the computational results below.

| Source | Lower bound on $m$ excluding the known example |
|---|---:|
| L. Tóth (2021), [On the Density of Spoof Odd Perfect Numbers](https://arxiv.org/abs/2101.09718) | $m>10^{12}$ |
| N. V. Sulaiman v0.3, [Zenodo 24982398](https://doi.org/10.5281/zenodo.24982398), [public materials](https://nihalsulaiman.com/n-prime/odd-perfect/) | $m>2.25\cdot10^{18}$ |
| nprime [OP8](https://github.com/nihalunfc/nprime/blob/main/docs/results/OP8_odd_squares_big.json), [PR 134](https://github.com/nihalunfc/nprime/pull/134) | $m>9\cdot10^{20}$ |
| AutoPyloter, alien-arithmetic v2.6.0 [Chapter 18](https://github.com/AutoPyloter/alien-arithmetic/blob/e689204b56785f7929b7268547293b1679be1169/docs/18-descartes-sayilari.md) | $m>10^{26}$ |
| C++ verification recorded in `02-descartes/report.md` in the supplied Batch 3 materials | $m>10^{34}$ (outside Lean) |

The $275{,}513{,}914$ nodes and $375{,}060{,}408$ candidates in Batch 3 are records of an earlier external computation. We did not rerun a computation on that scale in this repository. The kernel-checked upper limit for the ordinary factor is $10^{16}$.

For the counting bound, the reference is [the manuscript in solved-conjectures PR 1198](https://github.com/vincentkoc/solved-conjectures/blob/d6e6956e22557a360cda2716f9bbc3aefa2ac736/research/wikipedia/descartes-number/SPOOF-DENSITY.md). For $e=2$, the manuscript gives the additive term $27(X/Y)(\log X)^2$. This implementation proves both the bound with $(X/Y)(1+4\log X/\log(Y+1))$ and the version with the coefficient replaced by 3.
