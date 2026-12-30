# A digit criterion for Erdős #700(iii)

Nicolas Fernando Martini (<nmartini.dev@gmail.com>)

[`Savings.lean`](Savings.lean) defines `Erdos700.Target` using the quantifiers of [`Erdos700.erdos_700.parts.iii`](https://github.com/google-deepmind/formal-conjectures/blob/d165ac8806a93fb51b14c9c5fd5db03b3d1874f2/FormalConjectures/ErdosProblems/700.lean). For every real $A>0$, a single positive constant must work for all nonprime natural numbers $n>1$. The definitions of $f,P,Q$ come from the same source. The comparison is textual. This project imports no upstream proof and proves neither `Target` nor its negation.

## From a binomial coefficient to a divisor

Write $s(n,k)=n/\gcd(n,\binom nk)$. Let $c_p(n,k)$ count the positive integers $i$ with $p^i\le n$ and $n\bmod p^i < k\bmod p^i$. These are the borrows when subtracting $k$ from $n$ in base $p$. Kummer's theorem gives

$$s(n,k)=\prod_{p\mid n}p^{\max(0,v_p(n)-c_p(n,k))}.$$

`digitSaving_eq` proves this formula and `saving_dvd_index` shows that $s(n,k)\mid k$ for admissible indices. A prime power $p^a\mid n$ saves exactly $p^a$ at $k=p^a$. For a pure prime power $n=p^e$, take $k=p^{e-1}$. In particular $f(n)P(n)\le n$ and $f(n)^2 Q(n)\le n^2$. The theorem `reduction` leaves only rows with $P(n)<(\log n)^A$ and $Q(n)<(\log n)^{2A}$.

## The exact alternative

[`Selection.lean`](Selection.lean) uses integer exponents $j\ge1$ and a single cutoff $B=(\log n)^j$. Eventually $B^2\le n$. For $Q(n)<B$, take any saving of size at least $B$ and choose its least divisor $d\ge B$. Then $d/p<B$ for each prime dividing $d$, so $d<B^2$. Since $d\mid k$, write $k=dt$. For $1\le t\le\lfloor n/(2d)\rfloor$, define

$$F_d(t)=\{p\text{ prime}:p\mid d,\ c_p(n,dt)+v_p(d)>v_p(n)\}.$$

* `sharp_reduction` proves that `Target` holds exactly when, for every fixed $j$, each sufficiently large composite row with $Q(n)<B$ has a candidate $d\mid n$ and a multiplier with $F_d(t)=\varnothing$.
* `disproof_iff` characterizes failure. For some fixed $j$ there must be arbitrarily large composite rows with $Q(n)<B$ on which every candidate divisor has $F_d(t)\ne\varnothing$ throughout its multiplier range.
* `covered_moment` and `bound_of_moment` give a sufficient test for a row. Write $h(t)=|F_d(t)|$ and $s=\omega(d)$. If all multipliers fail then $\sum_{t\in T}h(t)(s+1-h(t))\ge s|T|$ for every finite subset $T$ of the allowed range. A strict deficit supplies a successful multiplier.

At $n=45$, the index $k=15$ saves $15$. Restricting divisors to whole prime-power components misses this saving. Similarly a search over a short initial range of multipliers cannot certify a complete cover.

## Weighted CRT restrictions

[`Moments.lean`](Moments.lean) and [`Linear.lean`](Linear.lean) study nonempty sets $S$ of primes dividing $n=m\prod_{p\in S}p$. If $n$ is composite and $n/p\equiv1\pmod{p^r}$ for every $p\in S$, then `linear_prefix_bound` gives $r\le10m$. With varying residues $0<a_p<\min(p,n/p)$ dividing one positive integer $L$, the congruences $n/p\equiv a_p\pmod{p^r}$ imply $r\le10Lm$ by `linear_unequal_prefix_bound`. The cofactor and common multiple can grow, so these bounds leave the general cover question open.

## Verification

Run [`verify_lean.sh`](../../verify_lean.sh) from the root after the [cache setup](../../README.md#reproduction). Lean 4.34.1 and [Mathlib `d13f23b`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) are pinned. The script builds all four modules, replays them with `leanchecker` and checks each of the 35 reports in [`Audit.lean`](Audit.lean) against `propext`, `Classical.choice` and `Quot.sound`. The [finite checks](../../research/packets/700_camp63_compute/report.md) supply no proof inputs.
