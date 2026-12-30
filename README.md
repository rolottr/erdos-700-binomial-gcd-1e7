# Erdős #700 · Binomial GCDs through $10^7$ and Lean reductions for part (iii)

**Erdős #700(iii) remains open.** The two census programs produce matching totals and hashes over all $9{,}335{,}420$ composite inputs through $10^7$. Version 0.2.0 adds [four Lean modules](lean/erdos700/README.md) with 35 audited declarations and [five arithmetic checks](research/packets/700_camp63_compute/report.md). The reductions leave a simultaneous digit condition unresolved.

Author of the additions and formalization — Nicolas Fernando Martini (<nmartini.dev@gmail.com>).

## The three questions

For composite integers $n$, define

$$f(n) := \min_{1 < k \le n/2} \gcd\!\left(n, \binom{n}{k}\right).$$

[Erdős and Szekeres, *Some number theoretic problems on binomial coefficients* (1978), pp. 98–99](https://combinatorica.hu/~p_erdos/1978-46.pdf) asked three questions.

1. When does $f(n)=n/Q(n)$, where $Q(n)$ is the largest prime power dividing $n$? [The problem page](https://www.erdosproblems.com/700) uses the largest prime factor $P(n)$ instead. The census tracks both. For example, $f(12)=3=12/Q(12)$, whereas $12/P(12)=4$.
2. Are there infinitely many composite $n$ with $f(n)>\sqrt n$? **Yes.** [The accepted argument by GPT 5.6 Sol Pro prompted by Liam Price](https://www.erdosproblems.com/forum/thread/700/proof-claims#proof-claim-157) uses products of three primes. [Adam Tresmontant](https://erdosproblemaday.com/day/700-tresmontant-elementary-proof-of-b-checked) gave an independent elementary proof.
3. For each real $A>0$, is there a constant $C_A>0$ such that **every** composite $n$ satisfies $f(n)\le C_A n/(\log n)^A$? The 1978 paper gives $f(n)\le (1+o(1))n/\log n$. The [Erdős Ledger](https://erdosledger.com/problems/700#part-iii) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d165ac8806a93fb51b14c9c5fd5db03b3d1874f2/FormalConjectures/ErdosProblems/700.lean) list the general question as open (checked 30 December 2026).

## What the Lean proofs establish

Write $s(n,k)=n/\gcd(n,\binom nk)$. For a positive integer $j$, put $B=(\log n)^j$. The theorem `Erdos700.sharp_reduction` makes part (iii) equivalent to finding, for every fixed $j$ and all sufficiently large composite $n$ with $Q(n)<B$, a divisor $B\le d<B^2$ of $n$ and an index $k=dt\le n/2$ with $d\mid s(n,k)$. Require $d/p<B$ for every prime $p\mid d$ and $t\ge1$.

The alternative `Erdos700.disproof_iff` requires a fixed $j$ and arbitrarily large such $n$ where **every** candidate $d$ fails at **every** permissible multiplier $t$. Weighted Chinese remainder bounds restrict how long prescribed low digits can persist across several primes. The [Lean guide](lean/erdos700/README.md) states the digit test and the gap that remains.

[Onishi](https://github.com/yoshiyoyoyo44/erdos700) already gives digit criteria for both equalities in part (i). [The Davis project](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-700-binomial-gcd) reports an exceptional-set estimate, divisor-deletion results and digit restrictions for part (iii). Exceptional-set bounds and finite tests allow individual exceptions.

Open Math Agents already gives [a reduction using the largest prime power](https://github.com/lefttosolve2/open-math-agents/blob/bd70d19dbc3f920bd4317d0ac5e70b7efec2bb99/reductions/Erdos700.erdos_700.parts.iii.R1.lean) and [a sufficient digit test for nonsquarefree inputs](https://github.com/lefttosolve2/open-math-agents/blob/bd70d19dbc3f920bd4317d0ac5e70b7efec2bb99/reductions/Erdos700.erdos_700.parts.iii.R1.H2.R2.lean) that permits partial prime powers and a free multiplier. Its [integer-exponent reduction](https://github.com/lefttosolve2/open-math-agents/blob/bd70d19dbc3f920bd4317d0ac5e70b7efec2bb99/reductions/Erdos700.erdos_700.parts.iii.R2.lean) uses binary logarithms. Here the exact carry inequalities characterize success and failure for every candidate divisor and multiplier. We make no priority claim for the digit method.

## Census through $10^7$

We compute exact $f(n)$ for every composite integer $4 \le n \le 10{,}000{,}000$, reproducing Hassane Bakkaoui's OEIS `A402267` (`594, 5493, 50841`) and `A402268` (`48, 420, 3190`) counts at $10^3, 10^4, 10^5$ and extending both sequences **100x** to $10^7$ (alongside the $P(n)$ reading, exact $\sum f(n)$, and extremal ratios):

| $X$ | Composite $n \le X$ | `A402267` ($f = n/Q$) | Bloom ($f = n/P$) | `A402268` ($f > \sqrt{n}$) | $\sum_{n \le X} f(n)$ | $\max f(n)$ | $\max f(n)/\sqrt{n}$ | $\max f(n)(\log n)^2 / n$ |
|---:|---:|---:|---:|---:|---:|---|---|---|
| $10^3$ | $831$ | $594$ | $516$ | $48$ | $7{,}088$ | $70$ ($n=770$) | $2.522625$ ($770$) | $4.015864$ ($770$) |
| $10^4$ | $8{,}770$ | $5{,}493$ | $5{,}139$ | $420$ | $172{,}073$ | $429$ ($7{,}293$) | $5.023474$ ($7{,}293$) | $4.757574$ ($1{,}386$) |
| $10^5$ | $90{,}407$ | $50{,}841$ | $49{,}347$ | $3{,}190$ | $4{,}061{,}117$ | $2{,}821$ ($90{,}272$) | $9.389156$ ($90{,}272$) | $4.757574$ ($1{,}386$) |
| **$10^6$** | **$921{,}501$** | **$481{,}268$** | **$475{,}416$** | **$21{,}806$** | **$94{,}982{,}694$** | **$14{,}053$ ($744{,}809$)** | **$16.837774$ ($626{,}275$)** | **$5.014001$ ($172{,}550$)** |
| **$10^7$** | **$9{,}335{,}420$** | **$4{,}612{,}695$** | **$4{,}589{,}754$** | **$157{,}823$** | **$2{,}230{,}341{,}181$** | **$92{,}825$ ($9{,}375{,}325$)** | **$30.315993$ ($9{,}375{,}325$)** | **$5.014001$ ($172{,}550$)** |

For part (iii), the maximum of $f(n)(\log n)^2 / n$ across all $9.335 \times 10^6$ composites is attained early at $n = 172{,}550 = 2 \cdot 5^2 \cdot 7 \cdot 17 \cdot 29$ ($f(172{,}550) = 172{,}550 / 29 = 5{,}950$), and is never surpassed through $10^7$. Meanwhile $\max f(n)$ and $\max f(n)/\sqrt{n}$ through $10^7$ occur at $n = 9{,}375{,}325 = 5^2 \cdot 47 \cdot 79 \cdot 101$ ($f(n) = n/101 = 92{,}825$).

## Exact Reduction & Dual-Engine Verification

From the identity $k \binom{n}{k} = n \binom{n-1}{k-1}$, if $g = \gcd(n, \binom{n}{k})$ then $(n/g) \mid k$. For a pure prime power $n=p^a$ with $a\ge 2$, use $f(n)=p$ and $k=p^{a-1}$, since $Q(n)=n$ is outside the index range. For other composite inputs, to test whether $f(n) < U$ (starting from $U = n / Q(n)$, attained at $k = Q(n)$), it suffices to inspect divisors $g \mid n$ with $2 \le g < U$ in ascending order and test only multiples $k = t \cdot (n/g)$ for $1 \le t \le \lfloor g/2 \rfloor$.

Two completely independent C++20 implementations were executed through $N = 10{,}000{,}000$:
- **Engine A (`src/engine_a.cpp`)**: SPF sieve + Legendre/Kummer digit-sum formula $v_p(\binom{n}{k}) = (s_p(k) + s_p(n-k) - s_p(n))/(p-1)$ with `popcount` for $p=2$ (23.830s on 2 cores).
- **Engine B (`src/engine_b.cpp`)**: Independent LPF sieve + explicit base-$p$ carry-propagation Kummer loop, with no semiprime shortcut (119.532s on 2 cores).

Both engines report the same counts, the same $\sum f(n) = 2{,}230{,}341{,}181$, and the same block-ordered FNV-64 hash `e2f2527c5ab5d5d6`.

## Reproduction

From the repository root, use Python 3.10 or later, a C++20 compiler and [Elan](https://github.com/leanprover/elan). The checksum list covers every tracked file except itself. The self-tests deliberately print violations and must finish with `CONTROL_OK`.

```bash
sha256sum --strict -c SHA256SUMS
packet=research/packets/700_camp63_compute
python3 "$packet/verify.py"
python3 "$packet/verify.py" --self-test

# Download only the Mathlib imports and their dependencies on a fresh checkout.
(cd lean/erdos700 && lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' *.lean | sort -u))
./verify_lean.sh
```

The Python census verifier checks small inputs and selected witnesses. Run both engines to reproduce the full range.

```bash
# Fast stdlib-only deterministic verifier (< 2 seconds)
python3 verify.py
python3 verify.py --self-test

# Build and run both independent C++20 engines
g++ -O3 -march=native -pthread -std=c++20 src/engine_a.cpp -o engine_a
g++ -O3 -march=native -pthread -std=c++20 src/engine_b.cpp -o engine_b
./engine_a 10000000
./engine_b 10000000
```
