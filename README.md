# Erdős Problem #700: Dual-Verified Exact Census of $f(n) = \min_{1 < k \le n/2}\gcd\!\left(n, \binom{n}{k}\right)$ through $N = 10{,}000{,}000$

**Status of Erdős Problem #700:** Open (Questions 1 & 3 remain open; Question 2 was proved affirmatively by Adam Tresmontant, `erdosproblemaday.com/submission/yzwb6a`). This repository establishes a **partial (finite-range) dual-verified computational result** extending the exact census of OEIS `A402267` and `A402268` by **100x** from $10^5$ to $10^7$ across all $9{,}335{,}420$ composite integers $n \le 10{,}000{,}000$.

## Problem Statement

For composite integers $n$, define

$$f(n) := \min_{1 < k \le n/2} \gcd\!\left(n, \binom{n}{k}\right).$$

Erdős and Szekeres (1978) asked:
1. Characterize those composite $n$ with $f(n) = n / Q(n)$, where $Q(n) = \max\{p^a : p^a \parallel n\}$ is the largest prime power dividing $n$ (OEIS `A402267`; the `erdosproblems.com/700` reading also tracks $f(n) = n / P(n)$ with $P(n)$ the largest prime dividing $n$).
2. Are there infinitely many composite $n$ with $f(n) > \sqrt{n}$ (OEIS `A402268`)? *(Settled affirmatively by Tresmontant, Nov 2026.)*
3. Does $f(n) \ll_A n / (\log n)^A$ hold for every $A > 0$?

## Main Result

We compute exact $f(n)$ for every composite integer $4 \le n \le 10{,}000{,}000$, reproducing Hassane Bakkaoui's OEIS `A402267` (`594, 5493, 50841`) and `A402268` (`48, 420, 3190`) counts at $10^3, 10^4, 10^5$ and extending both sequences **100x** to $10^7$ (alongside the $P(n)$ reading, exact $\sum f(n)$, and extremal ratios):

| $X$ | Composite $n \le X$ | `A402267` ($f = n/Q$) | Bloom ($f = n/P$) | `A402268` ($f > \sqrt{n}$) | $\sum_{n \le X} f(n)$ | $\max f(n)$ | $\max f(n)/\sqrt{n}$ | $\max f(n)(\log n)^2 / n$ |
|---:|---:|---:|---:|---:|---:|---|---|---|
| $10^3$ | $831$ | $594$ | $516$ | $48$ | $7{,}088$ | $70$ ($n=770$) | $2.522625$ ($770$) | $4.015864$ ($770$) |
| $10^4$ | $8{,}770$ | $5{,}493$ | $5{,}139$ | $420$ | $172{,}073$ | $429$ ($7{,}293$) | $5.023474$ ($7{,}293$) | $4.757574$ ($1{,}386$) |
| $10^5$ | $90{,}407$ | $50{,}841$ | $49{,}347$ | $3{,}190$ | $4{,}061{,}117$ | $2{,}821$ ($90{,}272$) | $9.389156$ ($90{,}272$) | $4.757574$ ($1{,}386$) |
| **$10^6$** | **$921{,}501$** | **$481{,}268$** | **$475{,}416$** | **$21{,}806$** | **$94{,}982{,}694$** | **$14{,}053$ ($744{,}809$)** | **$16.837774$ ($626{,}275$)** | **$5.014001$ ($172{,}550$)** |
| **$10^7$** | **$9{,}335{,}420$** | **$4{,}612{,}695$** | **$4{,}589{,}754$** | **$157{,}823$** | **$2{,}230{,}341{,}181$** | **$92{,}825$ ($9{,}375{,}325$)** | **$30.315993$ ($9{,}375{,}325$)** | **$5.014001$ ($172{,}550$)** |

Note the striking behavior of Question 3 up to $10^7$: the maximum of $f(n)(\log n)^2 / n$ across all $9.335 \times 10^6$ composites is attained early at $n = 172{,}550 = 2 \cdot 5^2 \cdot 7 \cdot 17 \cdot 29$ ($f(172{,}550) = 172{,}550 / 29 = 5{,}950$), and is never surpassed through $10^7$. Meanwhile $\max f(n)$ and $\max f(n)/\sqrt{n}$ through $10^7$ occur at $n = 9{,}375{,}325 = 5^2 \cdot 47 \cdot 79 \cdot 101$ ($f(n) = n/101 = 92{,}825$).

## Exact Reduction & Dual-Engine Verification

From the identity $k \binom{n}{k} = n \binom{n-1}{k-1}$, if $g = \gcd(n, \binom{n}{k})$ then $(n/g) \mid k$. Thus to test whether $f(n) < U$ (starting from $U = n / Q(n)$, attained at $k = Q(n)$), it suffices to inspect divisors $g \mid n$ with $2 \le g < U$ in ascending order and test only multiples $k = t \cdot (n/g)$ for $1 \le t \le \lfloor g/2 \rfloor$.

Two completely independent C++20 implementations were executed through $N = 10{,}000{,}000$:
- **Engine A (`src/engine_a.cpp`)**: SPF sieve + Legendre/Kummer digit-sum formula $v_p(\binom{n}{k}) = (s_p(k) + s_p(n-k) - s_p(n))/(p-1)$ with `popcount` for $p=2$ (23.830s on 2 cores).
- **Engine B (`src/engine_b.cpp`)**: Independent LPF sieve + explicit base-$p$ carry-propagation Kummer loop, with no semiprime shortcut (119.532s on 2 cores).

Both engines agree bit-for-bit across all $9{,}335{,}420$ composite integers: identical counts, identical $\sum f(n) = 2{,}230{,}341{,}181$, and identical block-ordered FNV-64 hash `e2f2527c5ab5d5d6`.

## Reproduction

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
