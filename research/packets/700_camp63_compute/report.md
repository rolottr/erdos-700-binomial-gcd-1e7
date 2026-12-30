# Gate 0 · Arithmetic checks for Erdős #700(iii)

[`verify.py`](verify.py) uses the Python standard library. Run `python3 verify.py` and `python3 verify.py --self-test` here. To reproduce [`constants.json`](constants.json), run `python3 verify.py --write-constants fresh.json` and compare the files. The JSON includes the SHA-256 of the verifier. These checks are independent of the [Lean proofs](../../../lean/erdos700/README.md).

Let $s(n,k)=n/\gcd(n,\binom nk)$ and $s(n)=\max_{1<k\le n/2}s(n,k)=n/f(n)$. An individual witness gives a lower bound for $s(n)$.

## C1 · Direct binomial cross-check

For all 7,756 admissible pairs from the 153 composite integers through 200, the verifier compares the saving computed by Kummer's carry formula with the value from `math.comb`. It checks $s(n,k)\mid\gcd(n,k)$ and compares the optimal saving and first maximizing index from two searches. One scans every index. The other tests divisors $d\mid n$ in descending order and checks multiples of $d$ for enough saving at every prime dividing $d$.

## C2 · Individual rows and partial prime powers

The divisor search gives $s(172550)=s(147407)=29$, both at $k=29$. Thus $f(172550)=5950$. The [separate census](../../../README.md) supplies the comparison across rows through $10^7$.

At $n=45$ the optimum is $15$ at $k=15$. At $n=349696=2^9\cdot683$ the index $k=87424$ saves $2^7\cdot683$. This is 128 times the largest proper divisor built from whole prime-power components. The verifier also checks $s(5548950,33300)=90$.

## C3 · Congruences at prime divisors

The verifier checks the factorizations, signs and individual savings for five squarefree examples with $n/p\equiv-1\pmod p$ at every prime divisor, and eight Giuga numbers with $n/p\equiv1\pmod p$. In the order given in the script, the counts of primes satisfying the stronger Giuga congruence $n/p\equiv1\pmod{p^2}$ are `1, 1, 2, 0, 1, 2, 0, 0`. None passes at every prime.

## C4 · Large indices and primorials

The low base-19 digits of $1029659400$ are $(0,2,0,18)$ in increasing order of place value. The index $55214950$ starts with $(0,0,0,13)$ and saves $437=19\cdot23$. Another witness gives $s(10174386950,3959073825)=1225$. For products of the first 10, 15 and 30 primes, the script checks savings of 44,863, 776,581 and 60,108,019 respectively. C3 and C4 make no assertion of optimality.

## C5 · Rational bounds for the Chinese remainder argument

Suppose $n=mD$ is composite, $D>1$ is squarefree and $n/p\equiv1\pmod{p^2}$ for every prime $p\mid D$. For each such $p$ all other terms in $\sum_{q\mid D,\ q\text{ prime}}(n/q)^2$ vanish modulo $p^2$. The sum minus one is positive and divisible by $D^2$, hence

$$1\le m^2\sum_{p\mid D,\ p\text{ prime}}\frac1{p^2}-\frac1{D^2}.$$

For $m=1$ the sum over all primes is already below one. For $m=2$, the selected primes must be odd, since $2\mid D$ would give $2\mid n/2$. Four times the sum over odd primes is also below one. To verify both strict inequalities the script sieves primes below 1,000, sums rational numbers exactly, and bounds the remaining tail by $\sum_{k\ge1000}1/(k(k-1))=1/999$. Printed upper bounds round upward. [`Moments.lean`](../../../lean/erdos700/Moments.lean) proves the exclusions without this sieve.

The self-test changes the saving at 172,550 from 29 to 30 and separately lowers the second ceiling from 1 to $3/4$. Each planted fault must give exit status 10 when run individually with `--self-test-case planted_extremal` or `--self-test-case planted_crt`. The restored control must succeed.
