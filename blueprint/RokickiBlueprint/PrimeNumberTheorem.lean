/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import VersoBlueprint
import RokickiBlueprint.Illustration
import RokickiConstantPNT.MainTheorem

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "A second proof, by the prime number theorem" =>

%%%
tag := "chapter-prime-number-theorem"
%%%

This chapter proves the main theorem a second time. The reduction to the partial sums
$`S(n) = \sum_{k < n} \chi_4(q_k)` is unchanged, and so is the treatment of bounded $`S`. What
changes is the linear case: instead of letting $`\sigma \to 1^+` in the Euler product, we use the
prime number theorem in arithmetic progressions, which says that the primes are equidistributed
between the classes $`1` and $`3` modulo $`4`. The Lean development of this chapter is the
library `RokickiConstantPNT`. The following theorem is taken from the
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) project. The
files that prove it are vendored in
{repoFile "vendor/PrimeNumberTheoremAnd"}[`vendor/PrimeNumberTheoremAnd/`], with the
LeanArchitect blueprint annotations of that project removed and a few proof steps adapted to the
Mathlib release this project is built with by
{repoFile "scripts/vendor-pnt.py"}[`scripts/vendor-pnt.py`] so that they can be imported here
(see {repoFile "vendor/README.md"}[`vendor/README.md`]); its proof is not charted in the
dependency graph.

:::theorem "pnt_ap" (lean := "WeakPNT_AP")
Let $`q \geq 1` and let $`0 \leq a < q` be coprime to $`q`. Then, with $`\Lambda` the von Mangoldt
function and $`\varphi` Euler's totient function,
$$`\frac{1}{N} \sum_{\substack{n < N \\ n \equiv a \ (\mathrm{mod}\ q)}} \Lambda(n) \to \frac{1}{\varphi(q)} \qquad (N \to \infty).`
:::

:::proof "pnt_ap"
PrimeNumberTheoremAnd proves this result by the Wiener–Ikehara theorem. On the line
$`\operatorname{Re} s = 1`, the principal character's $`L`-function has a simple pole at
$`s = 1`. Apart from this pole, all Dirichlet $`L`-functions are finite and nonzero on the line.
:::

# From prime powers to primes

:::definition "theta_ap" (lean := "RokickiConstant.PNT.thetaAP")
For natural numbers $`q \ge 1`, $`0 \le a < q` and $`N`, the Chebyshev function of the progression is
$$`\vartheta(N; q, a) = \sum_{\substack{p < N \\ p \equiv a \ (\mathrm{mod}\ q)}} \log p,`
the sum running over primes $`p`. Lean tests equality of the remainder to $`a`.
The restriction $`a < q` makes this equivalent to congruence
(`RokickiConstant.PNT.thetaAP_eq_sum_modEq`).
:::

:::lemma_ "prime_powers_negligible" (lean := "RokickiConstant.PNT.sum_vonMangoldt_sub_thetaAP_mem_Icc, RokickiConstant.PNT.tendsto_psi_sub_theta_div") (uses := "theta_ap")
Let $`\psi` and $`\theta` be the Chebyshev functions. For these same moduli, residues and cutoffs,
$$`0 \leq \sum_{\substack{n < N \\ n \equiv a \ (\mathrm{mod}\ q)}} \Lambda(n) - \vartheta(N; q, a) \leq \psi(N) - \theta(N),`
and $`(\psi(N) - \theta(N)) / N \to 0`.
:::

:::proof "prime_powers_negligible"
$`\Lambda(p) = \log p` at primes, so the difference is the sum of $`\Lambda(n)` over the
$`n < N` in the residue class that are not prime, which is nonnegative and at most the sum of
$`\Lambda(n)` over all $`n \leq N` that are not prime. That sum is $`\psi(N) - \theta(N)`, and
Mathlib's Chebyshev bound gives $`\psi(x) - \theta(x) \leq C \sqrt{x}`.
:::

:::theorem "theta_ap_pnt" (lean := "RokickiConstant.PNT.tendsto_thetaAP_div") (uses := "theta_ap")
Let $`q \geq 1` and let $`0 \leq a < q` be coprime to $`q`. Then
$`\vartheta(N; q, a) / N \to 1 / \varphi(q)`.
:::

:::proof "theta_ap_pnt" (uses := "pnt_ap, prime_powers_negligible")
By {bpref "prime_powers_negligible"}[], the contribution of proper prime powers in the
progression, divided by $`N > 0`, lies between $`0` and $`(\psi(N) - \theta(N))/N \to 0`.
Subtracting this vanishing contribution from the quotient in {bpref "pnt_ap"}[] gives
$`\vartheta(N; q, a)/N` with the same limit $`1/\varphi(q)`.
:::

# Sums over the odd primes

:::lemma_ "prime_enumeration" (lean := "RokickiConstant.PNT.sum_range_nth_prime, RokickiConstant.PNT.sum_range_oddPrime") (uses := "odd_prime")
For every $`f : \mathbb{N} \to \mathbb{R}` and every $`m`,
$$`\sum_{p < q_m} f(p) = f(2) + \sum_{k < m} f(q_k),`
the left sum running over primes $`p`.
:::

:::proof "prime_enumeration" (uses := "odd_prime_basic")
The only prime below $`q_0 = 3` is $`2`. Raising the cutoff from $`q_m` to $`q_{m+1}` adds
just $`q_m` to the primes in the sum, so the formula follows by induction.
:::

:::lemma_ "theta_ap_odd_prime" (lean := "RokickiConstant.PNT.thetaAP_four_oddPrime") (uses := "theta_ap, odd_prime")
For $`a \in \{1, 3\}` and every $`m`,
$$`\vartheta(q_m; 4, a) = \sum_{\substack{k < m \\ q_k \equiv a \ (\mathrm{mod}\ 4)}} \log q_k.`
:::

:::proof "theta_ap_odd_prime" (uses := "prime_enumeration")
Take $`f(n) = \log n` for $`n \equiv a \pmod 4` and $`f(n) = 0` otherwise; the term $`f(2)`
vanishes.
:::

:::lemma_ "by_parts_monotone" (lean := "RokickiConstant.PNT.abs_sum_range_mul_le_of_abs_sum_le_of_monotone")
Let $`e, w : \mathbb{N} \to \mathbb{R}` with $`\big| \sum_{k<n} e_k \big| \leq C` for all $`n`,
and let $`w` be nondecreasing with $`w_0 \geq 0`. Then for all $`n`,
$$`\Big| \sum_{k < n} e_k\, w_k \Big| \leq 2 C\, w_n.`
:::

:::proof "by_parts_monotone" (uses := "by_parts_identity")
The empty sum gives $`C \geq 0`, so the claim holds for $`n = 0`. For $`n+1` terms,
summation by parts gives the boundary term $`E_{n+1} w_n` plus
$`\sum_{k<n} E_{k+1} (w_k - w_{k+1})`, where $`E_k = \sum_{j<k} e_j`.
The first term has absolute value at most $`C w_n` and the second at most
$`C \sum_{k<n} (w_{k+1} - w_k) = C (w_n - w_0)`. Together these bounds give
$`C w_n + C (w_n - w_0) \leq 2 C w_n \leq 2 C w_{n+1}`.
:::

# The linear case

:::theorem "not_linear_pnt" (lean := "RokickiConstant.PNT.not_exists_abs_sum_chi4_sub_mul_le") (uses := "chi4, odd_prime")
There are no real $`c \neq 0` and $`C` with $`|S(n) - c\,n| \leq C` for all $`n`.
:::

:::proof "not_linear_pnt" (uses := "by_parts_monotone, theta_ap_pnt, theta_ap_odd_prime, odd_prime_mod_four, odd_prime_basic")
Suppose there were, and put
$$`B(m) = \sum_{k < m} (\chi(q_k) - c) \log q_k.`
The coefficients $`\chi(q_k) - c` have partial sums bounded by $`C`, and $`\log q_k` is
nonnegative and increasing, so $`|B(m)| \leq 2C \log q_m` by summation by parts. Since
$`q_m \to \infty`, this gives $`B(m) / q_m \to 0`.

On the other hand $`\chi(q_k) = 1` if $`q_k \equiv 1` and $`\chi(q_k) = -1` if $`q_k \equiv 3`
modulo $`4`, so
$$`B(m) = (1 - c)\, \vartheta(q_m; 4, 1) - (1 + c)\, \vartheta(q_m; 4, 3).`
By the prime number theorem in arithmetic progressions, with $`\varphi(4) = 2`, both
$`\vartheta(q_m; 4, 1) / q_m` and $`\vartheta(q_m; 4, 3) / q_m` tend to $`1/2`. Hence
$`B(m) / q_m \to (1 - c)/2 - (1 + c)/2 = -c`, and $`c = 0`.
:::

*Illustration of {bpref "not_linear_pnt"}[].* The cutoff $`q_m` makes the two limits
comparable. Here $`B(m)=\sum_{k<m}(\chi(q_k)-c)\log q_k`.
The strict inequality in $`\vartheta` includes exactly the odd primes with
index below $`m` in the two classes together.

:::RokickiBlueprint.illustration
$$`\begin{array}{ccc}
 |B(m)|\le 2C\log q_m & \Longrightarrow & B(m)/q_m \to 0 \\
 \vartheta(q_m;4,a)/q_m \to 1/2 \ (a=1,3) & \Longrightarrow & B(m)/q_m \to -c
\end{array}`

The first row uses {bpref "by_parts_monotone"}[]. The second uses
{bpref "theta_ap_pnt"}[] and {bpref "theta_ap_odd_prime"}[]. When $`c=0` the limits agree.
:::

# The main theorem again

:::theorem "constant_irrational_pnt" (lean := "RokickiConstant.PNT.irrational_rokickiConstant") (uses := "rokicki_constant")
The library constant $`\sum_k d_k / 2^{k+1}` is irrational.
:::

:::proof "constant_irrational_pnt" (uses := "irrational_of_not_linear, not_linear_pnt")
As in {ref "chapter-main-theorem"}[the previous chapter], with {bpref "not_linear_pnt"}[] in
place of {bpref "not_linear"}[].
:::

:::theorem "main_pnt" (lean := "RokickiConstant.PNT.rho_irrational") (uses := "rho")
Rokicki's constant $`\rho` is irrational.
:::

:::proof "main_pnt" (uses := "rho_eq, constant_irrational_pnt")
By {bpref "rho_eq"}[] this is {bpref "constant_irrational_pnt"}[].
:::

# What the prime number theorem does not give

*Question about the method.* Can a prime number theorem argument also replace
{bpref "not_bounded"}[]? This proof leaves that question open. Both proofs use the same
bounded-sums contradiction.

*Informal explanation.* The prime number theorem in arithmetic
progressions says that $`\pi(x; 4, 1) - \pi(x; 4, 3) = o(\pi(x))`, which is what a bounded $`S`
predicts. To see what this estimate misses, suppose $`S` is bounded and group the terms
of $`\sum_{n \leq x} \chi(n) \Lambda(n)` by exponent. Only prime powers contribute,
with $`\Lambda(p^m) = \log p` for $`m \geq 1`.

For the primes themselves, summation by parts gives
$`\sum_{p \leq x} \chi(p) \log p = O(\log x)`. For the squares,
$`\chi(p^2) = 1` for every odd prime and $`\chi(4) = 0`. Their contribution
for $`x \geq 4` is $`\theta(\sqrt{x}) - \log 2`, where
$`\theta(y) = \sum_{p \leq y} \log p`. The ordinary prime number theorem gives
$`\theta(y) \sim y`.

The cubes contribute at most $`\theta(x^{1/3}) = O(x^{1/3})` in absolute value.
For each $`m \geq 4` we bound the absolute contribution by
$`\theta(x^{1/m}) \leq \theta(x^{1/4})`. Since $`2^m \leq p^m \leq x`, there are at most
$`\log_2 x` such exponents. Together they contribute $`O(x^{1/4} \log x) = o(x^{1/3})`. Thus
$$`\sum_{n \le x} \chi(n)\Lambda(n) = \sum_{2 < p \le \sqrt{x}} \log p + O(x^{1/3}) \sim \sqrt{x}.`
The term of size $`\sqrt{x}` fits within an error of size $`o(x)`.
In {ref "chapter-character-sums"}[Chapter 6] the prime squares instead contribute
to the exponent in the continued identity. Their sum diverges as $`\sigma \to 1/2^+`,
where the Abel series has a finite limit. That is where boundedness leads to a contradiction.
