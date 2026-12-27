/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import VersoBlueprint

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Introduction" =>

%%%
tag := "chapter-introduction"
%%%

Let $`p_1 = 2 < p_2 = 3 < p_3 = 5 < \cdots` be the primes. For each odd prime $`p_k` (so
$`k \geq 2`) write a binary digit $`b_k = 1` if $`p_k \equiv 3 \pmod 4` and $`b_k = 0` if
$`p_k \equiv 1 \pmod 4`. Reading $`b_2 b_3 \cdots b_n` as a binary integer gives the sequence
A362583 of the On-Line Encyclopedia of Integer Sequences: $`1, 2, 5, 11, 22, 44, 89, 179, \ldots`
Tom Rokicki observed that $`A362583(n) / 2^{n-1}` converges. The limit is the binary fraction
$`0.b_2 b_3 b_4 \cdots`,
$$`\rho = \sum_{k \geq 2} \frac{b_k}{2^{k-1}},`
which we call *Rokicki's constant*.

*Proved in Lean.* The normalized prefixes converge to $`\rho`. Both
{ref "chapter-main-theorem"}[the Euler product proof] and
{ref "chapter-prime-number-theorem"}[the proof with the prime number theorem]
establish that $`\rho` is irrational.

*Computed digits.* The decimal prefix $`0.70040013796579773\ldots` plays no role in either proof.
It comes from exact rational arithmetic in
{repoFile "scripts/rho.py"}[`scripts/rho.py`].

# Strategy

A real number with binary digits $`(b_k)` has eventually periodic digits if it is rational.
This is the direction of the periodicity criterion that we prove. So it suffices to show that the pattern of residues of the odd primes modulo
$`4` is not eventually periodic. Let $`\chi = \chi_4` be the nontrivial Dirichlet character
modulo $`4`, so that $`\chi(p_k) = 1 - 2 b_k` for odd $`p_k`, and let
$`S(n) = \sum_{k < n} \chi(p_{k+2})` be its partial sums over the odd primes. If the digits were
eventually periodic with period $`P > 0`, then $`S(n) = c\, n + O(1)` where $`c` is the average
of $`\chi` over one period. We rule out both $`c \neq 0` and $`c = 0` using only the Euler
product of the Dirichlet $`L`-function,
$$`L(s, \chi) = \exp\Big( \sum_p \chi(p)\, p^{-s} + \sum_p \sum_{m \geq 2} \frac{\chi(p)^m p^{-ms}}{m} \Big), \qquad \operatorname{Re} s > 1,`
together with three facts that Mathlib provides: $`L(\cdot, \chi)` is entire, $`L(1, \chi) \neq 0`,
and $`\sum_p 1/p` diverges.

* If $`c \neq 0`, summation by parts gives $`\sum_p \chi(p) p^{-\sigma} = c \sum_p p^{-\sigma} + O(1)`
  for real $`\sigma > 1`, which tends to $`\pm\infty` as $`\sigma \to 1^+`, while the prime-power
  part stays bounded. Then $`L(\sigma, \chi)` would tend to $`0` or $`\infty`, contradicting
  $`L(1, \chi) \neq 0` and continuity.

* If $`c = 0`, the partial sums $`S(n)` are bounded, so summation by parts continues
  $`\sum_p \chi(p) p^{-s}` to a holomorphic function on $`\operatorname{Re} s > 0`. The prime-power
  part is holomorphic on $`\operatorname{Re} s > 1/2`, so by the identity theorem the exponential
  formula holds on $`\operatorname{Re} s > 1/2`. But as real $`\sigma \to 1/2^+` the $`m = 2` terms for odd primes
  $`\sum_{p>2} p^{-2\sigma}/2` tend to $`+\infty` while everything else stays bounded, so
  $`|L(\sigma, \chi)| \to \infty`, contradicting the continuity of the entire function
  $`L(\cdot, \chi)` at $`1/2`.

Both cases of this Euler product proof avoid the prime number theorem and Dirichlet's theorem
on primes in arithmetic progressions. The second case shows that $`\sum_{p \leq x} \chi_4(p)` is an
unbounded function of $`x`. It says nothing about the sign of the sum. The squares of the primes,
which drive the argument, are also the source of the Chebyshev bias, the tendency of the primes
$`3` modulo $`4` to be ahead of the primes $`1` modulo $`4`. That bias is not proved here.

{ref "chapter-prime-number-theorem"}[Chapter 8] gives a second proof, in which the case
$`c \neq 0` is ruled out by the prime number theorem in arithmetic progressions instead: the
primes are equidistributed between the classes $`1` and $`3` modulo $`4`, which forces $`c = 0`.
Both proofs use the same Euler product argument to exclude bounded sums ($`c = 0`).

# Reading guide

{ref "chapter-rokicki-constant"}[The next chapter] defines $`\rho` and its digits.
{ref "chapter-binary-expansion"}[Chapter 3] proves that rationality implies eventual periodicity.
{ref "chapter-partial-sums"}[Chapter 4] collects the real-variable tools: partial sums of
eventually periodic sequences, summation by parts, and the Abel series.
{ref "chapter-euler-product"}[Chapter 5] sets up $`\chi_4` and the Euler product.
{ref "chapter-character-sums"}[Chapter 6] draws the two contradictions, and
{ref "chapter-main-theorem"}[Chapter 7] assembles the main theorem.
{ref "chapter-prime-number-theorem"}[Chapter 8] is the second proof, by the prime number theorem
in arithmetic progressions. The theorem and lemma blocks identify the Lean declarations.
The illustrations and the discussion at the end of Chapter 8 are informal.

# The formal statement

The first Comparator challenge
{repoFile "Comparator/RhoIrrational/Challenge.lean"}[`Comparator/RhoIrrational/Challenge.lean`]
states the problem with no reference to the development, and
{repoFile "Comparator/RhoIrrational/Solution.lean"}[`Comparator/RhoIrrational/Solution.lean`]
proves it:

```
noncomputable def rho : ℝ :=
  ∑' k : ℕ, (if Nat.nth Nat.Prime (k + 1) % 4 = 3 then (1 : ℝ) else 0) / 2 ^ (k + 1)

theorem rho_irrational : Irrational rho
```

Here `Nat.nth Nat.Prime (k + 1)` is the prime $`p_{k+2}`. Throughout the development the
odd primes are indexed from $`0`: we write $`q_k = p_{k+2}`, so that $`q_0 = 3`, and the digit
$`d_k = b_{k+2}` belongs to $`q_k`.

The second challenge
{repoFile "Comparator/PrimeSeries/Challenge.lean"}[`Comparator/PrimeSeries/Challenge.lean`]
writes the series directly in the statement of `RokickiConstant.PNT.irrational_prime_series`.
Its solution
{repoFile "Comparator/PrimeSeries/Solution.lean"}[`Comparator/PrimeSeries/Solution.lean`]
uses the proof from {ref "chapter-prime-number-theorem"}[Chapter 8].

# What the site checks

The marks and counts of this site are about the Lean code. While the site is built, Verso Blueprint
exports each Lean declaration that a node refers to (the declarations it links to and those of its
Lean code blocks) and both theorems judged by Comparator, together with all their dependencies
in this project, in Mathlib and in Lean's own library. Two kernel checkers that ship
with the Lean toolchain, `con-leche` and `con-ron`, each check the whole export, and a mark or
count is green only when both accept. A declaration that rests on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (`sorryAx` among them), that is unsafe, or that is not in the
module where the site places it, is not checked, and its node is not shown as proved. Constants
that none of these declarations depends on are not checked, and the project is not rebuilt from its
sources in a sandbox: the replay and the comparisons with both challenges read the compiled modules of
the build. A build whose export is identical to one that both checkers accepted in an earlier build,
with the same checker programs, may reuse that acceptance (the record of it is kept outside the
project, in the user's cache directory), and the Project Stats page then says so. No tool checks
that an informal statement says the same as its Lean statement.
