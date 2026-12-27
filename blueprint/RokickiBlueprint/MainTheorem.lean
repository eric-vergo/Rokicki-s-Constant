/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo
-/
import VersoManual
import VersoBlueprint
import Comparator.RhoIrrational.Solution

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The main theorem" =>

%%%
tag := "chapter-main-theorem"
%%%

The comparator file
{repoFile "Comparator/RhoIrrational/Challenge.lean"}[`Comparator/RhoIrrational/Challenge.lean`]
states the problem without reference to the development. This chapter proves that the library
constant of {ref "chapter-rokicki-constant"}[Chapter 2] is irrational;
{repoFile "Comparator/RhoIrrational/Solution.lean"}[`Comparator/RhoIrrational/Solution.lean`]
identifies the series of the challenge with that constant and cites the theorem.

:::theorem "irrational_of_not_linear" (lean := "RokickiConstant.irrational_rokickiConstant_of_not_linear") (uses := "rokicki_constant, odd_prime")
Suppose that there are no real $`c \neq 0` and $`C` with $`|S(n) - c\,n| \leq C` for all $`n`, where
$`S(n) = \sum_{k < n} \chi_4(q_k)`. Then $`\sum_k d_k / 2^{k+1}` is irrational.
:::

:::proof "irrational_of_not_linear" (uses := "digit_le_one, irrational_of_not_periodic, chi4_odd_prime_int, periodic_partial_sums, not_bounded")
Suppose the digits $`d_k \in \{0, 1\}` were eventually periodic with period $`p > 0`. Then so is
$`k \mapsto \chi_4(q_k) = 1 - 2 d_k`, hence $`S(n) = c\,n + O(1)` for some rational $`c`. If
$`c = 0` the partial sums are bounded, contradicting {bpref "not_bounded"}[]; and $`c \neq 0` is
excluded by the hypothesis. Hence the digits are not eventually periodic, and the sum is irrational
by {bpref "irrational_of_not_periodic"}[].
:::

The two proofs of the main theorem share this reduction. They differ in how they establish its
hypothesis.

:::theorem "constant_irrational" (lean := "Real.irrational_rokickiConstant") (uses := "rokicki_constant")
The library constant $`\sum_k d_k / 2^{k+1}` is irrational.
:::

:::proof "constant_irrational" (uses := "irrational_of_not_linear, not_linear")
The hypothesis of {bpref "irrational_of_not_linear"}[] is {bpref "not_linear"}[].
:::

:::definition "rho" (lean := "rho")
$$`\rho = \sum_{k \geq 0} \frac{[\,p_{k+2} \equiv 3 \pmod 4\,]}{2^{k+1}}.`
:::

:::lemma_ "rho_eq" (lean := "rho_eq_rokickiConstant") (uses := "rho, rokicki_constant")
$`\rho = \sum_k d_k / 2^{k+1}`, the library constant.
:::

:::proof "rho_eq" (uses := "digit")
The two series agree term by term, by the definition of $`d_k`.
:::

:::theorem "main" (lean := "rho_irrational") (uses := "rho")
Rokicki's constant $`\rho` is irrational.
:::

:::proof "main" (uses := "rho_eq, constant_irrational")
By {bpref "rho_eq"}[] this is {bpref "constant_irrational"}[].
:::
