# Irrational sums and differences of the binary and sparse-base values

Authors: Eric Vergo, OpenAI Codex.

**Proof on paper, pending independent mathematical review and Lean verification.** For k ≥ 2 put b = 2ᵏ. For every nonzero dyadic rational c, the argument below gives irrationality of ρ − cF(1/b). This includes both ρ + F(1/4) and ρ − F(1/4). The narrower signed statements for dyadic offsets already have unconditional Lean proofs. [New Lean target](CrossBaseIrrationalityTargets.lean) · [Checked dyadic-offset results](external/CrossBaseRunGrowth.lean)

The proof uses only a binary sequence with arbitrarily long zero runs and an asymptotic digit mean δ > 0. Such a sequence is not eventually periodic. Its binary tails Xₙ and its base-b tails Yₙ are therefore irrational. The index n counts digits removed. For any infinite binary word W let x(W) and y(W) denote its values after the binary point in bases two and b respectively. For periodic words keep the all-zero and all-one words distinct.

Suppose that ρ = r + ε m 2ʷ F(1/b), with r rational, ε equal to 1 or −1, m positive odd and w an integer. At every sufficiently large n put i = kn−w. Removing integer prefixes gives

$$
 X_i=\{2^i r+εmY_n\}.
$$

Here braces denote fractional part. Write q for the odd part of the denominator of r. For large i the fractional part of 2ⁱr depends only on i modulo the order of two modulo q, with period one if q = 1. Choose H ≥ 1 such that both m and q divide M = 2ᴴ−1. In particular the offset phase depends only on i modulo H.

## A rational sparse tail on a fixed grid

Suppose y = a/(mM) is the value of an infinite word in base b using only zero and one. Its shifts satisfy {bʲy} ≤ 1/(b−1). This also holds when y = 0 or y is the all-ones sparse value. Write bᴴ = 1+MJ. Since m divides M, the binomial expansion gives (bᴴ)ᵗ ≡ 1+tMJ modulo mM for every t ≥ 0. If m does not divide Ja, the orbit of a modulo mM along these powers consists of at least two equally spaced points on that grid. At least one point has normalized residue ≥ 1/2, contradicting 1/(b−1) < 1/2. Hence (bᴴ−1)y is integral. Its sparse digits repeat with period dividing H: the reduced denominator is odd, and the repeated H-digit numerator for denominator bᴴ−1 gives the usual expansion. The case y = 0 is immediate. Reading these same digits in binary gives a periodic word on the grid with denominator M. Lean checks the arithmetic step with the weaker requirement that the orbit be strictly below one half. Its proof shows that an additive progression confined to that interval has constant successive differences even as ordinary integers, and hence is constant. [Grid period theorem](CrossBaseGridPeriod.lean)

## Finite predecessors force a return to a zero run

The map on start phases modulo H is φ(n) = kn−w. Choose any cycle of this finite map and keep only phases on this cycle. For k = 2 one may simply take the single fixed phase w modulo H. A state records an H-periodic binary word W, a side of approach to x(W), and a phase on the chosen cycle. It is realized when some sequence of starts tending to infinity in that phase has Xₙ tending to x(W) strictly from that side. At the all-zero and all-one words only the interior side can occur. Arbitrarily long zero runs give a realized zero state in every chosen phase: trimming at most H digits suffices to put their starts in that phase.

The deterministic forward operation initially allows arbitrary periods in its codomain. The new phase is φ(n). Replace x(W) by the fractional part of 2ⁱr + εm y(W), keeping the limiting side. If the image is an integer, approach from above gives the all-zero word and approach from below gives the all-one word. At every other point the image has a unique periodic binary expansion, since its denominator is odd. Converting binary words to base b preserves their order, and multiplication by ε determines the new side. The operation maps realized input states to realized output states.

Every realized H-periodic state has a realized H-periodic predecessor. Suppose the target phase is p and let p′ be its predecessor on the chosen phase cycle. Given a realizing sequence of starts i, add a shift sH with 0 ≤ s < k so that i+sH ≡ kp′−w modulo kH. Such a shift exists because i already has the correct residue modulo H. Pass to a subsequence with s fixed. This shift preserves the limiting word, its side and the phase: the word is H-periodic and multiplication by 2^(sH) rotates it through whole periods. At a constant endpoint keep the one-sided limit. Now n = (i+sH+w)/k has phase p′.

Pass to a subsequence making Yₙ converge to y. Compactness of binary words gives limiting digits with sparse value y. The tail identity and fixed phase give εm y congruent modulo one to x(W)−2^(i+sH)r, with both right-hand terms on the grid of denominator M. Thus y is on the grid of denominator mM. The preceding lemma puts its digits in an H-periodic word. The actual tails are irrational, so a further subsequence approaches the compressed binary value strictly from one side. This realizes a predecessor; its forward image is exactly the target state, including at an integral image.

Starting at the zero state, choose predecessors repeatedly. There are finitely many H-periodic words, sides and phases. A repetition occurs. Following the deterministic forward operation from that repetition puts the original zero state on the cycle. All states on this cycle are H-periodic. The finite-set implication is also available as a checked theorem on an arbitrary ambient space. [Finite predecessor lemma](CrossBaseFiniteStates.lean)

## From the cycle to a contradiction on actual primes

Realization alone concerns limits. To transfer a *single* long prime run along the cycle, fix an integer C with 2ᶜ > Mm/(b−1). If the actual tail agrees with a cycle word for L digits and lies on its specified side, its sparse value differs by at most b⁻ᴸ/(b−1), on that same side. The next binary tail is consequently within m b⁻ᴸ/(b−1) modulo one of its cycle value. A nonintegral grid value h/M has distance at least 1/(M2ᴷ) from every binary cell boundary of depth K. For K = kL−C ≥ 0 this proves agreement for the next K digits, with the required side. At an integral image the specified one-sided interval gives exactly K zeros or K ones. The new index and phase are the ones in the forward operation, so the argument iterates.

Choose a zero run in the realized phase long enough that L₀ > C/(k−1)+1, starting at n₀ sufficiently large. Set nₑ₊₁ = knₑ−w and Lₑ₊₁ = kLₑ−C. Then nₑ grows proportionally to kᵉ and Lₑ ≥ kᵉ. Whenever the cycle returns to the zero state, the entire length-Lₑ block starting at nₑ is zero. On the other hand the count of ones below N is δN+o(N). Subtracting at nₑ+Lₑ and nₑ shows that the mean on these blocks tends to δ > 0. This contradiction completes the paper argument. For the original ρ the zero runs come from the prime-run theorem and δ = 1/2 from the prime number theorem in progressions. [Locally checked digit inputs](external/PrimeDigitInputs.lean)

## A shorter route for ρ ± F(1/4)

For m < b−1 the rational-offset conclusion also follows on paper from arbitrarily long runs of *both* digits alone. Use the same finite grid and phase cycle. Regard zero as a point of the circle, approached both from 0 above and from 1 below. Long zero and one runs supply both approaches in the same phase. At a nonintegral rational grid point use both ordinary sides of its unique binary expansion.

For such a two-sided target, all preceding sparse limits y solve the same congruence εm y modulo one. The allowed interval for m y has length m/(b−1) < 1, so the congruence has at most one solution there. Both approaches to the target require that solution, and give approaches to y from opposite sides. In particular y is neither zero nor the upper endpoint. Its compressed binary word is a nonconstant H-periodic state approached on both sides. When m = 1 the congruence puts y directly on the grid with denominator M, so (bᴴ−1)y is integral without any period-lifting argument. Shifting by whole H-periods achieves the required predecessor phase while preserving the two approaches. Let S be the finite set of realized grid points with both approaches, marked by phase. Every member has a predecessor in the subset of nonconstant points in S. At nonconstant points the forward operation is single valued on the circle, including when the result is zero. Its image from this strict subset would have to contain all of S. This contradicts finite cardinality because S contains a zero point. This treats m = 1 and k = 2 with only the two prime-run inputs. The density argument above also handles m ≥ b−1.

For full rational linear independence of 1, ρ and F(1/b), the remaining slopes in ρ = r + cF(1/b) have an odd prime in the reduced denominator of c. Division by that odd factor can give several forward states for a given sparse word. The deterministic-cycle step above needs a further argument in that case.

## Reproduce the checked parts locally

From the worktree root, use the pinned 4.36 build and a temporary object directory for the research modules.

```sh
lake build
out="$PWD/.lake/scratch/cross-base-state-check"
mkdir -p "$out/research"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in CrossBaseRelations CrossBaseIrrationalityTargets CrossBaseGridPeriod CrossBaseFiniteStates; do
  lean -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean" || exit 1
  "$(lean --print-prefix)/bin/leanchecker" -v "research.$m" || exit 1
done
```

The two supporting theorems report only propext, Classical.choice and Quot.sound. The declarations for irrationality in the targets file specify propositions. Closing them requires the connection between periodic states and the actual prime tails. In the prepared 4.33 environment, `bash research/external/check-shiu.sh` checks the earlier signed and two-scale obstructions with their prime-run hypotheses discharged.
