# A decreasing sequence from the original prime digits

Let dₙ be one when the nth odd prime is 3 modulo 4, counting from n=0 at 3. Write F(z)=Σ dₙzⁿ⁺¹ and ρ=F(1/2). For b≥4 define

D(b) = 2(b−1)/(b−2) · (ρ−(b/2)F(1/b)).

For every integer b≥4, D(2b)<D(b). At b=2ᵏ for k≥2, each D(b) is irrational, lies below one half, and converges to 2ρ−1 as k tends to infinity. These facts about real series are unconditional. An interpretation as a conditional density of first power failures also needs a splitting law on the eligible prime population. [Quartic population and hypothesis](quartic-nonresidues.md)

For a hand check, put E=2ρ−1 and U=bF(1/b)−1. The first two digits, at 3 and 5, are 1 and 0, so 0≤(b−1)U≤1/b. Expanding D gives

(E−1/b)/(b−2) ≤ D(b)−E ≤ E/(b−2).

The lower bound at b exceeds the upper bound at 2b if E>2/b−2/b². The latter expression is at most 3/8 for b≥4, since (b−4)(3b−4)≥0. The first four digits 1011 give E≥3/8; the digit at 19 is one, so the inequality is strict. The upper bound tends to zero. Irrationality at dyadic b follows by multiplying the signed-dyadic irrational value ρ−(b/2)F(1/b) by a nonzero rational.

The first 24 odd primes end at 97. Their digit numerators in bases two and four are 11750764 and 75888050902096. The remaining normalized tails lie in [0,1] and [0,1/3]. Thus

68053505983247/140737488355328 ≤ D(4) ≤ 4253345696817/8796093022208 < 1/2.

The finite certificate computes primality and the number of smaller primes at every position in Lean's kernel. [Prime certificate](CrossBaseBias.lean) · [Strict decrease and limit](CrossBaseBiasLimit.lean) · [Closed irrationality theorem](external/CrossBaseBias.lean)

### Reading the normalized truncation errors

Let Eₙ be the error after n digits, multiplied by 2ⁿ, including E₀=ρ. On |z|<1 the geometric average D(z)=(1−z)Σₙ Eₙ₊₁zⁿ is analytic and satisfies

z(1−2z)D(z)=(1−z)(2ρz−F(z)).

Thus D(1/b)=D(b) in the integer-radix notation above for every b≥3. The series itself defines the value at z=1/2. Its constant term is E₁=2ρ−1. At each degree n≥1 the coefficient is Eₙ₊₁−Eₙ=Eₙ−dₙ. Since 0<Eₙ<1, its sign is negative exactly when the odd prime of zero-based rank n is 3 modulo 4. For example, degree one reads prime 5 and has positive sign, while degree two reads prime 7 and has negative sign. The magnitude of every coefficient is less than one. Omitting all degrees from N onward incurs error at most rᴺ/(1−r) on |z|≤r<1. [Curve identity, sign decoder and uniform bound](CrossBaseErrorCurve.lean)

### Reading one value after a finite prime prefix

Fix any integer b≥4 and precision allowance ε>0. There exists a seed length S such that, for every N≥S, a candidate binary stream with the actual S-bit seed and a bias within 2^(−(1+ε)N) of D(b) must share the first N actual bits. In particular, two bias values in the same rational interval of that width satisfy the test. Knowing a dyadic cell with ⌈(1+ε)N⌉ bits of precision suffices. Equality of the full values determines the entire stream once the seed is supplied. The proof supplies existence of S; its numerical size remains unknown. The first bit always cancels between the binary and sparse readings, so even the true stream has a second representation when that bit can change. [Precision and exact seed recovery](CrossBaseBiasPrimeDecoding.lean) · [Rational measurement intervals](CrossBaseBiasDecoding.lean)

To check the separation, call the first differing zero-based index m. The binary expansions lie on opposite sides of a grid point a/2^(m+1), allowing equality at either endpoint. The two sparse tails still share the preceding m digits and differ by at most b^(−m). Hence the binary distance from ρ to that grid point is at most the bias difference plus (b/2)b^(−m). The established dyadic approximation bound for ρ makes this impossible at large m under the prescribed precision. For example, after the common prefix 10, the prime 7 has bit one while 100111… reads exactly 5/8. In the other direction, the prime 5 has bit zero and the candidate 11000… reaches the boundary 3/4. [First-difference inequality and first-bit cancellation](CrossBaseBiasSeparation.lean)
