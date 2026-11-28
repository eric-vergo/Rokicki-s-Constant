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
