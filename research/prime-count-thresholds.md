# Prime counts at bit thresholds

Write the primes as \(p_1=2,p_2=3,\ldots\), set \(S=\sum_{n\ge1}p_n/2^n\), and let \(S_k\) retain the initial prime 2 and replace each odd prime by its least nonnegative residue modulo \(M=2^k\). For \(k\ge1\) put \(a_j=\pi(jM)\), counting all primes up to and including \(jM\). With \(\rho_k\) the binary reading of bit \(k\) of the odd primes in order, starting at \(3\) with weight \(1/2\), the two exact identities are

\[
 S-S_k=M\sum_{j\ge1}2^{-a_j},\qquad
 \rho_k=2\sum_{j\ge1}(-1)^{j+1}2^{-a_j}.
\]

The omitted contribution of an odd prime counts the multiples of \(M\) below that prime. For the threshold \(jM\), the contributing prime weights start with \(2^{-(a_j+1)}\) and sum to \(2^{-a_j}\). The prime 2 needs separate care at \(k=1\). The project defines its contribution to every section to be exactly 1, independently of the odd-prime residues. Thus it contributes no omitted mass. Subtract the formulas for two consecutive sections to obtain the alternating identity. The positive series is summable, so the alternating one converges absolutely.

For a finite check take \(k=2\) and retain the primes through 13. The thresholds 4, 8 and 12 have prime counts 2, 4 and 5. Their finite column masses are \(15/64,3/64,1/64\). The omitted sum is \(4(15+3+1)/64=19/16\). The second bit of the odd primes 3, 5, 7, 11, 13 gives 0, 1, 1, 0, 1, whose binary prefix is \(13/32=2(15-3+1)/64\).

The declarations are `positiveThresholdIdentity` and `alternatingThresholdIdentity` in `research/PrimeCountThresholds.lean`. The prepared external check includes both modules via `bash research/external/check-shiu.sh`. For each fixed positive integer \(h\), both remaining sums, starting at \(j=h\) and orienting the alternating sum with positive first term, are asymptotic to \(2^{-a_h}\) as \(k\) tends to infinity. The declarations are `positiveThresholdRemainders` and `alternatingThresholdRemainders` in `research/PrimeThresholdRemainders.lean`.

To bound the error, write \(f(j)=2^{-a_j}\) and \(T(h)=\sum_{j\ge h}f(j)\). The prime number theorem gives at least two primes between \(x\) and \(2x\) for every sufficiently large \(x\), so \(f(2j)\le f(j)/4\) uniformly in \(j\ge1\) for large \(k\). Pairing even and odd indices gives \(T(2h)\le T(h)/2\), whereas the first \(h\) terms sum to at most \(hf(h)\). Thus \(T(h)\le2hf(h)\). The prime number theorem also gives \(a_{h+1}-a_h\to\infty\), so \(T(h+1)/f(h)\to0\). The same bound controls the absolute error of the alternating sum. In particular the second correction for \(S-S_k\) is asymptotic to \(M2^{-\pi(2M)}\), and that for \(\rho_k\) to \(-2\cdot2^{-\pi(2M)}\).
