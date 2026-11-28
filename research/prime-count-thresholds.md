# Prime counts at bit thresholds

Write the primes as \(p_1=2,p_2=3,\ldots\), set \(S=\sum_{n\ge1}p_n/2^n\), and let \(S_k\) retain the initial prime 2 and replace each odd prime by its least nonnegative residue modulo \(M=2^k\). For \(k\ge1\) put \(a_j=\pi(jM)\), counting all primes up to and including \(jM\). With \(\rho_k\) the binary reading of bit \(k\) of the odd primes in order, starting at \(3\) with weight \(1/2\), the two exact identities are

\[
 S-S_k=M\sum_{j\ge1}2^{-a_j},\qquad
 \rho_k=2\sum_{j\ge1}(-1)^{j+1}2^{-a_j}.
\]

The omitted contribution of an odd prime counts the multiples of \(M\) below that prime. For the threshold \(jM\), the contributing prime weights start with \(2^{-(a_j+1)}\) and sum to \(2^{-a_j}\). The prime 2 needs separate care at \(k=1\). The project defines its contribution to every section to be exactly 1, independently of the odd-prime residues. Thus it contributes no omitted mass. Subtract the formulas for two consecutive sections to obtain the alternating identity. The positive series is summable, so the alternating one converges absolutely.

For a finite check take \(k=2\) and retain the primes through 13. The thresholds 4, 8 and 12 have prime counts 2, 4 and 5. Their finite column masses are \(15/64,3/64,1/64\). The omitted sum is \(4(15+3+1)/64=19/16\). The second bit of the odd primes 3, 5, 7, 11, 13 gives 0, 1, 1, 0, 1, whose binary prefix is \(13/32=2(15-3+1)/64\).

The declarations are `positiveThresholdIdentity` and `alternatingThresholdIdentity` in `research/PrimeCountThresholds.lean`. The prepared external check includes both modules via `bash research/external/check-shiu.sh`. These identities establish the full infinite sums. Higher-order relative errors require further estimates for prime counts between consecutive thresholds.
