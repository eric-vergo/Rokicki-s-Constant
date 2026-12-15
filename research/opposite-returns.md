# Binary returns with opposite signs

For $k≥1$, the [checked minimum](PrimeWordExtremal.lean#L70) is
$k+⌈\sqrt{2k-1}⌉$ distinct $k$-words. The two [returns](PrimeWordExtremalTargets.lean#L16)
in an arbitrary binary stream start and end at one common word. Other
visits may intervene. Count both endpoints, summing $1-2z_i$ up to
but excluding each right endpoint. One sum must be positive and the
other negative. Sharpness here gives no prime-stream upper bound.

## Equivalent graph problem

The following reduction is on paper. Use the binary de Bruijn graph
with $k$-word vertices and length-$(k-1)$ suffix-prefix overlap.
Minimize the vertex count of a strongly connected subgraph containing
two simple directed cycles whose mean first bits strictly straddle $1/2$.

The two closed walks share a vertex, so their union is strongly connected.
Splitting each walk into simple cycles preserves total weight and leaves
a cycle of the required sign. Conversely, join one root to each cycle
and back. Repeat the cycle enough times to dominate the connecting
paths. Concatenate the walks at the root and read off a binary stream
by appending the last bit of each successive vertex to the initial
word, then continuing arbitrarily. Adding all edges induced by the
chosen vertices preserves the property. Connectivity matters since
the two constant loops alone have opposite signs.

## Related results and the remaining distinction

* [Bochi and Zhang, Propositions 3.2 and 3.5, §§3.4–3.5 and Remark 3.6](https://arxiv.org/pdf/1501.00961v3#page=11)
  identify cycle extremals of normalized circulations and represent
  full-shift block distributions by de Bruijn circulations. Their
  $G_{k+1}$ has our vertex convention. This supplies the cycle-mean
  framework. The extra optimization here minimizes vertex support
  with two strict mean constraints and connectivity.
* [Creutz and Pavlov, p. 4 before Lemma 1.4](https://cs.du.edu/~rpavlov/DCRPdiscspec.pdf#page=4)
  give the same branching structure for a transitive subshift with
  factor counts $p(n+1)-p(n)=1$. Two paths go from the unique outgoing
  branch to the unique incoming branch, with a common path back.
  The [finite proof](PrimeWordLoopBinary.lean#L47) uses the observed
  walks and also needs opposite signs. Their [balance theorem, Theorem 4.19](https://arxiv.org/pdf/2308.14901#page=24)
  assumes an infinite minimal subshift with $\limsup p(n)/n<3/2$
  and bounds differences in occurrences of each fixed word in
  equal-length blocks. A single pair of walks has no such global
  hypothesis.
* [Rankin, abstract and Theorem 17 for trim pairs](https://arxiv.org/pdf/0906.1780v1#page=10)
  gives the Fine–Wilf agreement threshold $P+Q-\gcd(P,Q)$ for
  periods $P,Q$. Just below it, $(010)^\infty$ and $(01001)^\infty$
  agree for six letters, yet both period sums are $+1$.
  The [signed estimate](PrimeWordLoopWindow.lean#L56) uses more information.
  With $P+Q-r-1$ shared letters and period sums $F>0>G$, its proof bounds
  $P+Q≤QF-PG≤2⌊(r+1)^2/4⌋$ by shifting a rectangle of comparisons.

The focused search covered factor complexity, Rauzy and de Bruijn
cycles, binary discrepancy, balance and periodic overlap. I found
no direct derivation of the exact minimum from the results above.
This does not establish priority.

A follow-up is to retain the determinant for a prescribed separation
of cycle means. At the two-period comparison alone, a first-bit mean
difference $δ$ gives $QF-PG=2δPQ$, hence $4δPQ≤(r+1)^2$.
At a single branching vertex the two excursion means bracket every
closed-walk mean by length-weighted averaging. A sharp minimum with
prescribed separation would also need bounds on $PQ$ and matching
constructions.
