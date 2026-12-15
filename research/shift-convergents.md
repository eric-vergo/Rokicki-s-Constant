# A signed binary shift test for the original value

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

For $1≤a≤D$ write $D=2^n q$ and $a=2^k u$ with $u,q$ odd. Set
$t=n-k$. The [residual identity](ShiftConvergent.lean#L12-L24) is

$$R=|Dρ-a|q/2^k=q^2|2^tρ-u/q|.$$

Fix $η>0$. The [reduction theorem](ShiftReduction.lean#L41-L71) proves
that arbitrarily large $D$ with $R≤D^{-η}$, allowing unreduced input,
are equivalent to arbitrarily large **reduced** $D$ with this bound
and $u/q$ an ordinary continued fraction convergent of $2^tρ$. Indeed
common scaling by $g$ multiplies $R$ by the square of the odd part of
$g$. Reduction can only improve the bound. Bounded reduced denominators
give finitely many strictly positive residuals by irrationality.
For reduced pairs $\min(n,k)=0$, $\gcd(u,q)=1$ and
$D=q2^{\max(t,0)}$. Both exponents are at most $⌊\log_2 D⌋$,
including the negative shift case since $2^k≤a≤D$.
[Legendre's criterion](ShiftConvergent.lean#L26-L40) forces the convergent
when $D^η>2$. The strict cutoff need only hold eventually.

The [native implication](external/ShiftConvergent.lean) proves that such
unbounded hits for one fixed $η>0$ imply transcendence of $ρ$.
**Unbounded occurrence is open.** The [split test](WideOrderTargets.lean#L20-L30)
with fixed $ε,η$ imposes *both* error $≤D^{-1-ε}$ and
$q/2^k≤D^{ε-η}$. Their product after multiplying by $D$ gives the
residual bound. A hit alone need not meet a prescribed split.
For example $5/7$ at $η=1/100$ qualifies since the 24-bit prefix
$11750764$ gives $0.700<ρ<0.701$ and $R<0.7<7^{-1/100}$. It fails the weight budget at $ε=1$.

## Checking finite heights

For any open bracket of $y=2^tρ$ with endpoints $A/b,C/d$,
$0<b<d$ and $|bC-Ad|=1$, the [three-candidate theorem](ShiftBand.lean#L51-L81)
covers all reduced fractions with $b≤q<d$ and $q^2|y-u/q|≤1$.
Test $A/b$ and $(C-jA)/(d-jb)$ for $j=1$ and $j=⌊(d-b)/b⌋$
when positive, filtering by the denominator interval.
Thus even when $D^η≤2$, no scan over a large partial quotient is needed.

The [CLI](check-shift-convergents.py) inverts an open interval from the
first prime digits. It checks the determinant and both endpoint bounds
for each bracket. If a quotient is ambiguous, its minimum can suffice
for a final bracket with $d$ above the cap. Otherwise the CLI reports
the uncovered denominators. For rational $η=m/l$ it bounds $R^l D^m$
by integer arithmetic. Unresolved comparisons appear under `undecided`.
Either kind of incomplete coverage gives `complete=false` and exit 1.
The finite implementation is tested separately from the Lean proofs.

```sh
python3 -I -B research/check-shift-convergents.py --height 18446744073709551616 --eta 1/4
python3 -I -B research/check-shift-convergents.py --height 18446744073709551616 --eta 1/100
python3 -I -B tests/test_shift_convergents.py -v
```

Both runs cover $1≤D≤2^{64}$ using 259 digits, all 129 shifts
from $-64$ through $64$, 2,573 brackets and 1,683 surviving candidates.

| $η$ | Negative shifts | Zero | Positive shifts | Total | Outside ordinary convergents of $2^tρ$ |
|---|---:|---:|---:|---:|---:|
| $1/4$ | 12 | 1 | 12 | 25 | 0 |
| $1/100$ | 436 | 11 | 483 | 930 | 108 |

At $η=1/4$ the largest hit is $67750501/96731136$ with $t=18$,
$q=369$ and $4301091433<10^{12}R<4301091434$.
At $η=1/100$ a convergents-only search misses both $23/32$ at
$t=5$ and $4096/5849$ at $t=-12$. The [controls](../tests/test_shift_convergents.py)
compare all reduced pairs through 256 for five exponents, check every
reported large-run hit and its convergent flag using 300 trial-division
digits, and exercise ambiguous prefixes and the exact Legendre boundary.
