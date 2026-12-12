# Track 176 — A changing-ellipse sweep for no three in line

## Result and status

The **unrefereed computer-assisted lower bound** I obtain on the full Euclidean square grid is
$$
 C_{98}=\liminf_{n\to\infty}D(n)/n\ \ge\ \frac{276992615}{177209344}
 =1.56308131810476\ldots.
$$
In particular $D(n)\ge\lceil1.56308\,n\rceil$ for every sufficiently large integer $n$. The exact rational is the liminf guarantee. The argument does not give a practical starting $n$ or assert that the endpoint itself can be rounded up for every large $n$.

This exceeds the 8 December entry $310326058673/200000000000$ in [Tao's catalogue, 98a](https://teorth.github.io/optimizationproblems/constants/98a.html) by $99083426868203/8652800000000000$, about $0.011451$. The catalogue marks that entry pending verification. The comparison is to the displayed entry. Independent mathematical review and independent replay of this work are still needed before treating it as an established record.

The [proof](R2_PROOF.md) is self-contained apart from standard mathematical tools. Sections 1–8 audit and establish the compensated process. Section 9 treats all fixed residue systems. Sections 10–12 explain the explicit construction and interval coverage. Appendix A gives a second, finite-trial route. It orders the actual grid sites directly by the ellipse clock and needs no additional subdivision of the density cells. Appendix B proves a limitation of this particular optimization program. The [standalone checker](verify_r2.py) contains all integers for both certificates. The [numerical generator](search_r2.py) starts from a constant density. It is separate from the proof.

## How the construction works

The order matters because a new point is blocked by two points already chosen on its line. The proof compensates for that risk by increasing the chance of selecting surviving sites. If the total compensation grows too large the site must retire. The difficult part is showing that these retirements cost a vanishing fraction of the desired points.

I optimized a new symmetric $52\times52$ table and a clock with 29 shape values. Both coordinates run from 0 to 1. Put $S=x+y$ and $D=x-y$. Visit larger values of $r$ first, where
$$
 r=S^2+B(r)D^2.
$$
The positive function $B$ is piecewise linear in $r$ with knots at $(j/14)^2$. The sign of $S_X^2+B(r(P))D_X^2-r(P)$ tells whether $X$ precedes $P$. The contour through a pivot is an ellipse. Its aspect ratio changes as the sweep advances. Early contours near the high-density band are elongated along the negative diagonal. The late contours narrow toward the positive diagonal. A line through a pivot has at most one other intersection, so the two earlier tails can be found with rational arithmetic.

The shape and density were discovered from scratch. No entry of any previous numerical table is used as input or as a starting point. The mathematical antecedents are [agolkjaoi's compensated selection](https://github.com/agolkjaoi/no-three-in-line-lean/tree/99df04bcec54c1990710e7a7329bef9d997f5b95/docs/paper/481-phase/sections), the [quadratic wavefront of DualverseAI](https://rstation.ai/problems/no_three_in_line/papers/135) and [Prellberg's discrete sweep](https://arxiv.org/abs/2612.12629). The proof credits each where it is used. I make no priority claim for the underlying lifting method.

## What is certified

| Check | Result |
|---|---:|
| Sum of table integers, in units of $1/65536$ per cell | $276992615$ |
| Maximum density | $401731/65536$ |
| Maximum primitive line load through height four | $6815577/3407872$ |
| Upper bound for every height at least five | $401731/327680$ |
| Coefficient used for the upper enclosure of $1/(2\zeta(2))$ | $303964/10^6$ |
| Largest accepted box bound on the risk | $89058659397035657453/89060441849856000000$ |
| Uniform risk limit | $49999/50000$ |
| Risk after making the continuous order a finite schedule | $<99999/100000$ |
| Area counted with transpose multiplicity | $1$ |
| Tested boxes, up to transposition | $472772$ |
| Accepted boxes, up to transposition | $354783$ |
| Deepest subdivision within a density cell | $7$ |

The verifier bounds every pivot in the closed square, even if its density is zero. It checks each of the four angular charts over every slope. The first bin has a separate bound using adjacent rows. Every remaining bin uses an interpolation inequality with explicit corrections for changes in the order of the intersections. The repeated-type construction gives the same verification for every residue. No quadrature or numerical solver is trusted.

## Why the search stopped short of 1.57 in this family

The second exact certificate gives
$$
 \text{maximum mass in this fixed program}\ \le\ 78246850867/50000000000
 =1.56493701734.
$$
It applies to the same $52\times52$ partition and the same clock, imposing the risk test at **all** spatial positions and full line capacities. Entries may be arbitrary nonnegative real numbers. Transposition and type averaging show it applies also to asymmetric densities and identically ordered residue fields tested everywhere. It does **not** apply to other clocks, different partitions, schedules omitting risk tests on unused cells, staggered types, or the original problem's upper bound.

For each of 1105 pivots, a separate integer loop bounds average earlier lengths in each cell **from below**. The square inequality gives a linear inequality by Cauchy–Schwarz. Nonnegative multiples of those inequalities and 27 line inequalities cover the mass objective coefficient by coefficient. The verifier checks the prices, the directions and all the inequalities. This accounts for a gap below $0.00186$ between the construction and the family ceiling. Changing only these density entries cannot reach $1.57$.

## Search and residue tests

For a fixed clock each sampled risk is a convex quadratic in the density. I traced each chord through grid cells, differentiated its squared earlier mass, and solved successive quadratic programs using supporting planes for the square roots of risks. I penalized large steps and neighboring density jumps, then added pivots from finer grids where the trial solutions were closest to failing. The clock search used the derivative of the other endpoint and implicit differentiation of the pivot level. The final density pass starts from the constant $1.4$, holds the 29 optimized clock parameters fixed, and uses 20 updates. The worst-pivot search refines to 12 subdivisions per cell, with separate sampling for the supporting planes. The resulting integer table was regenerated byte for byte on this Mac. All search values were provisional until the exact covering computation.

I tested constant elliptical shapes, power clocks, moving and rotating the ellipse, several two- and four-corner orders, a more flexible contour depending on distance from the diagonal, nonuniform cell spacing, and finer grids up to 64 per side. The denser checks exposed peaks invisible on the search meshes. A very flexible contour could improve a sampled objective while making those peaks worse. The simple changing ellipse gave a practical exact replay.

For moduli $2,3,4,6$ I enumerated all primitive direction residues and computed the averages along their cosets. Respectively there are $3,8,12,24$ primitive direction residues and $3,4,6,12$ distinct cyclic subgroups. The checker verifies these counts and the averaging multiplicities. For a two-group partition, if a coset sees fraction $u$ of group 2, its chord is $(1-u)C_1+u C_2$. I averaged the squares over directions for each pivot type and retained the distinct resulting quadratic forms. I tried separate group weights with additive shifts of squared level, proportional changes of radius and shifts concentrated at the end. I also restricted the spatial support of the late group from the outset. The initial comparison involved 160 nonzero shift and partition choices on a small grid. Further tests allowed support deletion or restricted the late group to a prescribed region. These initial tests gave no clear gain over the common clock. Some used the most restrictive coset loads for all directions.

In a follow-up I split types by whether $i+j=0\pmod q$, using the actual coset fractions for each direction as derived in §9. The zero stripe uses the radius $\sqrt r$. The complement adds a triangular bump supported on $[0,0.4]$, peaking at $0.2$. Both order the resulting values from largest to smallest. Refitting the two densities with this small change near the end gave slight improvements on some small meshes for moduli two and three. The effect varied with the mesh and was too small to establish a stronger bound. These experiments give no certified maximum for any modulus. The final certificate uses identical fields for all types.

Under the deterministic lifting test, splitting one site's intensity between phases gives no extra credited mass. Earlier installments are credited by equation (2) even if the site later retires. Uncredited work can be discarded. Moving every site's credited work to its last credited phase leaves every earlier cumulative field unchanged or lower. Thus even a partial-credit schedule satisfying the test has a single-arrival replacement. Other probabilistic methods may permit different tests.

## Adversarial audit

### Analytic proof

* **Existence, simultaneous events and optional sampling.** R1's instruction to freeze before retirements needed justification. A left limit chosen after observing a jump is not automatically covered by optional sampling. The new proof constructs the process by marked Poisson proposals and deterministic first hits. It splits the product into a compensated martingale, a nonpositive integral and downward retirement jumps. At an intermediate observation keep every earlier retirement jump and omit only those at the stopping time itself. The stopped martingale still has mean zero. The saved pivot weight has no jump at a positive retirement. This covers hits on lines through the pivot itself.
* **Selection before saving.** Under the original measure a pivot can be selected or killed before its deadline. Both paths give zero terminal weight and are absent from its tilted measure. The exact loss in (2) is the unspent deterministic intensity times the saved weight. The log formula has a positive clock derivative, a halving jump on the first designated hit, and a self-rate correction counting the pivot once.
* **Mixed products.** A single mixed product with missing witnesses need not be a supermartingale. The weighted sum over every subset of witnesses has the required property. The proof checks empty and occupied ordinary and designated groups separately, including a half-loss as a genuine pair trigger. An internal cause zeroes the entire product just once. A missing witness on an occupied line kills any remaining shared roots. With no shared root the source exponent there is zero. Frozen pair terms cancel because every term uses the same fixed label union. The proof uses coefficient one when no two labels in that entire union share a designated line. Earlier retirement of an auxiliary root zeroes its term.
* **Incidences and repeated labels.** The determinant estimates exclude the baseline explicitly. Witnesses reused across factors are counted by the connected components of a graph with labelled ends. Witnesses cannot be active causes or either active root. All geometric tuples are fixed before the product estimate. The change to a pivot law costs a full $n^d$ in the global union bound. Choosing a large fixed moment still beats that factor.
* **Local clocks.** A separate test uses each phase mask throughout the process so there is no positive jump at a mask change. A first designated selection cancels its own halving under normalization. The bound $v_L\le2$ and $4\varphi(h)$ unoriented directions give the repeated-leaf estimate. Ordinary credit is bounded by integrating $-\dot r_L$ itself. Dividing by $r_L$ would be needed for $-\log r_L$ and would change the estimate.
* **Hazard and limits.** Repeated lines, shared designated connections between different factors, and all remaining tuples are handled separately. Absolute errors avoid dividing by a zero early hazard. The product rule uses the same pivot deadline at both endpoints. Choose a moment order first, then the credit floor, the designated directions and the auxiliary bounds, then let the grid grow. No moment-dependent constant is required to remain uniform across processes.
* **R1 geometry.** Rechecking the second intersection in its negative chart gives $x+2[(1-x)-s(1-y)]/(1+s^2)$, nonincreasing in $x,s$ and nondecreasing in $y$. Its clock bin width plus $4/G$ fits the stated shell. The signed density jumps must include both board edges. I reran the original checker and recovered its exact mass $6016057317/4000000000$, line bound $3898667453/2000000000$ and 35,665 accepted boxes. Its symmetry and integer line sweep are consistent with the scalar case of §9. For its explicit loss estimate, $7996\cdot32\le2^{18}$ and $(7997/7996)^{7996}\ge 2$ give the factor $2^{-32}$. Bernoulli's inequality with $m=2^{18}$ gives $(1-(m+1)^{-3})^{\binom{m+1}2}>1/2$. This confirms the stated $2^{-31}$ bound on the fractional loss. The original finite-sieve parameters also meet the [stated hypotheses of Theorem 1.1](https://raw.githubusercontent.com/agolkjaoi/no-three-in-line-lean/99df04bcec54c1990710e7a7329bef9d997f5b95/docs/paper/481-phase/sections/01_overview.tex). Neither R1's numerical table nor its alternate reduction is needed in the present proof.

### Interval and arithmetic checks

* **Missed peaks.** Searching only pivots or cell centres overestimated feasible mass. I added denser search pivots, then required a gap-free cover by closed dyadic boxes. The detector fails on an unresolved unit box. Transposed copies are counted exactly once.
* **Tangencies, seams and ties.** All four charts use two tails with the cuts in either order. The proof treats coincident event swaps by sorting the entire tied group and bounding all intermediate changes. The implementation widens the possible row and column range at grid ties. Near-zero slopes have a separate full-row cap.
* **Interpolation direction.** Rounding crossings independently is safe but very expensive. The new upper bound interpolates in $1/s$ and corrects nonlinear root motion and downward bends. Taking a minimum with a cap separately at each spatial corner could underestimate a convex combination. The implemented cap decision is common to all four spatial corners. In a trial acceleration I also caught clipping of individual vertex errors. I replaced that shortcut with a common fallback for the whole bin and reran the covering calculation. The grid-edge corrections now retain eight distinct costs before applying that fallback. The family ceiling uses inward cuts, signed lengths and a lower bound for $1/(2\zeta(2))$. The directions of all rounding steps are specified in the proof.
* **Independent computations.** Python sorts line events and integrates the gaps. The C loop merges edge crossings and caches equal corner coordinates across adjacent boxes. The mandatory sampled comparisons include unit ticks, coarse cells, both reflections and spatial boundaries. The dual loop is cross-checked against separate Python column enumeration. I also checked the line sweep by sorting all edge intersections for primitive heights through seven, and solved the clock equation with rational numbers at 2,500 additional points. These agreed with the exact line maximum, the tail bound and the clock floors.
* **Negative controls.** The checker must reject a negative density, an altered mass, a non-nested clock, line load equal to two, a uniform $3/2$ field, a one-percent inflation and a misaligned box. For the two risk cases it also proves a violation independently from below on the positive rays at the origin. A large interval overestimate alone would not demonstrate a true violation. No correctness check depends on Python assertions.
* **Integer sizes.** I replaced an overly small draft estimate of the quotient before clipping in (15) with an explicit bound below $2^{35}$. The C operation already uses a 128-bit numerator and a 64-bit quotient. The checker now also evaluates the size bounds in §12 using arbitrary-precision integers.

## Replay

Run `python3 -B verify_r2.py` from this folder with Python 3.10 or later. All data and the optional C99 accelerator are embedded. The default uses the system C compiler with signed 128-bit integer support and eight local worker threads. `R2_THREADS` changes the thread count. `R2_PURE=1` selects the much slower Python reference. No network, external table, numerical packages or optimization run are needed for verification. The default checks 80 true interior rays by rational substitution. Set `R2_STRESS=1` for 2,800 such rays of the certified field and 2,400 more on deliberately irregular fields and clocks.

I used Python 3.14.9 and Apple Clang 21.0.0 on an arm64 Mac. The default replay completed in 1 minute 46 seconds. A separate run with `R2_TRAP=1 R2_STRESS=1 R2_THREADS=7 python3 -BO verify_r2.py` completed in 3 minutes 28 seconds. This enables Clang's undefined-behavior traps and disables Python assertions. Both runs passed both certificates and all seven negative controls with identical cover totals. The second checked 5,200 interior rays. An additional randomized comparison on twelve irregular fields and clocks gave agreement on 360 more boxes and 72 more dual rows. After adding the integer size precheck I also ran `python3 -ISBO verify_r2.py` in 2 minutes 29 seconds. This isolated run disabled site packages and assertions and recovered the identical cover, line peak and price sum. The full cover used the C accelerator in all three runs. I did not replay the entire cover in pure Python.

For numerical discovery only, run `python3 -B search_r2.py` with NumPy, SciPy and a C++17 compiler. I used NumPy 2.4.6 and SciPy 1.17.1. The default run fixes the retained clock, starts the density uniformly at $1.4$, and prints a table candidate. Use `--joint` to explore a fresh clock from circular contours on a smaller grid and then refit the density. The alternative clock search was also run, using the circular initialization followed by a small-grid density fit. Use `--residues` for the separate stripe comparison on a $10\times10$ grid. That option uses a sparse array of earlier chord lengths for each of the two orders and prints only sampled results. A new search can give different numbers. In particular a new clock invalidates the associated dual prices. The exact checker is authoritative.

The final scripts have the following SHA-256 digests.

| File | SHA-256 |
|---|---|
| `verify_r2.py` | `4cd17a6f93c318e1da9f44ec9c6f82802e68b3daad870d82043ff90850bd7b9d` |
| `search_r2.py` | `e15ed830971f970fa73d825322a72e87c04a17602ef684950a7e55fd01c5a1cd` |

The arithmetic certifies the finite inequalities assuming the mathematical enclosure proof. The written lifting argument and that enclosure still need outside scrutiny. No Lean formalization, publication or external submission was made.
