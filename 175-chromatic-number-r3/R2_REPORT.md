# Track 175 · Stage 2 results

12 December 2026

**The strongest proposed result is that nine measurable colors cannot cover three-space even up to a null set.** Combining it with the [ordinary-to-measurable transfer of Koshelev, Kupavskii and Voronov](https://arxiv.org/abs/2610.18907) gives $\chi(\mathbb R^3)\ge10$. This is a new research argument for review. The computations check its finite steps. The measure theory, topology and geometry are written proofs. There has been no independent peer review or formal verification of this argument, and I do not make a priority claim.

**The density calculation crosses one eighth.** The two integer checks establish the certificate inequalities for $m_1(\mathbb R^3)\le1241/10000=0.1241$. This alone excludes eight measurable classes. It is independent of the proposed nine-class obstruction and the spatial transfer.

| Question | Outcome | Evidence |
|---|---|---|
| Can an independent set on the direction sphere cover one sixth? | Yes, even more than 23.67%. The upper bound here is 24.63%. | [Construction and moments](SPHERE_PROOF.md), [stronger upper bound](BISPECTRUM.md) |
| Are six measurable colors on that sphere impossible? | **Unresolved.** I obtain $6\le\chi_{\rm m}(S^2)\le8$, several stronger restricted exclusions and exact feasible data for the coupled six-color relaxation. | [Five-label exclusion](FIVE_PROOF.md), [eight-label construction](SPHERE_PROOF.md), [six-label data](sphere_six.json) |
| Can one get ten spatial colors without resolving this sphere question? | Proposed proof via additional constraints on how a spatial coloring restricts to the sphere. | [Proof guide](TEN_PROOF.md), [second route](OPEN_PROOF.md) |
| Can a weighted drawing force ten? | The stated criterion fails for **all** drawings with at most 14 vertices in the main replay. The [nine-site argument](NINE_SITES.md) extends this to 15. | [Proof](WEIGHTED.md), [eight-point data](weight8.json) |
| Is the 583-vertex golden graph six-colorable? | **Yes.** All 5,478 edges checked, zero conflicts. | [Assignment](golden_six.json), [exact reconstruction](graph_check.py) |

## 1. The ten-color argument

A coloring of the surrounding space imposes more conditions than a coloring of a sphere in isolation. If several colors meet along a connected set, a sphere that cuts across that set excludes all those colors near its center. The side of the cut matters. For a hypothetical nine-coloring, these restrictions leave just four possible arrangements at one carefully chosen point. The arguments in the last step use the sides of the cuts to rule out all four.

### What the argument needs

[The proof guide](TEN_PROOF.md) links the individual steps. A shorter way to review the argument is to read [the proof using open regions](OPEN_PROOF.md) together with the cited geometric calculations. It allows arbitrary gaps in the open regions as long as their union is dense.

1. For a measurable covering of full measure choose minimal closed supports that still allow such a covering. Their interiors are independent open classes with dense union. This part uses compactness of the operator averaging over unit neighbors, forced choices, and exclusion of a trace coordinate against the ambient coloring. See [the support proof](REGULARIZATION.md), [the extension to space](COMPONENTS.md) and [the trace proof](TRACE_PROOF.md). The argument for sets with the Baire property can start directly with open representatives.
2. On the unit sphere, five open independent colors with dense union would force a square or a pentagon of label pairs with a connected continuation through the same point for **every** edge. The finite chain and degree argument is in [Sections 4–6 of the component proof](COMPONENTS.md). The square fails by [the local square argument](SQUARE_PROOF.md) based on [Pelleriti](https://lemmata.iol.berlin/three-space-nine). In the pentagon case a corrected integer index has to advance at least two per step. Its growth rate would instead give $5\arccos(1/3)/\pi<2$. The alternative [measurable proof](FIVE_PROOF.md) tracks the sides of circles about density-one witnesses. Neither route assumes that rainbow circles are absent.
3. For nine open spatial classes, examine triples of labels at a point. The five-label exclusion on the sphere implies that every four-label subset contains the entire palette on some regular patch of the sphere of directions. [The link proof](SPATIAL_LINKS.md) gives the finite search and the geometric implications. Two exhaustive implementations visit 4,775 and 44,729 partial lists respectively. Both give 72 terminal surfaces, uniqueness of the local cycle, and the same surviving cases. The first uses relabeling to reduce the search. The second avoids early isomorphism pruning. A degree-one chain in a cube forces one point with all its required connected sets simultaneously. At this point the inside and outside of the unit sphere supply two choices in almost every direction, or on a dense open domain in the second proof. If they both belong to the link, they form a nonedge pair. After using these restrictions only four cases remain.
4. The octahedron has three exterior colors and three geometrically restricted colors. [The great-circle argument](ANCHOR_PROOF.md) and its [open-set version](OPEN_ANCHOR.md) compare integer lifts of the exterior labels at two equatorial neighbors. A crossing between the two resulting regions requires contacts of the other colors. [The octahedral calculation](OCTA_PROOF.md) forces four contacts, then contradicts the angle and distance inequalities at opposite contacts. For the other three cases see [the two larger suspensions](PYRAMID_PROOF.md) and [the ordered-chord argument](FACE_PROOF.md).

The two routes share several arguments, especially the finite search and the last geometric contradictions. They do not constitute independent external validation. In particular the step from local contacts to a single center with all the required continuations, and the crossing arguments in the octahedral case, deserve separate expert scrutiny.

### External dependencies and scope

[Pelleriti's December 5 theorem](https://lemmata.iol.berlin/three-space-nine) gives nine. I checked the statements and local hypotheses used here, including the displayed Lean statement for the square, but did not rebuild the Lean project. [Pokutta's December 7 comparison](https://lemmata.iol.berlin/three-space-color-bounds) would give ten from a proof that the unrestricted measurable sphere requires seven. The five-color exclusion alone gives only nine through that comparison. **This report does not supply the seven-color premise.** The proposed ten-color proof uses the spatial restrictions in steps 3–4 directly, without invoking the comparison or the weighted drawing criterion. The written almost-everywhere exclusion of nine needs no transfer. For arbitrary proper colorings of all of space the external input is the transfer in the opening paragraph. Together with the published upper construction this would leave the ordinary and measurable chromatic numbers equal and between ten and fifteen. No 14-color construction or explicit finite ten-chromatic example was found.

## 2. What the sphere calculations show

### Density of one color

Four patches attached to a regular tetrahedron give
\[
  0.236780515 < 2-\frac9{2\pi}\arccos(1/3)
  \ \le\ m_1(S^2)\ \le\ \frac{2463}{10000}=0.2463 .
\]
Each patch is a spherical Reuleaux triangle. Both the within-patch and between-patch inequalities are strict for the open sets. Arithmetic enclosures of the area use alternating series, without trusting a trigonometric library. Even three open equatorial caps already give more than one fifth. This rules out the proposed $1/6$ density route decisively.

The upper calculation uses the discrete harmonic spectrum on $S^2$. At an occupied pole the entire latitude at height $1/2$ is empty. The stronger program compares the full and conditional Gram matrices at each longitude frequency and equates harmonic triple moments under all permutations. A nonnegative squared smoothing kernel supplies additional three-point inequalities. Squared test fields on vacant equilateral triangles give another set of Gram constraints. The [main checker](bispectrum_check.py) and [second implementation](bispectrum_replay.py) both accept the [stronger certificate](sphere_triples.json). They check 62 positive matrices, 2,825 symmetric triple moments, 332 Boolean assignments, degrees zero through 36,500 and the infinite tail. A simpler [two-point certificate](sphere_upper.json) gives $2577/10000$.

### Coupled colors and the limits of the relaxation

[Sections 3–4 of the sphere note](SPHERE_PROOF.md) give the full five types of joint label probabilities and the two matrix inequalities after label permutation symmetry. The six-label witness uses nine free heights and the forbidden height, with spectrum through degree 52. It satisfies 132 unordered triangle tests, 277 continuous polynomial tests and 34 strict matrix tests, with the remaining modes covered analytically. The five-label witness also passes on seven free heights and the forbidden height, through degree 46. These are exact rational feasible points at those heights and **all** azimuths. There is no claim of optimality at those truncations or feasibility for arbitrarily many heights. The five-label example is a useful control since the geometric proof excludes a real coloring. A nonconstant indicator cannot actually have finite harmonic support on the connected sphere.

### Primal search and geometric restrictions

I tested six-label layouts with three or four components per label, using deformations of spherical Voronoi polygons. The separated-piece proof also covers pairs of antipodal caps. The numerical search used 250 starts for each of the component counts 444444, 444443, 444433, 444333, 443333 and 333333. The digits give the number of pieces per color. These searches found no witness. The following conclusions rest on written arguments and exact checks.

* An explicit orbit of 24 sites gives eight Borel colors even for all chord lengths in $[23/25,1133/1000]$. The [site and cell check](eight_check.py) works with integer vectors. The [tiling theorem](TILING_PROOF.md) proves optimality of eight for separated disk tilings if either inequality is strict or if all junctions are trivalent. It allows curved boundaries. A weaker [cover theorem](SPHERE_COVERS.md) applies also to overlapping convex patches.
* Six arbitrary labels cannot avoid **any positive interval** around the unit chord. This is equivalent to the [closed independent cover obstruction](SPHERE_INTERVAL.md). The [polygon proof](POLYGON_PROOF.md) and [open-circle proof](CIRCLE_COVER.md) strengthen this to the case of six independent open colors meeting every unit-neighbor circle on a dense subset. In particular a coloring by countable unions of spherical polytopes cannot give six. The proofs use a signed version of the two-circle method of [Voronov](https://arxiv.org/abs/2304.10163). The final 60-point obstruction uses four positive matrices and a checked strictly negative sum $-8312122038588885/2097152$ in [map_check.py](map_check.py).
* [The large-interface argument](CURVED_PROOF.md) allows a near or far comparison between repeated components. [The multiplicity argument](MULTIPLICITY.md) forces at least four essential supports to meet somewhere in any hypothetical measurable six-coloring. [The extremal argument](EXTREMAL.md) constrains the missing arcs in this case. [The contact analysis](CONTACTS.md) shows that close complementary triple centers with actual continuations require exact circular edges. Isolated multiple contacts and arcs of uncolored points in a dense open assignment remain serious exceptions. I have not eliminated all such possibilities.
* The auxiliary [three-color transport proof](THREE_OPEN.md) also determines the sharp three-color threshold for symmetric equatorial bands, with exact comparisons checked by [transport_check.py](transport_check.py).

### Weighted drawings

In the version of [Pokutta's article](https://lemmata.iol.berlin/three-space-color-bounds) reviewed here the weighted criterion is Theorem 12. The desired inequality is strict. The obstruction in [WEIGHTED.md](WEIGHTED.md) treats arbitrary positions and nonnegative weights. Two radial positive definite functions reduce the seven-point estimate to explicit distance inequalities and 7,547 cases of long-edge graphs. For eight points I used spherical harmonic matrices about each point and separate estimates for a distinguished triple. The [eight-point replay](weight8_check.py) verifies the polynomial bounds on 194 and 1,068 pieces, including clipped boxes and degenerate triangles after clearing denominators. These yield the obstruction through 14 vertices. A failed drawing on 14 vertices cannot be used to dismiss the criterion for all sizes.

## 3. Spatial density

The improvement uses the full geometry of a triple. An occurrence with side lengths $r_i,r_j,r_k$ can be viewed from any of its three vertices. Averaging over translations and rotations makes the three expressions for its mass identical. The dual program links the corresponding angular matrices, instead of paying a separate error for each view. I added four-site Boolean cuts, an empty derivative row on the unit shell and positive matrices controlling even and odd high degrees. The derivative step uses compact inner approximation **before** periodization, so each periodic test set has an actual empty annulus of some positive width. The width may tend to zero in the approximation.

The [proof and arithmetic estimates](DENSITY_PROOF.md) give the normalization, signs, all types of multipliers, continuous-frequency estimates and the actual replay sizes. [The new data](record.json) are separate from [the original Stage 1 data](strong.json). Numerical optimization is only a way to find the integers. In particular floating-point semidefinite feasibility and sampled minima are insufficient. Some candidate data sets with attractive sampled values failed at other frequencies and were discarded.

The [primary program](harmonic_check.py) and the [independent program](independent.py) each prove positivity over the entire half-line. The second imports no project code. It uses rational elimination, a generating-function bound for angular recurrences, outward dyadic bounds for exponential and Bessel values, and a centered interpolant with a different mesh and basis. This is independence of implementation by one author. It is not a separate third-party review of the analytic reduction.

The [Stage 1 audit](AUDIT.md) found no error in the original $279/2000$ proof. The repeated-index loop has the right factor of two. At scale $2D\,\mathrm{RND}$ a diagonal needs two copies, including the two uncertainty debits. At distinct indices two half entries pair with the two equal off-diagonal entries and each endpoint pays one half of the bound. I checked the small-argument series, threshold at 1, high-precision rotations, branch-dependent recurrence scales, interpolation inverse and lower Bernstein coefficients. In the derivative estimate Cauchy–Schwarz costs at most $1/\sqrt{(2a+1)(17-2a)}$ at split $a,8-a$. Replacing that factor by one is conservative. The original isolated audit import was a real reproducibility bug and has been fixed.

Eight times the new bound is $0.9928<1$. Subadditivity on every large box rules out a measurable cover by eight independent sets, even if a null set is left over. The density proof does not exclude nine. That would need a strict bound below $1/9$ by this counting argument alone.

## 4. The golden graph is satisfiable

The discovery run used six solvers. I pinned a four-clique, fixed the order of the two remaining names on an initial segment, and used a residual symmetry of the clique. CaDiCaL 3.0 found a model at 31.765 seconds, with 8,281 restarts, 284,609 conflicts, 895,367 decisions and 83,193,989 propagations. The portfolio finished at 34.512 seconds. The winning encoding had 3,532 variables and 33,597 clauses. It did not require at-most-one clauses for a vertex. Selecting any one true color per vertex preserves all edge prohibitions. The search did not approach the 14-minute cap.

The proof of satisfiability depends only on the [new color list](golden_six.json) and the exact reconstruction from [the geometry note](GEOMETRY.md). The verifier regenerates the 108 unit vectors, the sorted 583 vertices and every unit edge in the quadratic integer coordinates, then checks the 5,478 color comparisons. The old five-conflict assignment is still read and checked as a historical sample. A six-color witness rules this graph out as a seven-chromatic example. It does not show that six colors are necessary. There is no unsatisfiability proof to log or critical core to prune.

## 5. Reproduction

Run these commands from this directory. The programs also locate the data relative to their own file paths.

~~~sh
python3 -I verify.py
python3 -I independent.py
python3 -I audit.py
python3 -I bispectrum_replay.py
python3 -I -B weight9_check.py
~~~

* [verify.py](verify.py) replays the Stage 1 checks and the Stage 2 certificates, including both link enumerations and both sphere triple checks. The printed density and graph outputs refer to actual stored data. The programs for the chromatic arguments check the finite cases identified in the proofs.
* [independent.py](independent.py) checks the original and new primary spatial density certificates independently. The [sphere replay](bispectrum_replay.py) is separately runnable.
* [audit.py](audit.py) exercises exact threshold cases and deliberately corrupts inputs. A printed rejection there is expected. It also compares independently derived coefficient arrays, including a separate example with reversal, wave and background terms.
* All five use only the Python standard library. The optional experiments in the omitted discovery directory are for discovery. The exact replays need no optimizer, SAT solver, downloaded mathematical library, Lean installation or network connection.

## 6. Adversarial self-audit

**Quantifiers.** An assignment almost everywhere on the sphere need not cover even one prescribed circle. A dense open set can also miss a whole circle. The first route chooses good samples by Fubini, takes weak limits successively, and uses the actual law of two successive neighbor points. A product of two simultaneous weak limits is not justified in general. The open route uses closed incidences and explicitly excludes a continuum of poles with a missing open patch. Neither route turns dense coverage into full measure.

**Moving from local to global.** Existence of a triple at many nearby points need not supply a connected set through any prescribed one. I did not assume a finite number of singular centers or trivalent boundaries. The two degree arguments track which side of witness spheres a center lies on or which component contains it. They separate isolated centers from accumulation points. The open route retains the actual component record of an entire facet. Remembering only the vertex labels would not justify cancellation of the deformed cones.

**Final obstructions.** Isolated contacts at exact distance one cannot simply be perturbed away. The octahedron proof counts zero points of oriented supports, treats the one-contact tilt separately and uses weak distance comparisons before deriving strict ones. The pentagonal argument addresses both zero and nonzero winding on a small circle. The face argument moves the entire compact test arc away from the finite exceptions. In the separate six-label sphere problem, opposite marks on an exact circular boundary do cause a real limitation. This is why the contact and multiplicity results have restricted conclusions.

**Numerical and algebraic failures.** The spatial checker charges the signed triple balance before removing the triple variables. It checks all intermediate degrees before using parity matrices and proves a uniform tail. The continuous part includes the origin, the small-argument branch, grid joins and a verified overlap with the analytic tail. The sphere checker deals explicitly with unequal and repeated harmonic indices, the untruncated empty latitude coordinate, and the full tail of the associated Legendre values. The mutation tests include a one-unit failure of a balance, a wrong parity, a zero pivot, malformed derivative data, singular wave weights, impossible three-direction Gram data and negative smoothing multipliers. Both sphere checkers reject these last invalid localized tests even at degenerate directions. A successful numerical solver status is never used as a proof.

**Limits of the conclusions.** The finite checks are not a formalization of the written chromatic arguments. No claim is made of a verified new world record, an exact value for either density, an unrestricted seven-color lower bound on the sphere, a six-color construction there, or an explicit finite graph requiring seven spatial colors. See the preprint for the literature comparison.
