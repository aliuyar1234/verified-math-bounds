VERDICT_CLAIM_A_DENSITY = SOUND (NO ERRORS FOUND)

VERDICT_CLAIM_B_CHI10 = SOUND (NO ERRORS FOUND)

# Track 175 independent referee audit

12 December 2026 · [Stage 2 report](R2_REPORT.md) · [Density proof](DENSITY_PROOF.md) · [Nine-class proof guide](TEN_PROOF.md)

**A.** I find the bound $m_1(\mathbb R^3)\le1241/10000$ supported. The argument bounds upper density in translated large cubes. Eight such classes cover at most $1241/1250=0.9928$ in the upper limit. This proves $\chi_m\ge9$ without the spatial topology or any transfer theorem.

**B.** I find the exclusion of nine measurable classes covering a conull set supported independently of A. My decisive route uses minimal closed supports, the dense-open proof and the component argument. The transfer to $\chi\ge10$ uses the matching finite-color theorem of Koshelev, Kupavskii and Voronov (KKV), with its external planar rigidity input. The distinction between almost all **points** and almost all **edges** is essential. I checked the theorem statements and how the reduction treats both qualifications in [KKV, §§1–7](https://arxiv.org/pdf/2610.18907) and the [referenced rigidity theorem](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/spectral.tex).

These verdicts are a referee assessment of the supplied arguments. I found no outstanding proof obligation that changes either conclusion. B carries greater residual review risk, concentrated in the simultaneous-continuation and arc-crossing arguments. I did not formalize those arguments, rebuild external Lean projects, independently prove the planar rigidity theorem, or assess priority. The code checks finite parts of B. A large portion of B is mathematical reasoning outside the programs.

**Reading guide.** Sections 2–3 cover the density proof. Sections 4–9 cover the measurable obstruction. Section 10 checks the ordinary transfer. Section 11 lists replay results, corruptions and hashes. The appendix contains two runnable checks.

> Publication note. This is an independent AI audit. Its hashes refer to the original review inputs. The distributed notes use portable links. The report now gives the sharper 24.63% spherical bound and lists both additional replay commands. See SHA256SUMS for the release hashes.

## 1. Scope and proof dependencies

I followed the dependencies beyond the four named notes. In particular [GEOMETRY.md](GEOMETRY.md) deals with special prisms, finite graphs and a construction giving a lower bound on density. Its FCC projection bound is strict for the open pieces, and its volume factor agrees with subtracting twelve disjoint caps. The 47-vertex graph, 583-vertex coloring and layer calculation give no step from nine to ten. [AUDIT.md](AUDIT.md) describes the author's second implementation. I treated its agreement with the first as evidence to check.

* For A the active certificate is [record.json](record.json). [strong.json](strong.json) supplies the older $279/2000$ bound, which by itself is above $1/8$.
* For B I used [REGULARIZATION §1](REGULARIZATION.md), [TRACE_PROOF §§1–3](TRACE_PROOF.md), [COMPONENTS §§1, 4–6](COMPONENTS.md), [OPEN_PROOF](OPEN_PROOF.md) and the geometric arguments identified below. I also examined the separate quantitative trace route. The routes share important steps.
* [The spherical triple certificate](sphere_triples.json) bounds single-class area on a sphere. [weight9.json](weight9.json) belongs to the [weighted drawing study](NINE_SITES.md). Neither supplies a premise of A or B. The headline proof needs the five-label obstruction on the sphere and the restrictions inherited from ambient space. It does not need exclusion of six unrestricted spherical classes. The distinction matters in applying the [separate comparison theorem](https://lemmata.iol.berlin/three-space-color-bounds).

## 2. A — from a measurable set to a one-variable inequality

### 2.1 The periodization and the empty derivative row

For each translated cube of side $a$, choose a compact subset of the independent set in that cube within an arbitrary volume error. Period $a+2$ in each direction leaves every distinct copy at least two away. Compactness makes the internal distance image compact and disjoint from 1. At this stage there is a genuine empty annulus around 1. The certificate uses no uniform lower bound on its width. Taking the volume error to zero and then $a\to\infty$ incurs only the factor $(1+2/a)^3$, uniformly in the translate. Comparison with balls follows by a fixed cube tiling and an asymptotically negligible boundary layer. Zero volume is trivial.

This order of operations resolves a potentially fatal differentiation problem. A single missing radius would give no open annulus for the original indicator. Even on the torus the unprojected translated indicator need not have an $L^2$ radial derivative. For **each fixed degree** one differentiates the projected plane wave instead. For $d_l(t)=t j_l'(t)$, elimination using $z_l=t j_{l-1}$, $z_0=\cos t$, $z_1=\sin t$ gives
$$
 z_{l+2}=(2l+1)j_l-z_l,\qquad d_l=z_l-(l+1)j_l .
$$
Thus $d_l$ is the phase $\cos(t-l\pi/2)$ plus a sum of Bessel functions with absolute coefficient mass $b_l=1+l(l+1)/2$. The integral formula bounds every fixed argument derivative of $j_l$ by 1. The radial difference quotients near 1 have a uniform-in-frequency majorant $2(1+b_l)$. Spatial Parseval and dominated convergence on the squared coefficients justify the derivative in joint $L^2$. Multiplication by the indicator is bounded and kills all sufficiently small difference quotients. The occupied derivative row is therefore zero. Also $f'(1)=0=f(1)$ implies $\int\cos t\,d\mu=0$. The phase itself survives at zero frequency, whereas $d_l(0)=0$. See the [DLMF recurrences](https://dlmf.nist.gov/10.51) and [series](https://dlmf.nist.gov/10.53).

### 2.2 Normalization, rotations and moment identities

I get total spectral mass $\sum_k|\widehat X(k)|^2/\delta=1$ and mass at zero $\delta^2/\delta=\delta$. Both signs of each nonzero wave vector are already included. The [plane-wave expansion](https://dlmf.nist.gov/10.60#E7) and [addition formula](https://dlmf.nist.gov/14.30#E9) leave one factor $2l+1$ in $T_l$. The extra factor from squaring cancels the Legendre norm. Translation is an isometry, so spatial Fourier approximation works in the product space even for a prescribed radius.

The occupied $Q_l$ and the difference $T_l-\widetilde Q_l$ are Grams with nonnegative weights $X$ and $1-X$, respectively. The augmented $Q_0$ has last diagonal 1, since its measure is $X\,dx/\delta$. Summing the diagonal in all degrees gives $F_i$ for $Q$ and 1 for $T$. The direction-pair law at a fixed cosine is singular, but both marginals are uniform. Conditional averaging is an $L^2$ contraction. This gives eigenvalue $P_l(u)$ even at the endpoints by identity or antipodal reflection. Absolute convergence follows by bounding an off-diagonal by the mean of its two diagonals. In particular the old omitted-energy slack and its two signs are valid.

For the new identities, permuting a triangle changes the origin by a rotation-dependent shift. Average over the torus **for each rotation first**. Translation invariance removes this shift. Any orthogonal identification on the at-most-two-dimensional affine span extends to a proper rotation in three dimensions. This covers flat and collinear cases. The underlying set does not need to be rotation invariant.

The actual constant-field row needs special care. The test field 1 has full diagonal $1/\delta$, occupied diagonal 1, full cross row 1 at each ordinary shell including the unit shell, and 0 at the derivative. Its occupied cross row is $F$ extended by zeros. The data use $\delta_*=123400/10^6=0.1234$. Smaller densities already satisfy the target. For $\delta\ge\delta_*$ increasing the full last diagonal to $1/\delta_*$ is conservative. For final row $w$ I obtain the subtraction
$$
 \left\lceil 2\sum_{i=0}^{n} w_i+(1/\delta_*-1)w_*\right\rceil
$$
from the scalar constant and addition of $2w_i$ to each free-shell coefficient. Rounding this subtraction up only lowers the function being tested. There are no exchange or wave entries in the active file. No optional inversion or exchange assumption is needed for either headline.

### 2.3 Signs, geometry and elimination

I reconstructed the active type 1 and type 3 conditional tests by their truth tables, including the complement of the pole for the type 3 entry. The unused type 2 polynomial is one exactly at 000 and 111. For the actual endpoint test, the nonzero endpoint words are 100 and 011. Subset inversion recovers $a-ab-ac+bc$. Multiplying by the absent-pole bit gives the unconditional $1-f(v)-f(w)+f(z)$ minus the occupied-pole expression. The linear kind 2 follows from the same three-bit inequality with the middle point singled out. The upper test drops the third indicator, and the unused lower test is the event that the shared vertex is occupied and both others are empty. All nonnegative multipliers have the correct sign.

I independently checked the four triangle inequalities of each tetrahedron and its Cayley–Menger determinant, an alternative to the normalized three-ray Gram check. The determinant equals eight times the three-ray Gram determinant. With the face minors and positive radii this suffices even at determinant zero. There are 383 type 1 and one type 3 cuts, with **147 flat cases**. The 4,858 signed linked terms, 1,108 upper terms and cut contributions give 3,968 unordered triple keys receiving nonzero contributions. Of these 872 balance exactly and 3,096 have negative residual. The largest residual is zero. Dropping them increases the nonnegative sum.

With $E_{ij}=(e_i e_j^T+e_j e_i^T)/2$ my occupied matrix coefficient is the negative of
$$
 U_l=V_l^{\rm free}+\operatorname{diag}G-\mathbf1_{l=0}B^{\rm free}
       +\sum w P_l(u)E_{ij}.
$$
All multipliers here use the same stored units. At $i=j$ the matrix has a full diagonal coefficient. At distinct indices two half entries pair against two equal Gram entries. There are **713 repeated-index terms**. Each needs two incidences in the doubled integer representation, including both error allowances. The older data require the same convention in the omitted-energy test. Positive semidefiniteness permits dropping $-\langle U_l,Q_l\rangle$. All infinite trace sums converge by diagonal summability and bounded tail multipliers.

Write $A$ for the enlarged nonnegative expression after elimination. With $U=1241/10000$, the exact spectral expression integrates to $U-A$ after adding the two vanishing moments. For the rounded lower function $W$ the conclusion is
$$
 \delta\le\int W\,d\mu\le U-A\le U .
$$
The first inequality needs $W(0)\ge1$ **and** nonnegativity on the rest of the half-line. Checking only one of these conditions fails, as the mutations below demonstrate.

## 3. A — integer checks and the entire frequency axis

### 3.1 Angular checks

I reviewed the active paths in [harmonic_check.py](harmonic_check.py) and [independent.py](independent.py). The main checker uses positive leading pivots and exact Bareiss divisions after symmetry checks. The other uses rational $LDL^T$ and downward bounded Schur complements. Subtracting $mI$ after flooring the $m\times m$ rank-one update is safe since the symmetric entrywise fractional-part matrix has operator norm at most its maximum absolute row sum, below $m$.

For interior cosine $u=a/b$ in lowest terms, the squared norm
$$
 \|(h,k)\|_u^2=h^2+(k-uh)^2/(1-u^2)
$$
is symmetric in the two coordinates. Bonnet's recurrence contracts the second squared term after swapping the coordinates by the factor $((l+1)/(l+2))^2$. This is a genuine bound on all future degrees. Each recurrence floor contributes at most $b/\sqrt{b^2-a^2}\le b$ in norm units. The main scale $10^{36}$, final rounding at $10^{20}$, and $(J+102)b$ error cover the late pair and all intermediate terms. For the other code I also get the generating-function solution $E=P\int P\rho$ for the residual series. Each term in a degree-$q$ coefficient is bounded by $1/2$ and there are at most $q(q+1)/2$ terms, within its reserve. Both use exact endpoint parity. There are 147 direction cosines $+1$ and 165 equal to $-1$, counted with multiplicity.

I performed a third, streaming test without importing project code. I used a $2^{101}$ integer scale, maintained consecutive Legendre values per linked entry, and debited $(J+300)b|w|$ at each incidence in the doubled matrix. I used reverse elimination on a further $2^{92}$ scale with a downward Schur enclosure. The derivative-augmented matrices and their ordinary principal blocks, background augmentation, both tail multipliers, $B$, and every $U_l$ from 0 to 16,384 passed. For the two infinite tails I went straight to the energy of the pair at $J+1,J+2$, without the author's additional 100 or 115 explicit terms. For a nonendpoint I debited
$$
 \left\lceil |w|\,\widehat b\,a_j/a_i\right\rceil
$$
on row $i$ and the reverse charge on row $j$, with the file's positive weights $a_i$ and the upward energy bound $\widehat b$ in scaled units. The inequality is $2|xy|\le(a_j/a_i)x^2+(a_i/a_j)y^2$. Both parities passed even with this earlier envelope. The primary total of 16,526 matrices agrees with $16{,}385+2+135+2+1+1$.

### 3.2 Scalar assembly and high frequencies

Taking equal and opposite directions in the plane-wave inner product produces respectively $j_0((r_i-r_j)t)$ and $j_0((r_i+r_j)t)$, with alternating signs in the second series. Half sum and half difference give the two parity continuations. Every ordered pair is counted, including the unit coordinate. Equal radii contribute a constant. Subtracting the matching parity block for $l\le134$ prevents double counting. Derivative coordinates belong only to the low-degree part. I reconstructed 331 nonzero scalar sinc coefficients.

| Quantity | Recomputed value |
|---|---:|
| $D$ | 1,000,000,000,000 |
| $K$ | 48,250,630,394 |
| $D(W(0)-1)$ | 10,479,265 |
| Cosine coefficient $\gamma$ | 3,136,164,011 |
| Even / odd derivative masses | 38,777,820,464 / 45,687,400,404 |
| Worst $\lvert\cos t\rvert$ for the nondecaying phase | $3136164011/13819159880$ |

For $v=xj_l(x)$, the derivative of $v'^2+(1-l(l+1)/x^2)v^2$ is $2l(l+1)v^2/x^3$. The limit at infinity is 1 from the fixed-degree trigonometric expansion. Thus $|j_l(x)|\le(x^2-l(l+1))^{-1/2}$ in its stated range. The primary tail uses the weaker $\sqrt2/x$ only beyond the required threshold. Its residual derivative bound follows by replacing every $j_k(t)$ in $d_l$ by this bound with the full mass $b_l$.

The phase minimum of $K+\gamma x-E x^2-O(1-x^2)$ is exactly $61007845378149994279/27638319760$ in stored units. With the full ordinary-block absolute sum, the first-order derivative charges use $2.83>2\sqrt2$, and the second-order charges include both cross entries. I independently obtain a remaining lower margin **above 144,133 stored units** at 17,179. The same sufficient inequality fails at 17,178. This checks the changeover, without asserting any negative value of $W$ at the preceding integer. The scalar and quadratic error bounds decrease from there. The second program uses $u=t^2-L(L+1)/r_{\min}^2$, upper-bounds the adverse quadratic and linear losses on each of 256 intervals, and checks both positivity of $pu-b$ and its squared comparison to $a^2u$. Its earlier cutoff at 12,261 is consistent.

### 3.3 No gaps between grid points

The active primary branch is order 20 with step $1/6$. It uses neither the optional wave denominators nor the alternative 36-node test. I checked the following potential failures against the actual code.

1. For the $m$-th derivative of the ordinary quadratic part, differentiating the plane wave and applying Parseval gives $\sum_l(2l+1)|j_l^{(k)}|^2=1/(2k+1)$. Cauchy–Schwarz at each derivative split allows a maximum over $l$ of each matrix entry. Summing the binomial factors gives $(r_i+r_j)^m$. The derivative-coordinate corrections instead retain every degree weight and pay $1+b_l$ for each derivative field. This deals with the apparent missing multiplicity.
2. The nodal distance product on a grid cell in a 20-node block is at most $19!$ in mesh units. The Lagrange remainder is at most $H/(20\cdot6^{20})$ in actual lengths. My integer upper debit in units of $DW$ is 106,452. My pre-interpolation node error is below 0.000290 in those same units. These are separate errors. The constant remainder is subtracted uniformly, and the node errors are multiplied by **absolute** inverse row coefficients.
3. For the actual data the largest scalar step is $3000/6000$, the largest shell step $1500/6000$. Taylor floor errors contract in the term recurrence. The initial truncation and the accumulated rotation bound cover 103,075 updates. The scalar and high shell scales are $10^{40}$ and $10^{444}$. The reduced precision when $x\ge1$ divides the larger scale by an exact power of ten and allows the full recurrence amplification. Below 1 the initial double factorial and the ratio $-x^2/[2k(2l+2k+1)]$ are correct. After 21 terms the first omission is bounded by $1/43!$. Zero is handled explicitly. The final ordinary and phase error per factor is below $2/10^{20}$, and $5/10^{20}$ suffices for products with the indicated derivative mass factors.
4. The Bernstein inverse uses a positive common multiplier. The de Casteljau children have matching powers of two and the right edge is reversed. Strict lower coefficients cover the closed block including endpoints. Successive blocks share one node, and $5425\cdot19=103075$ gives the final endpoint $103075/6>17179$.
5. I checked the other verifier's Taylor disk, argument halving and error propagation under complex products. It rounds both Bessel interval endpoints outwards and explicitly checks widths. Its slope uses $l j_l-tj_{l+1}$ and extra precision. Its power interpolant on odd nodes $-31,\ldots,31$ with step 2 has common denominator $2^{31}31!$. On the central interval pairing opposite nodes bounds the residual product by $(1\cdot3\cdots31)^2$. The absolute sum of all polynomial coefficients bounds nodal error on $[-1,1]$. The split operation is Horner substitution at $(z\pm1)/2$. Negative initial indices use evenness. There are 36,783 intervals of width $1/3$, exactly reaching the independent tail.

I additionally searched for difficult frequencies numerically at 3,304 points and refined 37 local minima below 100. I then evaluated five **rational** test arguments by exact integer power sums for every shell and degree through 134, differentiating powers directly and using $\cos t=j_0(t)+d_0(t)$. For argument $x$ I stopped after index $\lfloor(3\,\mathrm{num}(x)+1)/(2\,\mathrm{den}(x))\rfloor+66$, verified the next-term and decreasing-tail inequalities and rounded down at $10^{30}$. Each field error is below $2\cdot10^{-30}$. I used both matrix triangles and a conservative product error. The interval below is for $10^{14}W(t)$.

| $t$ | Lower integer | Upper integer |
|---:|---:|---:|
| $1/6$ | 98832535627300 | 98832535627301 |
| $2/3$ | 82712702324878 | 82712702324879 |
| $125/6$ | 1944556470 | 1944556471 |
| $50076/625$ | 943616880 | 943616881 |
| $747/4$ | 914835346 | 914835347 |

The second and third arguments put the largest and smallest ordinary shells exactly at the computational branch $x=1$. These point checks are adversarial controls. The two interval proofs supply the continuous coverage.

### 3.4 Consequence for colorings

In any fixed cube the fractions of eight measurable independent sets covering it up to null sets sum to at least one, even if they overlap. Upper limits of this finite sum are bounded by the sum of the eight upper limits. Since $8U=0.9928$, such a cover is impossible. The value $9U=1.1169$ leaves the nine-class question untouched.

## 4. B — measure, supports and the passage to topology

### 4.1 Removing null sets and taking traces

Begin with nine measurable independent classes covering almost all space, allowing empty classes. Disjointify and retain Borel subsets of full relative measure using an exhaustion. Each set is still pointwise independent. When independence is recovered only for almost every chord, its measure must be the invariant **chord law**. Ordinary product volume would say nothing, since every exact-distance locus has product measure zero.

At two density-one points on a forbidden chord, apply a common small random motion. In space use translation of the first endpoint in a small ball and independent small rotation of the displacement. Both endpoint densities are $O(r^{-3})$ in $O(r)$ neighborhoods and the joint law is absolutely continuous in position and direction. On the sphere a small Haar rotation gives $O(r^{-2})$ endpoint densities, also obtained by integrating the axis-angle formula in [FIVE_PROOF §1](FIVE_PROOF.md). Both success probabilities tend to one. The union bound suffices irrespective of dependence. Retaining density points that belong to their original classes fixes all finitely many forbidden pairs at once.

I checked [the mixed trace argument](TRACE_PROOF.md) for the common weak-limit trap. The limiting incidence equation has two nonzero partial tangential gradients. This follows from inner product $1/2$ on the direction sphere and $\sin\theta\ne0$ on a neighbor circle, with $\theta=\arccos(1/3)$. On smaller coordinate rectangles solve for either endpoint coordinate, with the transition Jacobian bounded above and below uniformly in the late samples. With the first sample fixed its pullback converges strongly by continuous approximation and the Jacobian bounds. Take the other weak limit. Reverse parametrization and repeat with the now fixed limit. All pairs of indices satisfy the original prohibition, which permits the two successive limits. A diagonal weak limit of products alone would not justify this operation.

For a trace against the ambient coloring there is a separate strong factor. In space $u+v$ has radial density $s/2$ on $(0,2)$, equivalently volume density $1/(8\pi s)$. This integrable singularity admits uniform truncation under translations. On the sphere the second height law is
$$
 h/2+(\sqrt3/2)\sqrt{1-h^2}\cos v .
$$
Its arcsine density is uniformly bounded in $L^{3/2}$ near $h=1/2$ because the amplitude stays away from zero. Continuous approximation of bounded indicators thus gives strong $L^2$ convergence in the product parameters. Fubini gives coverage at the second endpoint. This proves single-coordinate exclusion. No claim is made that an arbitrary prescribed unit sphere or latitude of a conull coloring is conull.

### 4.2 Minimal supports

The spatial compactness claim in [COMPONENTS §1](COMPONENTS.md) is local. For a fixed output box enlarge the input box by more than one, embed both with margin in a torus, and zero extend. The multiplier $\sin |k|/|k|\to0$ gives norm approximation by finite rank operators. A diagonal weak subsequence on boxes then pairs with strongly convergent averages. On the sphere the finite-multiplicity eigenvalues $P_l(1/2)\to0$ give the same conclusion. Nonnegative limiting weights sum to one and vanish off the nested closed constraints. Their same-label chord integrals vanish. Selecting the first positive coordinate and applying the density discard gives feasibility of the intersection.

Deleting permissible basis balls one label at a time therefore gives a coordinatewise minimal feasible list. Any strict feasible sublist would omit a basis ball meeting the final set, which could already have been deleted. In every realization the essential support must equal the corresponding closed set $S_i$.

I tried to invalidate [the forced-point argument](REGULARIZATION.md) by making many alternative choices simultaneously. The following distinctions resolve it.

* A point is available for $j$ when it lies in $S_j$ and its neighbor average of the current $j$-class is zero. In a ball of diameter below one, moving nonforced points of one label to available alternatives creates no internal conflict. With the outside, its chord-integrated conflict is zero. The same holds for a global move of nonforced points of a single original independent class. Moving several original classes at once would require more justification.
* The forced $i$-points must have essential support $S_i$, by the local deletion argument. For each fixed $p\in S_i$ take good sample centers of class $i$ approaching $p$. The trace has no $i$-mass. Its positive alternatives are available almost everywhere on $N_p$ by the single-coordinate result. Hence the forced $i$ set has zero neighbor measure there. Reverse the nonnegative incidence integral over $p\in S_i$. It follows that almost every forced $i$-point has zero neighbor measure of $S_i$. This handles the dependence of the null set on $p$.
* A chord from $\operatorname{int}S_i$ to $S_i$ would persist into the interior for a neighborhood of the second endpoint and contradict that last zero average on a positive set of forced points. A small ball inside the interior can therefore be repainted entirely $i$. Minimality excludes every other support there. Finite closed coverage gives dense union of the disjoint independent interiors. This already suffices for the open route.
* The stronger regular-closed conclusion also follows. After globally moving nonforced $i$-points, the new $i$-class is contained almost everywhere in the old forced class. Reversing the incidence integral again makes $i$ available almost everywhere on $S_i$. In the new coloring forced $j$-points still have full essential support $S_j$, so $S_i$ contains no relatively open part of $S_j$ for $j\ne i$. The finitely many other closed sets are relatively nowhere dense there. The points unique to $S_j$ are dense and interior. Each comparison uses its own feasible recoloring.

### 4.3 Open palettes and exceptional poles

In [OPEN_PROOF §1](OPEN_PROOF.md), openness lets a unit chord into a closure persist by small motions. Thus a connected subset of a support cannot have both strict distance signs relative to a witness in that support. This gives diameter at most one by using one of its own points as witness. A continuum in a common intersection has the exclusion for every incident label.

I checked the assertion about the set of poles with a missing open patch on their neighbor surface. Fix compact parameter boxes and a countable basis of smaller closed patches in moving frames. Each resulting pole set is compact. A nontrivial continuum inside it would have a nontrivial subcontinuum in a sufficiently small closed ball about a point, by clopen separation from the boundary. Choose two distinct nearby poles there. Their surfaces cannot coincide on a patch. Perturb a point in the prescribed patch so that the two comparisons have opposite strict signs, preserving the patch condition uniformly. Connectedness fills an ambient open set with missing points, contrary to nowhere density. Baire's theorem and the same small-continuum observation rule out a nontrivial continuum in the countable union $K$. This does **not** make $K$ empty.

For every fixed center, deleting relative boundaries on its neighbor surface leaves a dense open set of locally constant closed-incidence palettes. If a palette were contained in a present face $I$, nearby points of $S_I$ would have a missing patch and lie in $K$. A nonsingleton component approaching the center supplies a nontrivial continuum in that neighborhood, a contradiction. This proves escape even without assuming continuation through the center. A regular arc or patch at one end of a unit chord strictly straddles the other neighbor surface, by transversality. The two palettes must be disjoint.

A regular patch contains a pole outside $K$. Its own neighbor surface has dense open coverage avoiding the incident labels. On a circle two labels cannot alternate on a dense open domain under $\theta$. Indeed $2\cos\theta=2/3$ excludes a rational multiple of $\pi$ by algebraic integrality. An odd return to an open arc and a finite intersection of translates give a contradiction. Hence for five spherical labels regular palettes have size at most two. **Only after proving the five-label obstruction** may one infer the bound three in space for nine labels. This ordering avoids circularity.

## 5. B — does the degree argument really give one common center?

This was my main topological attack. Approaching a point by unrelated continua for different faces would be insufficient. The finite records in [COMPONENTS §§4–6](COMPONENTS.md) preserve the extra information needed for cancellation.

### 5.1 Local complexes and accumulation

Presence means closure of the union of nonsingleton components of $S_I$. It is closed and downward closed. In dimension two, a triangle leaves just two alternating outside choices. A square with the fifth label present likewise splits its possible states into two intersecting families, grouped by the two diagonals. Thus the fifth support is absent near a square. A triangle-free cycle on five names can now only be that square or a pentagon, unique at its center. Every required diagonal or pentagon pair occurs on a regular arc. Otherwise the remaining disjointness graph is bipartite. For any two different cycle edges a required pair lies in their union and meets each separately.

In dimension three, after the spherical exclusion, any four prescribed labels contain a full regular palette somewhere. Otherwise selecting outside those four yields five open independent colors with dense union. In particular a four-set cannot be present. The finite search discussed in §7 gives uniqueness of a nonzero mod-two two-cycle. For each label $i$ use a face $T$ missing it and the preceding four-set assertion for $T\cup\{i\}$. Escape forces $i$ on that patch.

At a limit of distinct centers two continuations would exclude their respective faces on open sides over a regular patch whose palette lies in the union. Choose the patch away from the second-point equality loci and the zero projection of a limiting secant. Same-side exclusions leave an empty ambient patch. Opposite-side exclusions put the approaching neighbor surfaces on one excluded side, with palette contained in the other face, violating escape there. The labeled link stabilizes by closedness and uniqueness. Thus **at most one facet** continues at such a limit.

For the other finiteness assertion fix a label and pass, if possible, to distinct pairs in one compact box with separation bounded below, each pair in a common component for that label. Take limits $p,q$ and a varying first endpoint $p_n$. On a patch forcing that label on both the limiting and approaching neighbor surfaces, avoid $N_q$ and zero secant projection. The comparison to $q,q_n$ is then fixed. The two cross-comparisons with $p,p_n$ have opposite signs. One pair therefore strictly straddles a support witness, impossible. The limiting weak-side compatibility is closed even without invoking closedness of the component relation. This proves finiteness at each separation scale. Fixing one center away from an infinite convergent subsequence proves finiteness in any one component.

### 5.2 The finite chain and its degree

At each fixed resolution the chain partitions of compact $S_I\cap M$ are finite and clopen, refine, and determine components in the limit. The uniform diameter bound below 1.05 for singleton-label pieces follows by compactness, since a nested limit contradicting it would be connected with diameter above one. Representatives are inherited from a fixed sufficiently fine level. This is important when comparing later choices.

The patches can be chosen with their closure properties by finite separation of the pieces and absence of nearby nonsingleton components for absent $I$. The exceptional set is a **finite union of compact totally disconnected sets**, hence totally disconnected by the continuum and Baire argument. It contains every intersection of $d+1$ supports. Disjoint clopen pieces admit disjoint small closed neighborhoods inside their assigned patches. Fine simplices meeting these neighborhoods form disjoint groups. The group frontiers stay a positive distance from the exceptional set.

I checked three possible defects of the chain construction.

1. A tiny simplex using $d+1$ labels far from all groups would converge along a fixed-label subsequence to an exceptional point. A tiny $d$-label facet is uniformly close to a unique piece of the corresponding intersection for the same compactness reason and positive separation. Its vertex pieces agree. Two same-label facets of a simplex outside the groups therefore cancel with the **same lifted record**. A group frontier cannot carry an absent facet, since a limit would be in the exceptional set.
2. The frontier of the sum of top simplices of a group is a cycle. The simplicial label map sends repeated labels to zero in the chain complex. The image cycle is either zero or the unique local link, with the lifts fixed by the patch. It is legitimate to do the collapse in the abstract simplex on the vertex names before geometric realization. No assertion that a degenerate singular simplex is literally a zero singular chain is needed.
3. Interpolation by representatives is homotopic to the identity. On the sphere every representative has positive dot product with all points of its tiny simplex because $1.05+0.01<\sqrt2$. The same hemisphere works for each group about its patch center. In the cube the boundary homotopy stays outside the central ball. Replacing a group by a cone on its frontier preserves the fundamental class, since the difference with the same boundary bounds in a contractible hemisphere or in space. The cube calculation uses relative homology about the tested point. Ignored boundary groups and their fillings are far away. Every uncanceled outer facet has representatives of norm above 12. This yields degree one before any deformation.

### 5.3 Isolated centers, compact quotients and cancellation

Assume no simultaneous continuations. A nonsingleton connected component of the center set has a constant labeled link and would supply them all. Thus the compact center set is totally disconnected. For an isolated interior center some facet has singleton component. Its sufficiently fine finite record is shared by no other center, by discarding the isolated point and using nested compactness on the remainder. Facet cancellation removes its contribution. This eliminates any fixed finite list, which is all that is needed.

On the designated clopen part of the accumulation locus, sharing a full facet component or equality is a closed equivalence relation. Transitivity uses the at-most-one-facet assertion at the middle point. Each class is finite, diameter at most one, with only finitely many classes above each positive diameter threshold. The quotient may have nontrivial topology. The argument does not require the quotient to have a clopen basis.

For the map $h$ choose a ball disjoint from the center locus, then a point $z$ in it avoiding finitely many segments or short great-circle arcs from large-class members to chosen representatives. Disjoint quotient neighborhoods of the large classes can be kept close to them and exclude other classes above a still smaller threshold. A partition of unity averages the chosen representatives. With no large representative present it stays close to the given center. With one present the other vectors are near a single member of that class, so the average stays close to a chosen segment. Normalization is safe in the sphere case by strict positive dot products. The explicit two constructions in [FIVE_PROOF §7](FIVE_PROOF.md) and [SPATIAL_LINKS §5](SPATIAL_LINKS.md) only require an open ball missing the locus here. Nowhere density suffices.

The space used for the finite approximation is instead the compact image of incidences $(\text{full vertex record},h(p))$. Its first coordinate has a clopen basis, and each fiber is finite by the single-label argument. Disjoint neighborhoods of the finitely many fiber values still cover the fibers over some clopen neighborhood by compactness. This supplies clopen separators and a finite-valued continuous approximation. At a shared full facet the vertex records and $h$ agree. Compact-to-Hausdorff descent and finite clopen dependence give one level where the choices already agree **facet by facet**. Mere label agreement would not suffice.

Full link records separate distinct centers under the counterassumption. The compact accumulation pieces can thus be separated at finite level. Only finitely many isolated interior centers remain outside the inherited choices, and those can be removed at a finer level. The new small cones miss $z$ by uniform approximation. Ordered subdivisions of the prisms agree on shared facets, so those prisms cancel modulo two. In the cube an uncanceled prism has an assigning center of norm above $7-2(1.05)=4.9$ and lies within three of that center, hence misses the central unit ball. The remaining chain misses $z$, contradicting its degree. This establishes simultaneous continuations at **one** center. I found no need for local path connectivity of the supports, a finite center set, or integration of a mod-two charge.

## 6. B — the five-label obstruction and the other trace route

### 6.1 Local five-cycle and square

For each continuation at the common center choose secants tending to the center with limiting unit direction. Except at its two sign zeros, a sufficiently short fixed secant gives the strict comparison on a neighborhood. On the opposite side the whole incident edge is excluded. Thus at a regular two-element palette the signs at one vertex must agree and those at the other must be opposite to them. Coincident sign changes are allowed.

In the pentagon case the ten admissible sign words have cyclic distance equal to Hamming distance. On a half-turn all five signs flip exactly once. Replacing simultaneous changes by shortest paths gives total length five between antipodal words, hence a monotone lift after choosing orientation. The complementary half-turn repeats the lift shifted by five. For the two possible states at an index, the correction by $\mathbf1_{d=-1}$ gives increase 2 or 3 for each disjoint step. This includes the simultaneous-flip endpoints $r=0,5$ in the finite check. A full forward orbit in the regular domain exists by Baire. Its corrected lift has bounded difference from $5t/\pi$, contradicting $5\theta/\pi<2$. The latter follows from $\cos(2\pi/5)=(\sqrt5-1)/4<1/3$.

For the square I checked [the standalone proof](SQUARE_PROOF.md) and [the open adaptation](OPEN_PROOF.md). [Pelleriti's earlier result](https://lemmata.iol.berlin/three-space-nine) uses an extra global hypothesis to reach a square in its own application. Here the local hypotheses are obtained by the degree argument. No absence of a rainbow circle is used.

* **Contact.** At a same-diagonal step with four strict signs at one end and at least three at the other, matching one-sided strips allow only $i,4$. The local chord family is connected in the two heights and one longitude since $\sin\theta\ne0$. The two-color constancy argument below forces one end to use 4. Openness of endpoint projections makes the corresponding strip lie in the closed support of 4, including its boundary arc. This contradicts diagonal support. It is important that only one simple sign zero is allowed at the second end in this use.
* **Inversion.** For opposite diagonals the second common neighbor $F=(y(a)+y(b))/q-p$, $q=(5+3\cos(a-b))/4$, is in the open class 4 at transverse parameter pairs. Its circle straddles both support arcs and excludes all four old labels. Passing to limits precludes antipodal contact because $F\to p$ there. The speed is $1/q$ by inversion, and $q(\theta)q(2\theta)=(3/2)(2/3)=1$. The integral over $[\theta,2\theta]$ is $\theta$, since the endpoint chord is one and the swept angle is smaller than $\pi$.
* **Interval tests.** Moving the fixed parameter just past $2\theta$ increases the integral over the first reference interval, whereas moving both free ends slightly inward decreases it at the original position. Interpolation gives the forbidden chord. In the second test, the lower comparison is at most $2(3\theta-\pi)<\theta$ and the upper one strictly exceeds $\theta$ by monotonicity on $(0,\pi)$. All chosen parameters can be interior. On a pure interval the incident supports include the entire arc by closedness.
* **Sector endpoints.** A width $l>\theta$ forces opposite pure initial and terminal blocks by connectedness and the contact rule. If both gaps vanish, a sector of width at most $\theta$ forces antipodal contact from the neighboring longer sector. With both widths larger, successive blocks must have the same orientation, yielding the second interval test. With a positive following gap a terminal diagonal block is forbidden at the simple sign change. Width equal to $\theta$ is covered by translating the gap back. Width above $2\theta$ would overlap incompatible blocks. In the remaining range $\theta\le l\le2\theta$ antipodal exclusion and the two translates give the first interval test. Thus both widths are strictly smaller than $\theta$.
* Each diagonal now misses its own step translate. Only one common diagonal contact can survive on a full turn. Away from this contact and its backward translate, the closed increasing and decreasing alternatives cannot overlap. The long remaining interval has length at least $2\pi-\theta>2\theta$. Three consecutive starting positions there force four strictly ordered values among three. In the open version choose all four positions by a finite intersection of dense open translates.

This proves the five-open-set obstruction needed in space. It also excludes five measurable classes covering a conull sphere, by regularization.

### 6.2 Checks specific to the quantitative route

I separately examined the main replacements for the open arguments. They are useful checks on which exceptional sets may be ignored.

* [TRACE_PROOF §4](TRACE_PROOF.md) gives the correct small-distance order. The circular averaging multiplier squared is $O((1+l)^{-1})$. The other factor is $O(\min(1,l^2s^2))$. Their product is $O(s)$ uniformly and $o(s)$ at each fixed degree. Dominated convergence and the density $s/2$ give $o(r^3)$. A persistent pair has enough mass along a subsequence to select samples with the other average tending to zero. Fubini permits good centers because the pair sets have positive product measure.
* In [SPATIAL_LINKS §1](SPATIAL_LINKS.md), localizing the input gives a sphere average in $H^1$. The gradient vanishes almost everywhere on its zero level by absolute continuity on almost every coordinate line. The first-order translation remainder divided by $|h|$ tends to zero in local $L^2$, uniformly over directions by translation continuity of the gradient. This gives $\int p_i^r g_i^2=o(r^2)$. A positive lower bound for the sum of the averages near the center contradicts persistence after multiplying by the product of fractions. Failure of an avoiding trace would force just such a bound.
* Spherical simultaneous fractions bounded below cost $\gtrsim r^4$ pair mass per disjoint disk. Spatial simultaneous fractions cost $\gtrsim r^3$ of product integral per ball by the translated-ball symmetric-difference bound. In either dimension the number needed is $o(1/r)$. The radii can be made summable over stages. Merging and the Lebesgue number keep each exceptional ball in one patch. The bands of affected witnesses have measure $O(\text{radius})$, so countably many good witnesses can be chosen. The cube boundary can be chosen similarly. The spatial witness exclusion for endpoints of compatible pairs uses countability from the separation estimates.
* On the complement of the exceptional balls, positive coordinates cannot lie on their own witness surfaces, by common rotation or translation. The finite lifted complexes and the boundary-cycle description therefore respect the recorded sides and component regions. For the sphere an odd face is supported by a nonzero loop winding and visits every vertex. In the cube a triangle of nonzero coefficient has an interior preimage by local homology. These observations justify the small-displacement estimates when coning. A finitely additive charge on clopen cylinders only needs finite branching and stabilization at each finite level. A zero prefix can have nonzero descendants. The proofs use the support defined by descendants, which avoids assuming countable additivity.
* At an isolated spherical location a density-one witness circle through the location prevents a compatible join for that label. A strict wedge, half-neighborhood or opposite tangency provides positive local area. Generic witness circles give at most two such ambiguities. If two nonadjacent labels are affected, at most one edge avoids both. In space the countable compatibility exclusion gives a unique record at a location that joins elsewhere. These are precisely the exceptions needed for the prism argument.
* In [ANCHOR_PROOF §§1–3](ANCHOR_PROOF.md), passing from product-area mass $o(r^3)$ to the integrated arclength band costs one factor of $r^{-1}$, since the short-chord density is comparable to $r$. A summable subsequence then suffices for the one-dimensional distributional derivative. The use of a fixed positive gap between averages is valid locally on an arc of uniformly positive length. The two special endpoint pieces in a one-contact crossing can be obtained by taking the first and last label changes and compact limits. The open argument in §8 below supplies these pieces directly.

## 7. B — independent finite search and orientations

I checked [link_check.py](link_check.py) and [link_replay.py](link_replay.py) and wrote a third search. A minimal nonzero binary two-cycle must contain a triangle completing any currently odd edge. After choosing one triangle, taking at most the next unused name is exhaustive up to relabeling. A closed subcycle cannot occur strictly inside a minimal one. For a partial list on $n$ names the minimal missing sets of size at most three are precisely its nonedges and missing triangles with all three edges present. A coloring of their disjointness graph in $n-4$ colors, plus $9-n$ exterior labels, would give five colors on the regular sphere. A palette inside the used names must contain a missing set because it escapes each listed face. This reasoning survives all extensions, which makes the pruning valid. For four names and no missing sets the outside labels alone suffice.

My search used explicit subsets, priority by the number of incident odd edges, exact labeled-list memoization, and a fresh coloring recursion choosing a vertex with fewest available colors. I checked every successful color partition for pairwise intersection within its blocks. I compared terminal surfaces by direct vertex bijections preserving degrees and faces. For possible extra triangles I eliminated the mod-two edge incidence columns. Any extra using an old edge was pruned. On the rest I enumerated all nonzero vectors in the resulting nullspace and retested the combined family. The old surface has cycle space of dimension one. This checks uniqueness even if a putative second cycle were initially described using some old triangles.

| Test | Result |
|---|---|
| Supplied searches | 4,775 and 44,729 partial lists |
| New search | 54,963 distinct partial lists |
| Surface types on 5, 6, 7, 8, 9 names | 1, 2, 5, 14, 50 |
| Nullity of surviving extra-triangle columns | 70 cases of dimension 0, one each of dimensions 1 and 2 |
| Nonzero extra-cycle vectors allowing an extension | 0 |
| Survivors after the nonedge test | 8, including four on 9 names |
| Order-nine outcomes | 3 covered by three faces, 1 heptagonal suspension |
| Final list | Suspensions of cycles of lengths 4, 5, 6 and the exceptional 8-vertex link |

For each terminal the two-faces-per-edge, connected vertex links, connectivity and Euler checks give a sphere. In my version the single binary kernel generator with full support also forces edge connectivity of the face complex. I tested all 44 single deletions and 1,854 single-face replacements on the four suspensions before the order-nine elimination. All gave nonzero boundary.

At the common center take one possible inside and one possible outside name. For every face containing the name, the inside choice must obey $u\cdot w\ge |w|^2/2$ for **every** translated continuation point $w$, and the outside choice the reverse. If all incident candidates on a side failed, finitely many strict failure witnesses would exclude all names in a one-sided neighborhood. Each candidate condition is closed even though it ranges over a continuum. Removing finitely many relative boundaries and one equality locus per face gives locally constant choices on a dense open set. Two link vertices chosen there cannot lie in the same face. A selected exterior singleton takes precedence. Sharing a name across a unit chord is forbidden by the regular-palette argument.

After the 64 eliminations every remaining nonedge is essential by the deletion colorings. A missing exterior singleton gives five colors by assigning nonedges to stars off a fixed face. Thus each required state has open occurrence. For nine vertices there are no exterior choices. Every face cover must positively span by the strict inside inequalities. Three vectors cannot do this in three dimensions. In the heptagonal suspension the four base edges $01,23,45,06$ give 14 mixed choices covering all names. Each has four nonzero signed maximal minors of the same sign. The mixed choices form a connected switch graph and a switch keeps one signed minor unchanged. Each minor of an unmixed choice occurs in a mixed one. Both unmixed choices therefore positively span, contradicting the required pole-pair direction. This last step is geometric, beyond the discrete coverage test.

## 8. B — the octahedron under stress

### 8.1 Why a crossing exists

My preferred argument is [OPEN_ANCHOR](OPEN_ANCHOR.md) with the rectangle calculations in [ANCHOR_PROOF §5](ANCHOR_PROOF.md). Let $B$ denote the three exterior classes, $U$ the complement of the special supports, and $V$ the part of $U$ with a neighbor in $U$. Write $a=\pi/3$.

At each $y\in V$ some pair of exterior supports has totally disconnected intersection locally. Otherwise each pair has small continua arbitrarily close to $y$. On $C_y\cap U$ absence of the third name would put such a continuum into the excluded set $K$ of poles with a missing arc. Hence every point of that arc set must have all three names incident. Its own circle cuts $U$ and can use none of the three open classes there, putting a whole arc into $K$, again impossible.

A relatively closed subset without nontrivial continua cannot separate a connected open surface patch. In a coordinate disk the closed set is locally compact with a compact clopen neighborhood basis, obtained by working in smaller closed disks. Its one-point compactification is totally disconnected. Planar Alexander duality gives connected complement, and overlapping disks patch this conclusion. One must apply this to **relatively closed intersections** contained in the exceptional set. It would be unsafe to assert a separation theorem for arbitrary dense omitted points.

Choose consecutive integer representatives of the three residues with the exceptional pair at the extremes. Two charts differ by a fixed multiple of three on a connected overlap, since a change forces a meeting of the exceptional extreme pair in at least one chart. For an exterior-colored point $x$ the integer $g_O(x)=F(i)-\sigma(x,i)$ is well defined using a support meeting the anchor arc. The label of $x$ is excluded even in support. Consecutive remaining representatives give equality by residue arithmetic. With the extremes, the connected arc has a connected open neighborhood free of the middle support, and nonseparation permits only one extreme. Distinct limiting values differing by at least two give disjoint anchor lists on the limiting arc, forcing that arc to be uncolored. Their common limit is in $K$.

Lift charts along the equatorial interval, without imposing periodic agreement. The two anchor longitudes are $s\pm\beta(b)$, with $\cos\beta(b)=1/(2\cos b)$. The differences $g_\pm-F$ are locally constant multiples of three near the corresponding equatorial steps. Nearby colored chords exist by openness of the endpoint projections and density. Reversing them gives $c_++c_-=-3$. Thus $N=g_+-g_-$ is an odd multiple of three near the equator. Near tangency both anchors lie in one chart, so $N=0$ on exterior-colored points, uniformly for a compact longitude subinterval.

In the closed comparison rectangle, the closures of the zero and nonzero alternatives meet only in $K$. Their intersection together with the special supports is closed and blocks any bottom-to-top path. The grid proof uses side adjacency for the complement and corner adjacency for blocked cells. Hausdorff compactness gives a left-to-right continuum. Any part outside the special supports would give a relatively open piece of that continuum in $K$, impossible. A one-label crossing has chord diameter at most one. At a unique possible contact $c$, every nonempty label part of a crossing using several labels contains $c$. Collapsing the other closed parts to $c$ is a continuous retraction, so each such part is connected. This supplies the connected end sets needed later even if the limiting crossing is not a path.

A longitude interval slightly wider than $\pi$ forces a meeting. At width $\pi$ the dots on the opposite sides with a fixed equatorial endpoint are $1/2,-1/2$. Choose the top $b_0<a$ **before** the small widening. The longitude separations then increase strictly but remain below $\pi$, so opposite sides have all cross-distances above one. With at most one missing equatorial point $q$, each hemisphere requires at least two contacts. If there were only $c$, the complement of the two closed $a$-caps about $q,c$ contains a bottom-to-top path. At latitude $a$ opposite the longitude of $c$ the distance is $\pi-a-b(c)>a$, allowing a small step higher. Stereographic projection from the south pole gives two closed disks. From an exterior point their blocked angular ranges each have length below $\pi$, so a ray to infinity exists. Keep the segment between the last equator crossing and first latitude $a$. Positive clearance permits a rectangle of longitude width above $5\pi/3$. A one-label crossing would contain two points separated in longitude by $\pi$ and angular distance above $a$. A crossing through $c$ would lie inside its cap, disjoint from the competing path. Both alternatives fail.

### 8.2 Contact count, including a one-contact tilt

I checked [OCTA_PROOF §§1–2](OCTA_PROOF.md) for degeneracies. At each complementary face pair average finitely many distinct inverted points with strictly positive coefficients. Equality against their difference forces **every** constituent value to equal one by the opposing one-sided requirements. Already two distinct affine equations with right side one leave at most two points of the sphere, with no antipodal pair. The four normals realize, with their negatives, all eight strict sign triples against the three test directions. A plane gives at most six sectors. Thus the normals span, are pairwise nonparallel by the table, and opposite orientations of one special class have disjoint closures.

A contact lies on at least two separating circles because distinct nonopposite balanced words differ twice. Each circle has at most two special points. I get at most four contacts in total.

* A circle with zero or one special point would force four off-circle contacts, requiring at least eight incidences on the other three circles, whose capacity is six.
* For two noncontact zeros a small perturbation can prescribe both signs since the vectors are independent. Off their small neighborhoods compactness preserves strict signs. The resulting zero-free circle is impossible.
* With one contact $q$ and one single-class zero, the long arc forces a contact in each hemisphere. At least one hemisphere has just one, $c$, since the total is at most four. The tilted circle can be made to pass through $q$ and move the other zero to its proper side. The proof needs control only outside a chosen neighborhood of $q$. Choose the compact cap-avoiding path and truncated interval with clearance first. Then tilt about $q$, preserving that clearance and the list of off-circle contacts. Finally choose the rectangle top. This avoids an unjustified assertion that no new zeros arise arbitrarily near $q$.

All four circles therefore have two contacts. Each also needs one off-circle contact on either side. Exactly four contacts exist, each on exactly two circles. No two circles can share two of these since their intersections are antipodal. The incidence graph is a simple 4-cycle. I independently encoded an oriented word as a two-subset of four rows and an unoriented name as that subset modulo complementation. Two words at a contact must differ on just the two incident rows. Of 384 ordered choices, 48 survive the opposite-side test. Every survivor has one common name $Y$ alternating orientations. In the two normal coordinates at $P$, the neighboring contacts have one zero and one negative coordinate in the $Y$ sign convention, and the opposite contact $R$ has two positive ones. This independently reproduces the wedge directions toward $-q,-s$.

### 8.3 Weak contacts and the strict contradiction

I checked [OCTA_PROOF §§3–4](OCTA_PROOF.md) without treating a unit distance between support points as a violation. Off-circle witnesses are dense in every special support. Hence two points of $W(P)$ cannot straddle any corresponding witness circle. This gives diameter at most one. If $|P-R|>1$, all cross-distances between the connected parts $D(P),D(R)$ for one name are at least one. Otherwise two strict opposite product neighborhoods would force all distances on a mixed open rectangle to equal one. Singleton factors are immediate by compatibility. With two nonsingleton continua, the relatively open pieces are infinite and two distinct points have at most two common neighbors on this sphere.

On the separating circle through $q,R$ let $L$ be the long longitude interval. Its unique contact on the side under study is $P$. Applying the crossing count to intervals shrinking to width $\pi$ at either end gives
$$
 L-\pi+\beta(b)\le t\le\pi-\beta(b),\qquad 0<b<a .
$$
Since $L>\pi$, both endpoint distances are strictly above one. Cycling this comparison gives strict separation for all contact pairs. The directions at $P$ toward $-q,-s$ each make an acute angle with the direction to $R$. This follows by applying the same longitude bounds with $P$ as endpoint. Thus every nonzero vector in the $Y$ wedge has positive dot with $R$.

Sliding a slightly widened semicircle gives left and right dots strictly above $1/2$ and below $-1/2$ against its initial equatorial vector. The crossing uses both names at $P$. Their connected end parts lie in the respective $D(P)$. Diameter prohibits either part from serving both roles. Strict inequalities make each role open, and connectedness of the slide interval fixes the roles. At the limit toward $-R$, only $Y$ can reach dot at least $1/2$ with $R$, since the other wedge gives nonpositive tangential contribution and the radial term is strictly smaller than $1/2$. The other limit and reflection give the same $Y$ reaches toward $-q,-s$. The second name reaches toward $q,s$. Adjacent contact distance is then at most $2a$ angularly. Equality would place a third special point at the short-arc midpoint on their separating circle, so the inequality is strict.

Take $u\in D_Y(R)$ with $P\cdot u=1/2$ by cross-separation, and $v\in D_Y(P)$ with $v\cdot(-q)\ge1/2$. Write $\rho=\angle(P,v)\in(0,a]$. The spherical cosine rule gives
$$
 \cos\angle(v,P,u)\le\tan(\rho/2)/\sqrt3\le1/3 .
$$
For $d=\angle(P,-q)>a$, the lower bound on $\cos\angle(v,P,-q)$ is $(1/2-\cos\rho\cos d)/(\sin\rho\sin d)$. Its derivative in $d$ has positive numerator $\cos\rho-\tfrac12\cos d$. It strictly exceeds the previous bound. As the wedge width is below $\pi$, $u$ is at least $\theta$ from that boundary ray and likewise from the other. The width is at least $2\theta$.

Both radial angles to the boundary points are in $(a,2a)$. Their cosine product is below $1/4$ and sine product above $3/4$. Since $\cos(2\theta)=-7/9$, this gives $q\cdot s<-1/3$. The two opposite-contact reaches now supply points of $D_Y(q)$ and $D_Y(s)$ with dot at least $1/2$ against both $q,s$. Their dots against the normalized sum exceed $\sqrt3/2$, putting them strictly within angle $a$ of each other and contradicting cross-separation. This last strictness survives all earlier weak support inequalities.

## 9. B — larger suspensions and the exceptional link

For [the two bipyramids](PYRAMID_PROOF.md), inversion of a nonzero continuation point gives $v=2w/|w|^2$, changing the two inequalities to $u\cdot v\ge1$ and $\le1$. Nontrivial connectedness gives unbounded norms and two distinct fixed inverted vectors on every face. Hence a pole-pair state and a base state can meet in support only in a finite set. The two tangents over a fixed base edge are independent because open pole-pair occurrence demands opposite signs, while open base-pair occurrence there demands equal signs. Strict signs can be obtained off the two great circles. Two oriented states imposing opposite requirements on both faces over an edge can share at most one point. The two tangent zeros give antipodal candidates, and an affine equality with right side one prevents both.

**Pentagonal suspension.** A neighbor circle consisting only of base states must use the ten sign words. Each of the five signs switches at most twice. No sign is identically zero on a small circle. Interpolating simultaneous jumps by shortest paths gives total length at most ten and uses each changed coordinate once per jump. I tested the zero-winding alternative separately, since the drift argument alone does not handle it.

* With nonzero winding the lift traverses ten edges monotonically in a turn, after reversal if needed. The corrected step is in $[-1,11]$ and its residue belongs to $2,3,7,8\bmod 10$, hence it is at least two. The bounded deviation from mean growth $5\theta/\pi<2$ gives the contradiction.
* With zero winding its range has width $w\le5$. Each level cut crossed on the way up must also be crossed down, and the coordinate can switch at most twice. The lift therefore has one increasing and one decreasing portion. Adding the state correction gives values between 0 and 6. The only possible signed steps are $\pm2,\pm3$, of the same strict sign as the uncorrected change. On the up portion a forward step is positive until it meets the descending side, where the difference is nonincreasing, and negative after wrapping past the next minimum. The down portion reverses the signs. An interval of ties is impossible on the common dense open domain. This makes the positive starts one interval modulo endpoints.
* Four successive steps of one sign would exceed the available range. Both sign intervals thus have length at most $3\theta$ and strictly above $2\theta$. With $2\pi=5\theta+\delta$, positive length $2\theta+b$, one has $\delta\le b\le\theta$. Three consecutive increasing steps force precisely $0,2,4,6$, and decreasing steps the reverse. The increasing runs start in $(0,b)$, the decreasing runs in $(2\theta+b,3\theta+\delta)$. Their translates force 0 throughout $(0,\theta)$ on a dense set and 2 just before and after it. This remains true at either extreme value of $b$. Thus the two distinct endpoints belong to the same two oriented supports that can share at most one point.

Consequently any circle covered by the supports of pole and base states has at least two joint contacts. Otherwise the complement of at most one point is connected, and only one type can cover it. The all-pole case violates diameter. In the all-base case choose incident states on relative regular arcs. Strict straddling excludes a shared label at a unit step, so the preceding word proof applies.

For a point common to the two exterior supports outside $K$, neither exterior open color can occur on its circle. The pole and base supports cover it. A common neighbor of two of their finitely many contacts belongs to a finite set. The intersection of the exterior supports thus lies in $K$ plus finitely many points and contains no arc. For an exceptional center in this intersection a missing pole/base interval would have only the two exterior supports. Neither exterior interior can occur there. A point belonging to just one support would be interior by finite closed coverage. The interval would therefore be a whole arc in their intersection, impossible. This promotes the two-contact conclusion to all such centers and proves finiteness of the exterior intersection.

**Hexagonal suspension.** At an open exterior point the neighbor circle misses even the exterior closure. A dense set of such points avoids the finitely many circles through pole/base contacts. On their circles only one type can occur in support. The pole type violates diameter. An exterior–pole chord between open points would persist after perturbing the exterior endpoint away from the finite exception. Merging these two classes is therefore safe. The remaining nonedges can each be assigned to a vertex outside edge 45, giving four stars and the forbidden five open classes in total.

**Ordered chords.** For the exceptional eight-vertex link the face 014 leaves just the exterior name and pairs 25 and 67. Faces 236 and 237 ensure opposite requirements involving 2 in every orientation. The extreme supports therefore meet only finitely often. For the pentagonal suspension the top face over 01 leaves the exterior pair of names and state 24. The preceding finiteness result applies.

In [FACE_PROOF](FACE_PROOF.md) the circle made with the average of two fixed and one diverging inverted vectors can contain a state touching the face only where both fixed equations hold. Their at most two nonantipodal solutions leave a compact limiting longitude interval of length $>\pi$ avoiding them. Convergent frames preserve clearance, and $3\delta(\lambda)\to\pi$ as the height tends to zero. A sufficiently late arc has an open three-class neighborhood and contains three consecutive unit steps.

On ordered chords avoiding the finite extreme contacts, different allowed consecutive pairs at the two ends force the sign of change. If the same pair suffices, right rotations about one endpoint or the other preserve the assignment on colored chords. The product $X(s)Y(t)X(d)Y(u)X(-d)$ has independent derivative axes $a,b,X(d)b$ at zero since the chord is nonparallel and $\sin d\ne0$. All intermediate moves can be kept in the charts. For a fixed small multiplier, intersect the finitely many dense open sets of starts with all intermediate chords colored. Opposite local assignments would persist on an open subset of starts and contradict this intersection. In the measurable version use Haar invariance for each fixed product and then Fubini over the multiplier. This proves local constancy in precisely the needed sense. A small common rotation avoids all exceptional points along the compact arc while coloring its four specified positions. Sliding the chord connects the three steps, forcing four strictly ordered labels out of three.

This completes the four cases. The spatial impossibility holds for the open dense cover obtained from any conull measurable cover. No step requires that dense open coverage imply full measure.

## 10. B — transfer to ordinary colorings

I checked [arXiv:2610.18907v1](https://arxiv.org/abs/2610.18907v1), submitted 11 October 2026, against the [full paper, particularly Theorems 1.1, 2.1, 4.2 and Lemma 7.1](https://arxiv.org/pdf/2610.18907). The implications used are as follows.

1. In ZFC, for a positive integer $k$, start with a proper coloring of **all** of Euclidean three-space at **all** unit displacements. The original coloring need have no regularity. KKV supplies a proper completed-Lebesgue-measurable coloring with the same $k$. No interval of distances, finiteness of the number of components, Borel hypothesis on the initial coloring or restriction to rational displacements appears in this statement.
2. Theorem 2.1 explicitly takes planar character-law rigidity as an external input. I matched their Theorem 4.2 to OpenAI's [Theorem 2.3, statement and definitions](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/spectral.tex) and [proof section](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/rigidity.tex). The discrete algebraic plane, algebraic unit rotations, character group and subset of Euclidean-continuous characters agree. An invariant probability giving that subset mass zero must be Haar. The input is a separately stated mathematical theorem. Merely knowing a numerical planar chromatic lower bound would not supply it.
3. I checked the relevant transitions in the spatial proof. Rigidity is applied to horizontal measures restricted to **each vertical Borel set**, which establishes the product law needed for the nonvertical correlations. Horizontal continuity and a compensating change of horizontal length control nearby algebraic heights before vertical projection. Only after joint continuity is obtained is density used to include vertical directions. Jointly measurable representatives and Tonelli on countably many balls give a single weakly proper partition.
4. Weak properness refers to almost every position and direction. In [KKV §7](https://arxiv.org/pdf/2610.18907#page=12) a positive overlap at a single forbidden displacement persists on an open direction patch by translation continuity on bounded sets. Two density-one endpoints would give just such an overlap. Retaining density-one points therefore already yields pointwise independent classes covering a conull set. That is sufficient here. The subsequent compactness completion changes only the null remainder, for which completed Lebesgue measurability suffices. As a cross-check I read the [separate Lean statement `proper_partition3`](https://github.com/outsidetext/euclidean-chromatic-transfer/blob/44cb2c4e48eb679ab971ae4bccee768152d42ba1/lean/OAI/HN3/Density.lean) used in [Pelleriti's earlier transfer](https://lemmata.iol.berlin/three-space-coloring). Its conull, pointwise form also matches the needed hypothesis. I did not rebuild it.

Apply this implication with $k=9$, allowing unused names. The conull obstruction contradicts the output. This proves the claimed ordinary lower bound using the cited external theorem. The elementary inequality $\chi\le\chi_m$ alone would point the wrong way. The argument for the measurable lower bound uses none of KKV.

## 11. Replays, negative controls and scope of confidence

All commands ran from the track directory with CPython 3.14.9. I captured the exit codes including the long final frequency test. The additional `-B` on the separate nine-site run prevents local import cache writes. The four requested invocations used the indicated isolated mode.

| Command | Exit | Observed result |
|---|---:|---|
| `python3 -I verify.py` | 0 | All finite checks passed. For the record, 103,076 samples, 5,425 blocks, depth 4, analytic tail from 17,179. The old strong certificate used 54,797 samples and 7,828 blocks. |
| `python3 -I independent.py` | 0 | 12,710 intervals for the old strong bound, then 36,783 intervals for the new bound, depth 4 and tail from 12,261. |
| `python3 -I audit.py` | 0 | 123 expected rejection lines. The two assemblies agree on the active scalar and matrix data, including origin excess 10,479,265. |
| `python3 -I bispectrum_replay.py` | 0 | Separate sphere result $2463/10000$, 332 Boolean assignments, 31 orders, 36,501 explicit degrees and tail. |
| `python3 -I -B weight9_check.py` | 0 | 18 normalized weight types, 15 geometric cases, 135 triangle types, 33,247 boxes and 63,924 pieces. |

### Additional corruption tests

I created fresh test inputs outside the track, using both spatial readers for each spatial test. I used the full frequency verifiers in the last two spatial tests. The following are results of this audit, in addition to the supplied negative controls.

| Perturbation | Expected failure observed |
|---|---|
| Raise the record's background threshold to 124101 millionths | Both reject a one-part-per-million uncovered interval. |
| Change the first upper test's chosen side to 49 | Both reject a length absent from the triangle. |
| Increase the first linked diagonal weight by 1 | Both reject a positive triple residual. |
| Increase the unit/derivative cross entry at degree 134 by $10^{14}$ | Both reject a nonpositive pivot. |
| Add a type 3 cut with radii 1000 and equal chords 1733 | Pair minors pass but both full-Gram tests reject. |
| Decrease the historical strong unit coefficient by 12,451,090 | Both reject the atom condition by exactly one stored unit. |
| Increase the historical strong unit coefficient by $10^{11}$ | The atom improves. The main interpolant fails in the block ending at $28/8$, and the independent one fails on the interval starting at $6/2$. |
| Increase record cosine by $10^{11}$ and decrease its unit coefficient by the same amount | Same atom and positive matrices. Both reject the nondecaying phase in the tail. |
| Cut the sphere replay off at degree 100 | Its tail test rejects. |
| Overcharge the first nine-site edge allocation by $10^{15}$ | Its two-site balance rejects. |

These tests probe different failure modes. In particular a positive atom surplus does not protect the interior of the frequency domain, and agreement at the atom and all angular matrices does not protect the phase tail.

### Reproducibility observations

* The main command replays the eight-site estimate. The separate [nine-site checker](weight9_check.py) is needed to exercise the requested nine-site data. The [opening table](R2_REPORT.md) also gives the weaker 24.73% spherical area upper bound while the stronger certificate gives 24.63%. These are documentation and scope issues. Neither affects A or B.
* [The supplied audit](audit.py) compares implementations originating in the same project. My third angular calculation, direct series points and third link search used separate code. I relied on the two inspected interval implementations for exhaustive coverage in continuous frequency. The bispectrum and weighted-drawing programs were replayed as controls. I do not extend the headline verdicts to every ancillary theorem in the directory.
* I checked the initial and final SHA-256 contents of all 71 pre-existing top-level Markdown, Python and JSON files. They matched. The appendix contains the principal independent checks inline so the review requires no extra project files.

| Input | SHA-256 |
|---|---|
| [record.json](record.json) | `7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb` |
| [strong.json](strong.json) | `d4d2b978adfc0a62abe378dbde6193abf8012c9d8ae30299ebbb54e51f08c531` |
| [weight9.json](weight9.json) | `5f23a37832a57ab1aeb54ce0e0e0a211c791ef5d7831cd2904e7a49c05f18253` |
| [sphere_triples.json](sphere_triples.json) | `980fda324f8e60a1ea617816abccab8a0ad3956684403ea82b814af3a9a754c9` |
| [DENSITY_PROOF.md](DENSITY_PROOF.md) | `4ddca976e51c01f6dfe679cfa6b8879e860cac605b2c5d2ae3008b8241cfd2bf` |
| [R2_REPORT.md](R2_REPORT.md) | `b9eebae545da91f85ec30192034f2b1766919a4081518b545200e7dc70dd5447` |

## 12. Referee conclusion

I would retain both headline conclusions with separate statements of their dependencies. A has a comparatively short analytic reduction and reproducible arithmetic for a complete half-line. For B I would foreground the route through minimal supports and open palettes, spell out the finite-record cancellation and the tilt with clearance, and cite both KKV and the planar rigidity theorem explicitly. The conull obstruction is the main new mathematical obligation. The conclusion for arbitrary colorings follows once the transfer is invoked. No explicit ten-chromatic finite graph or exact value of either chromatic number follows from the computations presented here.

## Appendix — independent checks

The following two Python blocks run separately from the track directory with ordinary assertions enabled. I replayed both blocks with CPython 3.14.9 and assertions enabled. Both use only the standard library and read no project code. They are scoped to this fixed instance. The first combines the angular, balance, tail and direct-series tests. Zero-weight geometry probes are excluded from the count of active triple keys. The second runs the additional finite search. In neither case is a successful output a machine verification of the measure or topology arguments.

<details>
<summary>A. Independent spatial density checks</summary>

```python
import json, itertools, math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path


def unique(p):
    assert len(p) == len(dict(p))
    return dict(p)


o = json.loads(Path("record.json").read_text(), object_pairs_hook=unique)
R = o["radii"]
r = R + [1000]
n = len(R)
B = o["B"]
D = o["den"]
V = o["V"]
der = o["deriv"]
E, O = o["tailV"]
L = len(V) - 1
C = Counter({0: D * 1241 // 10000 - B[-1][-1], 1000: o["lam"]})
tt = Counter()
f, b = o["background"]
(w,) = b
assert set(o) == set(
    "den radii V B z deriv lam cosine G linked upper lower cuts linear tailV weights end background".split()
)
assert n == 18 and L == 134 and o["end"] == 16384 and min(o["weights"]) > 0
assert 0 < f <= 124100 and not any(o["z"]) and not o["lower"] and D == 10**12
C[0] += w[-1] - 2 * sum(w[:-2]) - (10**6 * w[-1] + f - 1) // f
for i, x in enumerate(R):
    C[x] += 2 * w[i] - 2 * B[-1][i] - o["G"][i]


def charge(a, b, c, h):
    assert min(a, b, c) > 0 and max(a, b, c) * 2 <= a + b + c
    if h:
        tt[tuple(sorted((a, b, c)))] += h


for i, j, d, v in o["linked"]:
    assert 0 <= j <= i < n and abs(R[i] - R[j]) <= d <= R[i] + R[j]
    charge(R[i], R[j], d, v)
for a, b, c, d, v in o["upper"]:
    assert d in (a, b, c) and v >= 0
    charge(a, b, c, -v)
    C[d] -= v
for code, x, v in o["linear"]:
    assert v >= 0
    if code == 1:
        C[x] -= v
    else:
        assert code == 2
        C[0] -= v
        C[x] += 2 * v
        C[2 * x] -= v


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum(
        (-1) ** i * v * det([y[:i] + y[i + 1 :] for y in M[1:]])
        for i, v in enumerate(M[0])
    )


degenerate = 0
for code, rad, edges, v in o["cuts"]:
    assert v >= 0 and code in (1, 3)
    e = dict(zip(itertools.combinations(range(4), 2), rad + edges))
    M = [
        [
            int(i != j) if max(i, j) == 4 else e.get(tuple(sorted((i, j))), 0) ** 2
            for j in range(5)
        ]
        for i in range(5)
    ]
    z = det(M)
    assert z >= 0
    degenerate += z == 0
    for i, j, k in itertools.combinations(range(4), 3):
        charge(e[i, j], e[i, k], e[j, k], 0)
    # derive all coefficients by evaluating the truth table, subset inversion
    t = []
    for mask in range(16):
        p, a, b, c = [int(mask >> k & 1) for k in range(4)]
        y = (p if code == 1 else 1 - p) * int((a, b, c) in ((1, 0, 0), (0, 1, 1)))
        t.append(y - sum(t[k] for k in range(mask) if k & mask == k))
    for mask, u in enumerate(t):
        if not u:
            continue
        I = [i for i in range(4) if (mask >> i) & 1]
        sides = [e[a, b] for a, b in itertools.combinations(I, 2)]
        if len(I) == 1:
            C[0] -= v * u
        elif len(I) == 2:
            C[sides[0]] -= v * u
        else:
            charge(*sides, v * u)
assert (
    max(tt.values()) <= 0
    and len(tt) == 3968
    and sum(v == 0 for v in tt.values()) == 872
)
print(
    "triples",
    len(tt),
    "zero slack",
    sum(v == 0 for v in tt.values()),
    "min/max",
    min(tt.values()),
    max(tt.values()),
    "coplanar",
    degenerate,
)


def pd(M):
    # different permutation and exact downward fixed point Schur bound
    assert all(list(a) == list(b) for a, b in zip(M, zip(*M)))
    H = [[v << 92 for v in row] for row in M]
    while H:
        a = H.pop()
        p = a.pop()
        assert p > 0
        m = len(H)
        for i, t in enumerate(H):
            t.pop()
            t[i] -= m
            t[:] = [v - (a[i] * x) // p for v, x in zip(t, a)]


pd(B)
pd(E)
pd(O)
for i, M in enumerate(V):
    d = der[i]
    H = [y + [x] for y, x in zip(M, d)] + [d]
    if i == 0:
        H = [y + [x] for y, x in zip(H, w)] + [w]
    pd(H)
for i, a in enumerate(r):
    for j, b in enumerate(r):
        for parity, M in enumerate([E, O]):
            v = M[i][j]
            assert not v % 2
            C[abs(a - b)] -= v // 2
            C[a + b] -= (-1) ** parity * (v // 2)
K = C.pop(0)
gamma = o["cosine"]
surplus = K + sum(C.values()) + gamma - sum(map(sum, V[0])) + sum(map(sum, E)) - D
print("K", K, "origin surplus", surplus, "sincs", sum(x != 0 for x in C.values()))
assert K == 48250630394 and surplus == 10479265
p = [
    sum((2 * l + 1) * v[-1] for l, v in enumerate(der) if l % 2 == k) for k in range(2)
]
x = F(1) if p[0] >= p[1] else min(F(1), F(abs(gamma), 2 * (p[1] - p[0])))
lim = K - abs(gamma) * x - p[0] * x * x - p[1] * (1 - x * x)
A = sum(F(abs(v) * 1000, u) for u, v in C.items())
B2 = F(0)
for l, M in enumerate(V):
    t = [E, O][l % 2]
    s = 2 * l + 1
    d = der[l]
    beta = 1 + l * (l + 1) // 2
    cross = sum(F(abs(a) * 1000, b) for a, b in zip(d, r))
    A += F(283, 100) * s * (beta * d[-1] + cross)
    B2 += 2 * s * (beta**2 * d[-1] + 2 * beta * cross)
    for i, a in enumerate(r):
        for j, b in enumerate(r):
            B2 += F(2 * s * abs(M[i][j] - t[i][j]) * 10**6, a * b)


def ok(T):
    return (T * min(r)) ** 2 >= 2 * L * (L + 1) * 10**6 and lim * T**2 > A * T + B2


print(
    "phase",
    p,
    "min",
    lim,
    "at modulus",
    x,
    "floor margin for T=17179",
    (lim - A / 17179 - B2 / 17179**2) // 1,
)
assert ok(17179) and not ok(17178)
# direct high-precision recurrence, reverse elimination, uniform debits
S = 1 << 101
J = o["end"]
W = o["weights"]
seq = []
pay = [0] * n
for i, j, d, v in o["linked"]:
    a, b = F(R[i] ** 2 + R[j] ** 2 - d * d, 2 * R[i] * R[j]).as_integer_ratio()
    err = (J + 300) * b
    seq.append([i, j, a, b, v, S, S * a // b, err])
    pay[i] += abs(v) * err
    pay[j] += abs(v) * err


def make(l):
    M = V[l] if l <= L else [E, O][l % 2]
    return [
        [
            2
            * S
            * (M[i][j] + (o["G"][i] if j == i else 0) - (B[i][j] if l == 0 else 0))
            for j in range(n)
        ]
        for i in range(n)
    ]


for l in range(J + 1):
    H = make(l)
    for i in range(n):
        H[i][i] -= pay[i]
    for u in seq:
        i, j, a, b, v, h, k, err = u
        z = v * h
        H[i][j] += z
        H[j][i] += z
        u[5], u[6] = k, ((2 * l + 3) * a * k - (l + 1) * b * h) // ((l + 2) * b)
    pd(H)
    if l % 4096 == 0:
        print("degrees through", l)
for parity in range(2):
    H = make(J + 2 + parity)
    for i, j, a, b, v, h, k, err in seq:
        if abs(a) == b:
            z = v * S * (1 if not parity else a // b)
            H[i][j] += z
            H[j][i] += z
        else:
            # start Sonin envelope immediately at J+1, skip late-term search
            m = (
                math.isqrt(
                    (b * b * (h * h + k * k) - 2 * a * b * h * k) // (b * b - a * a)
                )
                + 1
                + err
            )
            for x, y in [(i, j), (j, i)]:
                H[x][x] -= (abs(v) * m * W[y] + W[x] - 1) // W[x]
    pd(H)
    print("immediate envelope parity", parity, "passed")

Q = 10**30
from functools import lru_cache


@lru_cache(None)
def odd(l):
    return math.prod(range(1, 2 * l + 2, 2))


def series(t, l=0, deriv=False):
    # Evaluate the partial sum in exact integers,
    # then bound the omitted tail by its first term. The series for the slope is
    # obtained by differentiating each power before evaluating.
    a, b = t.as_integer_ratio()
    N = (3 * a + 1) // (2 * b) + 66
    v = (-1) ** N * ((l + 2 * N) if deriv else 1)
    den = 1
    for k in range(N, 0, -1):
        den *= b * b * 2 * k * (2 * l + 2 * k + 1)
        v = v * a * a + (-1) ** (k - 1) * den * ((l + 2 * k - 2) if deriv else 1)
    v *= a**l
    den *= odd(l) * b**l
    assert 2 * (N + 1) * (2 * l + 2 * N + 3) * b * b > 2 * a * a
    assert den * 2 * (N + 1) * (2 * l + 2 * N + 3) * b * b > Q * a ** (
        l + 2 * N + 2
    ) * (l + 2 * N + 2)
    return (v * Q) // den


def run(t):
    # all coordinates within 2/Q, cos = j0 + d0, use 4/Q for cos
    y = K * Q**2
    err = 0
    y += sum(c * series(t * d / 1000) for d, c in C.items()) * Q
    err += 2 * Q * sum(map(abs, C.values()))
    y += gamma * (series(t) + series(t, 0, True)) * Q
    err += 4 * Q * abs(gamma)
    for l, M in enumerate(V):
        z = [series(t * d / 1000, l) for d in r] + [series(t, l, True)]
        assert max(map(abs, z)) < (2 + math.ceil(t)) * Q
        d = der[l]
        a = [row + [w] for row, w in zip(M, d)] + [d]
        for i, row in enumerate([E, O][l % 2]):
            for j, w in enumerate(row):
                a[i][j] -= w
        y -= (2 * l + 1) * sum(
            v * w * u for v, row in zip(z, a) for u, w in zip(z, row)
        )
        err += (
            (2 * l + 1)
            * (4 * Q * (2 + math.ceil(t)) + 4)
            * sum(sum(map(abs, row)) for row in a)
        )
    assert y > err
    print(
        "t",
        t,
        "bounds in 1e-14",
        (y - err) * 10**14 // (D * Q**2),
        1 + (y + err) * 10**14 // (D * Q**2),
    )


for t in [F(1, 6), F(2, 3), F(125, 6), F(801216, 10000), F(747, 4)]:
    run(t)

```

</details>

<details>
<summary>B. Independent triangle-family search</summary>

```python
# Third computation using sets, independent color search, mod-2 rank.
import itertools, collections


def sets(a, k):
    return [frozenset(s) for s in itertools.combinations(a, k)]


T = sets(range(9), 3)
edges = sets(range(9), 2)
sub = {t: sets(t, 2) for t in T}
edgebit = {e: 1 << i for i, e in enumerate(edges)}
bd = {t: sum(edgebit[e] for e in sub[t]) for t in T}


def color(A, k):
    if not A:
        return True
    if k <= 0:
        return False
    # Every time an item has only one choice, place it next.
    conf = [sum(1 << j for j, y in enumerate(A) if not x & y) for x in A]

    def solve(rem, parts):
        if not rem:
            return parts
        best = k + 1
        index = -1
        score = -1
        for i in rem:
            opts = sum(1 for c in parts if not c & conf[i]) + (len(parts) < k)
            if not opts:
                return
            d = conf[i].bit_count()
            if opts < best or (opts == best and score < d):
                best = opts
                score = d
                index = i
        for j, m in enumerate(parts + ([0] if len(parts) < k else [])):
            if m & conf[index]:
                continue
            new = parts[:j] + [m | (1 << index)] + parts[j + 1 :]
            ans = solve(rem - {index}, new)
            if ans:
                return ans

    sol = solve(set(range(len(A))), [])
    if sol:
        assert len(sol) <= k and sum(sol) == 2 ** len(A) - 1
        for m in sol:
            P = [x for j, x in enumerate(A) if m >> j & 1]
            assert all(a & b for a, b in itertools.combinations(P, 2))
    return bool(sol)


def prune(F, U, H):
    p = [e for e in edges if e <= U and e not in H]
    p += [t for t in T if t <= U and t not in F and all(e in H for e in sub[t])]
    return color(p, len(U) - 4)


seen = set()
terms = collections.Counter()
res = collections.Counter()
ranks = collections.Counter()


def same(F, G):
    U = set.union(set(), *F)
    W = set.union(set(), *G)
    if len(F) != len(G) or len(U) != len(W):
        return False
    d = {i: sum(i in t for t in F) for i in U}
    g = {i: sum(i in t for t in G) for i in W}
    b = {}

    def go():
        if len(b) == len(U):
            return True
        i = max(
            U - b.keys(),
            key=lambda i: (sum(len(t & b.keys()) for t in F if i in t), d[i]),
        )
        for j in W - set(b.values()):
            if g[j] != d[i]:
                continue
            b[i] = j
            if (
                all(
                    frozenset(b[x] for x in t) in G
                    for t in F
                    if i in t and t <= b.keys()
                )
                and go()
            ):
                return True
            del b[i]
        return False

    return go()


def cycles(F):
    basis = {}
    dep = []
    for t in F:
        c = bd[t]
        rel = {t}
        while c:
            z = c.bit_length()
            if z not in basis:
                basis[z] = (c, rel)
                break
            x, y = basis[z]
            c ^= x
            rel = rel ^ y
        else:
            dep.append(rel)
    return dep


def visit(F, U, H, odd):
    if F in seen:
        return
    seen.add(F)
    n = len(U)
    if n >= 4 and prune(F, U, H):
        return
    if not odd:
        assert (
            len(cycles(F)) == 1
            and len(F) == 2 * n - 4
            and all(sum(e <= t for t in F) == 2 for e in H)
        )
        for i in U:
            adj = {e - {i} for e in H if i in e}
            W = set(next(iter(adj)))
            while True:
                Z = set.union(W, *(set(t - {i}) for t in F if i in t and W & t))
                if W == Z:
                    break
                W = Z
            assert W == set.union(set(), *adj)
        if any(same(F, G) for G in reps[n]):
            return
        terms[n] += 1
        reps[n].append(F)
        ex = [t for t in T if t not in F and not prune(F | {t}, U | t, H | set(sub[t]))]
        assert all(not set(sub[t]) & H for t in ex)
        deps = cycles(ex)
        ranks[len(deps)] += 1
        for m in range(1, 1 << len(deps)):
            sel = set()
            for i, x in enumerate(deps):
                if (m >> i) & 1:
                    sel ^= x
            assert sel and prune(
                F | sel, set.union(set(U), *sel), H | {e for t in sel for e in sub[t]}
            )
        A = [e for e in edges if e <= U and e not in H]
        if color(A, n - 4):
            return
        assert all(color([x for x in A if x != e], n - 4) for e in A)
        if n == 9 and any(a | b | c == U for a, b, c in itertools.combinations(F, 3)):
            res["triple-cover"] += 1
            return
        for k in range(4, 8):
            if same(
                F,
                {frozenset((i, (i + 1) % k, j)) for i in range(k) for j in [k, k + 1]},
            ):
                res["suspension-" + str(k)] += 1
                return
        assert same(
            F,
            {
                frozenset(map(int, t))
                for t in "014 015 046 056 147 157 236 237 246 247 356 357".split()
            },
        )
        res["other-8"] += 1
        return
    # Prioritize the odd edge with most incident odd edges and highest current incidence.
    e = max(
        odd,
        key=lambda a: (
            sum(bool(a & b) for b in odd),
            sum(a <= t for t in F),
            edgebit[a],
        ),
    )
    for i in range(min(n + 1, 9)):
        t = e | {i}
        if len(t) == 3 and t not in F:
            visit(F | {t}, U | t, H | set(sub[t]), odd ^ set(sub[t]))


reps = collections.defaultdict(list)
visit(frozenset({T[0]}), T[0], set(sub[T[0]]), set(sub[T[0]]))
print(len(seen), terms, ranks, res)

assert len(seen) == 54963 and terms == {5: 1, 6: 2, 7: 5, 8: 14, 9: 50}
assert ranks == {0: 70, 1: 1, 2: 1}
assert res == {
    "triple-cover": 3,
    "suspension-4": 1,
    "suspension-5": 1,
    "suspension-6": 1,
    "suspension-7": 1,
    "other-8": 1,
}

```

</details>
