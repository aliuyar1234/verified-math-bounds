# Difference bases and the first autocorrelation constant, round 2

For every integer $n\ge1$ and every finite $A\subset\mathbb Z$ with $\{1,\ldots,n\}\subseteq A-A$,

$$
 |A|^2>\frac{4868961}{2000000}n=2.4344805\,n.
$$

Thus $\mathsf d^*\ge2.4344805$. For the Barnard–Steinerberger autocorrelation constant, the same certificate gives

$$
 C_{1c}\le\frac{2000000}{4868961}=0.41076525361365597\ldots .
$$

The unrestricted gain over R1 is **0.0000025**. Two further results explain what happens at the proposed circle barrier.

* Every real probability measure supported on a set of diameter at most one has autocorrelation cost **strictly greater than 2.43466** if it supplies the interval floor. This crosses the 2.434654377 short-circle witness value under the stated support hypothesis.
* **Every** lift of the particular R1 short-circle witness to the doubled circle requires cost **greater than 2.4503331759**. This includes all ways of splitting each of its masses between the two sheets. Another projected measure, supplied by the R1 real spline, is feasible on the doubled circle below 2.436776645.

The unrestricted 2.43450, 2.434654377, and 2.435 targets remain open here. The exact optima on the doubled circle and the line also remain unknown. All statements above are local certificates with no independent peer-review or worldwide priority determination.

## Comparisons

Here cost is the reciprocal of the achievable normalized interval floor. Lower bounds on cost give upper bounds on $C_{1c}$ when they cover every line measure.

| Result | Cost | Scope and direction |
|---|---:|---|
| Leech, 1956 | 2.434467256422… | Universal lower bound |
| Sonny, December 1, 2026 | 2.43446911258… | Reciprocal of the reported $C_{1c}\le0.410767175$ |
| Track 162 R1 | 2.434478 | Universal lower bound |
| **Track 162 R2** | **2.4344805** | **Universal lower bound, including every finite integer basis** |
| R1 short-circle construction | 2.434654377 | Upper bound on that circle's infimum |
| R2, support diameter at most one | 2.43466 | Lower bound with this additional hypothesis |
| R1 real spline | 2.436776645 | Upper bound on real-line and doubled-circle infima |
| R2, lifts of the specific R1 circle construction | 2.4503331759 | Lower bound on this fixed projection's lift cost |

The unrestricted improvement over Leech is about 0.00001324358. Bernshteyn and Tait gave the strict qualitative improvement. R1 discusses the disputed argument for the larger published Yang–Liao number and reproduces a concrete obstruction to its square-root inference. The comparisons above do not resolve the integer statement of that paper. [Bernshteyn–Tait](https://arxiv.org/abs/1901.09411) · [Sonny’s certificate](https://gocheckyourself.org/reports/gcy-p78-autocorrelation-1c-upper-v2/) · [Constant 1c](https://teorth.github.io/optimizationproblems/constants/1c.html)

## The transfer and the two circles

Let $k=|A|$. Put mass $1/k$ uniformly on each $[a/n,(a+1)/n)$. The resulting density has autocorrelation equal to $nr_A(j)/k^2$ at $j/n$, with affine interpolation between adjacent nodes. All nodes from $-1$ through $1$ have at least one representation. The floor is therefore $n/k^2$ over that entire interval, without a restriction on diameter. Proving that no probability measure supplies floor $m=1/C$ yields the strict finite inequality. Taking the supremum of possible floors yields the non-strict bound on $C_{1c}$. Replacing a signed function by its absolute value can only increase its autocorrelation when measured against its $L^1$ norm.

Let $\theta$ minimize sinc, $L=2\pi/\theta\approx1.39831$, and $G=\mu*\widetilde\mu=mW\,dx+H$, with $H\ge0$, after projection to either circle. Here $W$ counts the copies of $[-1,1]$, $b=H(\mathbb T)=1-2m$, $d(x)=1-\cos(\theta x)$, and $z_j=\int e^{ij\theta x}d\mu(x)$. Then

$$
 |z_1|^2+\int d\,dH=b+2m\operatorname{sinc}(\theta),\qquad
 |z_j|^2\le b+2m\operatorname{sinc}(j\theta).
$$

On $\mathbb T_L$, $W\le2$ and $d$ vanishes only at zero. On $\mathbb T_{2L}$, $W\le1$ and $d$ vanishes at both zero and $L$. The doubled-circle verifier pays explicitly for $s_0=H(B_{0.15}(L))$. This whole arc lies outside the interval baseline, so it equals the actual probability of a pair difference in that arc. A measure of diameter at most one has $s_0=0$. Conversely, the proof also covers any measure with $s_0=0$, regardless of diameter.

The doubled-circle and line infima satisfy the explicit bracket

$$
 2.4344805\le c_{2L}\le c_{\mathbb R}
 \le \frac{872156329865685544009814643}{357913939997277214408474624}
 <2.436776645 .
$$

Projecting the certified real spline proves the upper inequalities. A separate doubled-circle search with one atom and seven orientation controls on a coarse grid repeatedly returned to an essentially one-sided diffuse part. Its best stepped score was about 2.440731. The proof uses the sharper full-lag spline verification.

## A single maximizing window

Write $f_r(x)=(1-|x|^2/r^2)_+$, using distance on the circle under consideration. Translate a maximizer of $f_r*\mu$ to zero. Write $p=(f_r*\mu)(0)$, $\sigma=\mu|_{B_r}$, $a=\sigma(\mathbb T)$, and $v$ for the normalized variance. The maximum exists by continuity. There is no measure at the two boundary points of this maximizing window. Indeed, the right derivative minus the left derivative is $2/r$ times their combined mass. A maximum requires this jump to be nonpositive. Differentiating the remaining interior quadratic gives barycenter zero. Consequently

$$
 x=v/r^2,\qquad p=a(1-x).
$$

This exact identity replaces R1's succession of recentered seed arcs. For every candidate $p,x$ it gives the mass and the variance of the same selected arc.

For the Fourier cap use R1's $Q=|\sum_{j=0}^5 w_j e^{ij\theta t}|^2$, with $1000w=(66,174,260,260,174,66)$. Its cosine coefficients are $q_j\ge0$. If $U=\sum q_j u_j$ with $u_j\ge|z_j|$, then $Q*\mu\le U$ everywhere. Write $\kappa\ge\theta^2\sum j^2q_j/2$. Both $Q\ge1-\kappa t^2$ and $Q\ge0$ hold. They give $f_r\le Q$ for all radii used here. On the doubled circle $Q$ repeats at the antipode, which preserves this majorization.

Split the possible first modulus into 50 closed intervals, and let $\delta$ bound $\int d\,dH$ on each. For any arc of radius $s$ with $2s<L-1$, R1's local second-moment proof gives

$$
 T(s)=16ms^3/3+(2s)^2\delta/d(2s),\qquad
 A(s)=\min\{1,(U+\sqrt{U^2+2\kappa T(s)})/2\}.
$$

Every such arc has mass at most $A(s)$, and $2a^2v\le T(r)$. Use the trivial cap one outside the local range. The lower bound on $p$ is $b+4mr/3-\delta/d(r)-s_0$, where $s_0=0$ for the short-circle calculation. This follows by averaging $f_r*\mu$ and charging $1-f_r$ against $d/d(r)$ off the exceptional pole. Monotonicity of $t^2/d(t)$ on $[0,L/2]$ follows from the decreasing sinc function there after halving the angle.

### Charging the variance of the whole inner arc

Fix $B_S\supset B_r$, write $\pi=\mu(B_S)$, and suppose $p\le\ell\le U$. If $g_S>0$ satisfies $Q(t)-f_r(t)\ge g_S t^2$ for $|t|\le2S$, integrate over $B_S\times B_S$. Let $v_S$ be that arc's normalized variance. Centering $Q$ at its barycenter gives $\pi-\kappa\pi v_S\le U$. The inner integral of $f_r*\mu$ is at most

$$
 U\pi-2g_S\pi^2v_S\le U\pi-k(\pi-U),\qquad k=2g_SU/\kappa .
$$

For $\pi\le U$ the last bound follows from the simpler $U\pi$. Any smaller positive $k$ is also admissible. The program checks $k>U$. To get $g_S$, Taylor's inequality yields $Q(t)\ge1-\kappa t^2+(B_4-B_6(2S)^2)t^4$, where $B_j=\theta^j\sum_i q_i i^j/j!$. On $r\le |t|\le2S$, divide by $t^2$ and minimize at $2S$, checking $B_4(2S)^4<1$. On smaller lags use $g_S\le r^{-2}-\kappa$.

There is a second bound, $\ell\pi-V$, from the seed itself. For independent centered $Y,Z\in[-1,1]$ distributed as the scaled seed, $\mathbb EY^2=x$. Since excess above one in $(Y-Z)^2$ requires $|Y|+|Z|>1$,

$$
 ((Y-Z)^2-1)_+\le 2|YZ|(|Y|+|Z|)+Y^2Z^2.
$$

This uses $Y^2+Z^2\le1+Y^2Z^2$. By independence and Cauchy–Schwarz, the expectation on the right is at most $4x^{3/2}+x^2$. The elementary bound $\min(1,(Y-Z)^2)\ge (Y-Z)^2/4$ also applies. Thus a valid deduction is

$$
 V=\big[a^2\{\max(x/2,2x-4x^{3/2}-x^2)-2\kappa r^2x\}-(U-\ell)A(r)\big]_+ .
$$

If the braces are negative the deduction is zero. For interval evaluation the nonlinear lower estimate is concave in $x$, so its minimum occurs at an endpoint. This accounting retains the spread of the chosen seed as well as that of the entire inner arc.

### Outer pairs and the exceptional antipode

Choose $\rho^2\ge r^2+v$, $e\le ar^2/\rho^2$. The centered quadratic gives $f_\rho*\widetilde\sigma\ge ef_r$, so $e(f_r*\mu)\le f_\rho*G$. Repeat with $\eta^2\ge\rho^2+v$, $e_2\le a\rho^2/\eta^2$. If $M=2$ on the short circle or $M=1$ on the doubled circle, the outer baseline contribution is at most $h(1-\pi)$ with $h=4Mm\rho/(3e)$. One may replace $h$ by $\min(h,\ell)$ because the entire window potential is at most $\ell$.

For a residual lag $y$ only its translated window overlapping the outer region contributes. If $|y|\in[l,u]$ on the central side and $l\ge S-\rho$, its integrated height is bounded by the minimum of

* the global $f_\rho$ cap, which is $U$ if $\kappa\rho^2<1$ and one otherwise,
* $(4Mm\eta/3+\delta/d(l-\eta))/e_2$ when $l>\eta$,
* $[1-(S-u)_+^2/\rho^2]\min\{A(\rho), A(u+\rho)-a\}$.

In the last bound all contributing sample points lie in $B_{u+\rho}\setminus B_S$, and the seed is in $B_S$. In the second bound the distance to the nearest zero of $d$ is used. Beyond $2S$ the verifier uses only the first two caps. On the doubled circle it uses $\min(2S,0.15)$ as the lower folded distance there after excluding the exceptional pole arc. Let $B_y$ denote any of these valid caps. Bound the total residual error $E$ by charging $1-f_r(y)+B_y/e$ against $d(y)$. Before $S-\rho$ the spill is zero. On the exceptional pole separately add $(1+U_\rho/e)s_0$, where $U_\rho$ is the global cap. The twelve shell bounds in the code cover the whole transition without point sampling.

For $h\le\ell$, maximize the smaller of the two affine inner bounds after adding $h(1-\pi)$. Their crossing gives the necessary inequality

$$
 b+4mr/3\le h+(\ell-h)\min\left(A(S),\frac{kU+V}{k+\ell-U}\right)+E-V .
$$

The left side equals the mean window integral plus $\int(1-f_r)dH$. The second affine bound decreases after subtracting $h\pi$ since $k>U$. This justifies using the crossing even when it lies outside the range of possible arc masses. The code partitions the normalized first modulus and then covers closed rectangles in the peak and variance variables. It accepts a rectangle only when a necessary inequality fails throughout it. Endpoint rounding always widens the rectangle or weakens the exclusion.

### Degree-twelve bound on doubled baseline coverage

On the short circle, only sample points in $J=\{|t|\ge L-1-\rho\}$ can see a second copy of the baseline. For $\rho\le0.015$, $J\subseteq\{\cos(\theta t)\le-0.14\}$. Three explicit polynomials $P=\sum P_j\cos(j\theta t)$ majorize that indicator. Their power-to-Bernstein conversion proves nonnegativity on the whole cosine interval and $P\ge1$ on $[-1,-0.14]$. With $K_P\ge\theta^2\sum_{j\ge1}(P_j)_+j^2/2$,

$$
 \mu(J)\le P_0+\sum_{j\ge1}|P_j|u_j-a\max(0,P(0)-K_Pv).
$$

The seed and $J$ are disjoint. The outer baseline is consequently at most $(h/2)(1-\pi+\mu(J))$, using the untruncated $h$ in this alternative. The verifier takes the best certified inequality separately on each parameter box. The coefficient search has no role in the proof.

## What the double cover rules out

Let $I_0,I_1,I_2,I_3$ be disjoint arcs in forward order around the short circle. Suppose each forward displacement between consecutive arcs lies strictly between 0 and $L-1$, including the closing edge. Choose one lift sample independently from each arc's conditional distribution. A trip once around the short circle changes sheets. Therefore at least one consecutive pair realizes the other lift of its displacement. This pair lies outside $[-1,1]$ on the doubled circle. Both orientations charge the residual. With $p_i=\mu(I_i)$ and $g_i$ the least forward displacement on the edge,

$$
 \int d\,dH\ge 2\min_i p_i p_{i+1} d(g_i).
$$

Here is a direct check on the frozen integer array. Take the atom at zero and the three arcs $[.341,.390]$, $[.660,L-.660]$, $[L-.398,L-.341]$, rounding endpoints inward in the verifier. Their masses exceed 0.39936, 0.01535, 0.07756 and 0.01379 respectively. These four sets alone require cost above 2.4375. Even reducing **each** set mass by 0.011 still requires cost above 2.435. Thus every projection admitting cost at most 2.435 has total variation distance greater than 0.011 from the frozen witness, with total variation defined as the supremum of event-probability differences.

Using 256 equal short-circle cells strengthens the bound. Join cells only when their entire shortest displacement is nonzero and shorter than $L-1$. Each edge has two sheet copies and downward-rounded capacity $p_i p_j d(g_{ij})$. Connect equal labels or opposite labels according to whether the short displacement crosses the cut at zero. Any choice of a lift sample per cell cuts the two copies of a marked cell apart. Its cut capacity is twice the total weight of mismatched edges. The corresponding ordered pair events are disjoint, so the expected cut capacity is bounded by the actual residual deficit. A feasible integer flow between the marked copies supplies a lower bound for every such cut. The verifier independently checks its conservation, capacities and matching cut.

This gives a deficit of at least $20234390531/3125000000000$ and a required cost of at least $2450333175913442713/10^{18}>2.4503331759$. The same graph test gives zero on the occupied cells of the genuine real spline and on a deliberately broken four-cell cycle. The construction excludes the specified short-circle projection throughout the entire interval relevant to the line optimum.

## Phase coupling and a quantitative split test

At Leech's value take the formal excess to be $b\delta_0$ on the doubled circle. The first ten target squared moduli are $b+2m\operatorname{sinc}(j\theta/2)$. The second is exactly zero. The verifier constructs compatible phases for which the $11\times11$ Hermitian Toeplitz matrix is positive definite with smallest eigenvalue greater than $10^{-7}$. It certifies the real block embedding by rational elimination after subtracting an explicit bound for all entry errors. By the truncated trigonometric moment theorem these ten moments come from a positive circle probability. Thus these first ten doubled-period harmonic identities and their Toeplitz positivity alone permit Leech equality. Higher modes and spatial constraints can still exclude it.

A strongly negative first moment of a probability does not force a positive third moment. For example, mass $5/6$ at angle $\pi$ and $1/6$ at zero gives both odd moments $-2/3$. The second moment does satisfy the usual lower bound $\Re\eta_2\ge 2(\Re\eta_1)^2-1$. The degree-twelve spatial polynomials above and the full inner-arc variance exploit constraints beyond that sign argument.

There is also a quantitative restriction on the proposed antipodal splitting mechanism. Suppose the lifted measure contains two genuine atoms $a_0\ge a_1>0$ at 0 and $L$, and put $a=a_0+a_1$. Take $w=.398<L-1$, $q=5\theta/2$, and test the required short lags with $J(t)=(1-\cos(qt))\mathbf1_{|t|\le w}$. The remaining measure’s self-pairs contribute at most $(1-a)^2$, since the integral of the untruncated test is the square of its total mass minus a squared Fourier coefficient. Atom self-pairs contribute zero. Each short atom–remainder pair has a forbidden antipodal partner with weight at least $a_1/a_0$ times its own. On this interval $1-\cos(qt)\le(25/4)d(t)$, by monotonicity of sinc through the relevant half angles. Both orders of each pair are included. Hence

$$
 2mw(1-\operatorname{sinc}(qw))\le (1-a)^2+\frac{25}{4}\frac{a_0}{a_1}\delta .
$$

At cost at most 2.434654377 and combined atom mass at least 0.4, this forces $a_1/a_0<0.013$. This particular bound assumes actual atoms. The maximizer proof and the graph test allow arbitrary measures.

## Gains, limits and reproduction

| Attack | Verified outcome |
|---|---|
| Higher-degree windows, maximizer and variance | Universal cost 2.4344805, a gain of 0.0000025 over R1. Removing the degree-twelve arc majorants still certifies 2.4344798, a gain of 0.0000018 over R1. Restoring them and retuning the radius adds 0.0000007 to that certified benchmark. The computation uses one radius 0.0101, exact mass–variance coupling, and short-circle degree-twelve arc majorants. |
| Doubled period | Cost greater than 2.43466 when the exceptional antipodal mass is zero. A candidate at cost 2.43450 must put more than 0.003 pair mass in the exceptional arc. A candidate at 2.4346544 must put more than 0.0001 there. |
| Winding and flow | Cost greater than 2.4503331759 for every lift of the frozen R1 circle witness. This is a fixed-projection exclusion. |
| Toeplitz phases | Ten doubled-period moments admit an exact positive-definite extension test at Leech equality. This branch adds no universal numerical gain. |
| Finite grid and integer structure | A coarse conditional pair-law LP was feasible in the tested cases. The finite transfer, actual rulers and a 360-mark construction are audited. No additional universal increment from integrality was certified. |

In the optional window search at cost 2.43452 and first modulus 0.002, increasing degree from 5 to 8 changed the candidate cap from 0.40394114 to 0.40391770 and raised the curvature from 35.31 to 40.70. Degrees 12, 16 and 24 returned the same cap to the displayed precision. Those are local numerical fits. The grid diagnostic uses 40 cells, 14 doubled-period modes and five fixed trial splits. Its pair-law relaxation admitted solutions for all five. Neither diagnostic is used to prove an exclusion.

The open R3 case is now specific. A putative counterexample at the fixed-circle threshold must use the gap around $L$, must have a projection separated from the R1 circle witness, and can evade at least ten isolated harmonic tests. The doubled-circle single-window proof currently pays the full exceptional mass with its worst local multiplier. Controlling how much of that mass arises from pairs *outside* the maximizing arc would let the one-sheet estimate apply more broadly. For actual antipodal atoms, the short-lag comparison already bounds the smaller sheet. Extending that control to diffuse exterior pairs, or certifying all possible projected profiles against the winding cuts, is the missing universal step.

Run the following command from the track directory.

```sh
python3 -B -O verify_r2.py
```

All theorem decisions use integers or fractions, including directed roots, Taylor remainders, Bernstein bounds, cut capacities and the peak/variance branch cover. The verifier re-scores both frozen primal arrays at every lag and checks the actual AlphaEvolve basis covering $[1,49109]$ with first missing difference 49110. Optional searches can be replayed with `python3 -B diagnostics_r2.py phase`, substituting `windows`, `grid`, or `primal` for the other experiments. They use NumPy and SciPy. [Original AlphaEvolve construction](https://github.com/google-deepmind/alphaevolve_repository_of_problems/blob/8f447457957deac61e28bf1676746f0753b3b2f8/experiments/difference_bases/difference_bases.ipynb)
