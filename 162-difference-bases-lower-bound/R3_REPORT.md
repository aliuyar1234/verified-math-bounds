# Difference bases and the first autocorrelation constant, round 3

For every integer $n\ge1$ and every finite $A\subset\mathbb Z$ with $\{1,\ldots,n\}\subseteq A-A$,

$$
 |A|^2>2.43448275\,n,\qquad
 \mathsf d^*\ge 2.43448275,\qquad
 C_{1c}\le\frac{4000000}{9737931}=0.410764873975796\ldots .
$$

The unrestricted bound holds for every diameter. The improvement over round 2 is 0.00000225. If $A\subseteq[0,n]$, the stronger conclusion is **$|A|^2>2.43470\,n$**. The latter also applies to every real probability measure of support diameter at most one with the prescribed autocorrelation floor.

The fixed-circle construction at 2.434654377 still lies above the unrestricted lower bound. On the doubled circle, its threshold is crossed whenever the antipodal pair mass is at most 0.0005. A separate exact example explains why positive frequency mixtures alone cannot eliminate the remaining condition.

## Comparison

| Result | Exact value or certified comparison | Meaning |
|---|---:|---|
| Leech, 1956 | $2-2\operatorname{sinc}\theta=2.43446725642244\ldots$ | Unrestricted lower bound |
| Sonny, December 1, 2026 | $40000000/16430687=2.43446911258\ldots$ | Reciprocal of the reported upper bound for $C_{1c}$ |
| Track 162, R1 | $1217239/500000=2.434478$ | Unrestricted lower bound |
| Track 162, R2 | $4868961/2000000=2.4344805$ | Unrestricted lower bound |
| **Track 162, R3** | **$9737931/4000000=2.43448275$** | **Unrestricted lower bound for each finite basis and all line measures** |
| R1 short-circle array | $4182704367006667092434075509582307675159919943729/1717986917329713820945012249365400151654400000000<2.434654377$ | Feasible cost on this one circle |
| R3, zero antipodal mass | $2.434671$ | Doubled-circle lower bound under the stated condition |
| **R3, restricted rulers** | **$24347/10000=2.43470$** | **Every restricted finite ruler** |
| R1 real spline | $872156329865685544009814643/357913939997277214408474624<2.436776645$ | Feasible real-line and doubled-circle cost |

Comparisons refer to these named results. Bernshteyn and Tait gave a qualitative strict improvement. Yang–Liao published a larger integer claim. R1 checks a counterexample to a particular factorization inference used there. Neither the present certificate nor the public references settle worldwide priority for the integer problem. [Bernshteyn–Tait](https://arxiv.org/abs/1901.09411) · [Yang–Liao](https://doi.org/10.1360/SSM-2020-0323) · [Sonny’s v2 certificate and its stated formal scope](https://gocheckyourself.org/reports/gcy-p78-autocorrelation-1c-upper-v2/) · [Constant 1c definition and independent constructions](https://teorth.github.io/optimizationproblems/constants/1c.html)

## 1. From rulers to measures

For a trial cost $c$, set $m=1/c$. A probability measure on the line is feasible if its difference law $G=\mu*\widetilde\mu$ dominates $m\mathbf1_{[-1,1]}dx$. Excluding this floor excludes every larger floor. Given $k$ integer marks, put mass $1/k$ uniformly on each $[a/n,(a+1)/n)$. The autocorrelation density is affine between nodes $j/n$ and equals $nr_A(j)/k^2$ there. All nodes for $|j|\le n$ have a representation. This gives the finite strict inequality. Every nonnegative unit-mass integrable function is itself an admissible probability density, so the same exclusion bounds the supremum defining $C_{1c}$. Conversely, smoothing a feasible measure by a density of support diameter $s<1$ retains its floor on $[-1+s,1-s]$. Rescaling recovers a factor $1-s$ of the original floor.

For restricted marks, thickening gives support diameter up to **$1+1/n$**. The restricted certificate below covers diameter $1.001$ and hence $n\ge1000$. For $n\le1000$, sum $1-\cos(2j\theta/(2n+1))$ over the mandatory signed differences. The full sum over all pairs is at most $k^2$. The resulting lower bound is

$$
 2n+1-\frac{\sin\theta}{\sin(\theta/(2n+1))}
 \ge (n+\tfrac12)(2-2\operatorname{sinc}\theta)>2.43470n .
$$

Here $\sin\theta<0$, and the verifier checks the last comparison at the worst endpoint $n=1000$.

## 2. Fourier and local window estimates

Let $\theta$ minimize $\operatorname{sinc} x=\sin x/x$, and $L=2\pi/\theta$. The root of $\sin x-x\cos x=0$ on $(\pi,3\pi/2)$ is bracketed by $4.493409457909$ and $4.493409457910$. Monotonicity there and the decreasing envelope of the later negative lobes give the global minimum. Project to the circle of length $L$ or $2L$, write $W$ for the projected interval indicator, and write $G=mWdx+H$, $b=H(\mathbb T)=1-2m$, $d(t)=1-\cos\theta t$. Put $z_j=\int e^{ij\theta t}d\mu(t)$. Then

$$
 |z_1|^2+\int d\,dH=D=b+2m\operatorname{sinc}\theta,\qquad
 |z_j|^2\le b+2m\operatorname{sinc}(j\theta).
$$

The verifier partitions $|z_1|/\sqrt{D_{\rm up}}$ into 50 closed intervals and writes $\delta$ for the resulting upper bound on the deficit. The short circle has $W\le2$. The double circle has $W\le1$ and $s_0=H(B_{.15}(L))=G(B_{.15}(L))$. In the short-circle calculation the exceptional-pole term is zero by geometry.

Let $f_r=(1-|t|^2/r^2)_+$, using circle distance. Translate a maximum $p$ of $P_r=f_r*\mu$ to zero. Write $\sigma=\mu|_{B_r}$, $a=\sigma(\mathbb T)$, $v$ for its normalized variance. The right derivative of $P_r$ minus the left derivative at the maximum is $2/r$ times the boundary mass. A maximum forces the boundary mass to vanish. The ordinary derivative then says the seed barycenter is zero. Consequently $p=a(1-x)$ with $x=v/r^2$.

The degree-five polynomial $Q=|\sum_{j=0}^5 w_j e^{ij\theta t}|^2$, with $1000w=(66,174,260,260,174,66)$, has nonnegative cosine coefficients $q_j$, $Q(0)=1$, and $Q\ge1-\kappa t^2$ with $\kappa=\theta^2\sum j^2q_j/2$ or a certified upper bound. The Fourier modulus bounds give $Q*\mu\le U=\sum q_j u_j$ with $u_j\ge|z_j|$. R3 also uses a degree-19 cosine polynomial with coefficients in `maximum_r3.py`. Its power-to-Bernstein coefficients on a subdivision of $[-1,1]$ prove nonnegativity in the cosine variable. Both polynomials bound $f_r$ when their curvature times $r^2$ is at most one.

For an arbitrary arc of radius $s$ with $2s<L-1$, mass $a_s$ and normalized variance $v_s$,

$$
 2a_s^2v_s\le T(s)=16ms^3/3+(2s)^2\delta/d(2s).
$$

Indeed, all internal differences lie in the single-baseline interval and $t^2/d(t)$ increases there. Integrating a quadratic minorant at the barycenter gives $a_s(1-\kappa v_s)\le U$, hence $a_s\le A(s)=(U+\sqrt{U^2+2\kappa T(s)})/2$, truncated at one. Use the best admissible cap. All kernels subsequently applied at a barycenter need only this integrated estimate.

There is a stronger bound for a **concentric** arc $B_s\supset B_r$. Write $h_s=1-\kappa s^2>0$. The seed spends at least $a(1-\kappa v)$ of the same Fourier budget that the annulus spends at rate $h_s$. Therefore

$$
 \mu(B_s)\le A_*(s)=\min\{A(s),[U-a(1-\kappa v-h_s)]/h_s\}.
$$

The code uses this improvement only when the subtracted coefficient is nonnegative.

## 3. Using the line before projecting

This supplies extra information for the unrestricted theorem. Start with a finite probability measure on the line. When two support points are more than one apart, of masses $u,v$, move both masses to the first point with probability $u/(u+v)$, otherwise to the second. Continue until the random measure $\nu$ has support diameter at most one. Conditional expectation preserves every one-body integral. For its difference law a merge changes the conditional expectation by $uv(2\delta_0-\delta_{x-y}-\delta_{y-x})$. Every nonzero short difference therefore retains its original mass in expectation. All terminal differences are short. In particular

$$
 \mathbb E |\widehat\nu(\xi)|^2
 =1-\int_{0<|t|\le1}(1-\cos\xi t)\,dG(t).
$$

For a feasible input the limiting right side is at most $u(\xi)^2=b+2m\operatorname{sinc}\xi$, for **arbitrary real** $\xi$.

Here is the extension used for general measures. Approximate the original law weakly by finite probability laws. Their difference laws converge weakly. The nonnegative integrand with the indicator of the **open** interval $(-1,1)$ is lower semicontinuous, including at the endpoints. Thus the limsup of the expected squared moduli is at most $u(\xi)^2$. For a specified measurable seed and outer indicator, the approximants can additionally preserve their masses and bounded coordinate moments in the limit. One construction is to sample independently from the original law, using the strong law on the finitely many marked observables and on a countable convergence-determining family. Finite support approximation never requires a sample to supply the original continuous interval floor.

For each terminal clique choose the representative of the fixed projected center nearest the midpoint of its support. In these coordinates the entire support lies in $[-1.201,1.201]$, since $1/2+L/2<1.201$. Small centered arcs about zero have their ordinary coordinates whenever their radius is less than $L-1.201$. For bounding a potentially off-center arc about its own barycenter one can instead select the unique lift containing its points. If the arc radius is $s\le .15$, its lifts are separated by a gap $L-2s>1$, and all clique points are within $1+2s\le1.30$ of the chosen barycenter. If it contains no arc points choose any origin inside the clique for the nonnegative test. Reflections and the outcome-dependent translations preserve every Fourier modulus.

Let $P(t)=p_0+\sum p_j\cos(\xi_j t)$ be the kernel in `pruned_r3.py`, normalized at zero and nonnegative on $[-1.32,1.32]$. With $K=\sum|p_j|\xi_j^2/2$, averaging the clique tests and applying Cauchy–Schwarz yields

$$
 a_s(1-Kv_s)\le p_0+\sum |p_j|u(\xi_j).
$$

Indeed the expected contribution of the selected points is at least that quadratic lower bound, by preservation of their original one-body integrals. This estimates an arc of the **original projection**. The same even polynomial bounds the concentric annulus when its radius is at most .15. All points in this annulus have their ordinary coordinates in the midpoint choice of lift. The estimate uses the average of the clique tests.

For $J=\{|t|_L\ge L-1-\rho\}$ and $\rho\le.015$, clique representatives in $J$ satisfy $.383\le|t|\le1.015$. The six kernels from `overlap_kernels_r3.json`, after normalization by their level, majorize the indicator of that band on $[-1.201,1.201]$. They are nonnegative elsewhere in that interval. Subtract the disjoint seed contribution to get

$$
 \mu(J)\le p_0+\sum |p_j|u(\xi_j)-a\max(0,P(0)-Kv).
$$

The three ordinary period-$L$ majorants of R2 give additional bounds of the same form by direct integration. These tests are used separately on each parameter box.

For an actual line support of diameter at most $1.001$, a stronger one-body bound uses both sines and cosines. Reflect the support to place the tested barycenter in its nearer half. The 25 overlapping intervals of possible center positions in `support_r3.py` cover that half, allowing the entire extra 0.001 from thickening. In each bin a different polynomial $P=p_0+\sum(c_j\cos\xi_j t+s_j\sin\xi_j t)$ is nonnegative on the relative support interval. Its spectral bound is $p_0+\sum\sqrt{c_j^2+s_j^2}\,u(\xi_j)$. The linear Taylor term integrates to zero at the barycenter. Here one may use the actual first-mode branch at frequency $\theta$. Maximize the resulting upper bounds over the bins. The restricted proof uses the doubled circle only for the window calculation.

## 4. Mean window test and its finite cover

For any probe radius $t$, put $I_t=\int f_t\,dG$. Its exact baseline gives

$$
 b+4mt/3=I_t+\int(1-f_t)\,dH.
$$

At $t=r$ this implies $p\ge b+4mr/3-\delta/d(r)-s_0$. For any probe take $\rho^2\ge t^2+v$, $e\le at^2/\rho^2$. Averaging the unrestricted quadratic over the centered seed gives $f_\rho*\widetilde\sigma\ge ef_t$, so $eP_t\le f_\rho*G$. Repeat with $\eta^2\ge\rho^2+v$, $e_2\le a\rho^2/\eta^2$. Write $M=2$ on the short circle and $1$ on the double. Outside $B_S$ the baseline charge per point is at most $h=4Mm\rho/(3e)$. On the short circle the alternative bound is $(h/2)[1-\mu(B_S)+\mu(J)]$. This follows by assigning the second baseline copy only to points whose window reaches the overlap.

For clarity, the inherited single-radius test uses the following two inner bounds for $\pi=\mu(B_S)$, $t=r$, and an upper box endpoint $p\le\ell\le U$. First $\int_{B_S}P_r\,d\mu\le U\pi-k(\pi-U)$, where $k=2gU/\kappa>U$ and $Q-f_r\ge g t'^2$ for $|t'|\le2S$. This follows by integrating the difference over $B_S^2$, whose squared differences integrate to twice its mass squared times its variance, and using the barycenter bound. The verifier obtains $g$ from the alternating Taylor minorant $1-\kappa t'^2+(B_4-B_6(2S)^2)t'^4$, with $B_j=\theta^j\sum_i q_i i^j/j!$. Division by $t'^2$ on $[r,2S]$ is minimized at $2S$ under the checked condition $B_4(2S)^4<1$. On the inner interval use $r^{-2}-\kappa$.

The second inner bound is $\ell\pi-V$, where

$$
 V=\left[a^2\{\max(x/2,2x-4x^{3/2}-x^2)-2\kappa r^2x\}-(U-\ell)A(r)\right]_+ .
$$

For scaled independent centered seed samples $Y,Z\in[-1,1]$, $\mathbb E(Y-Z)^2=2x$, and $((Y-Z)^2-1)_+\le 2|YZ|(|Y|+|Z|)+Y^2Z^2$. Taking expectations bounds the discarded tail by $4x^{3/2}+x^2$. Also $\min(1,(Y-Z)^2)\ge(Y-Z)^2/4$. Subtracting the deficit of $Q$ gives the formula.

Add the outer baseline to the smaller inner bound. Using $h_0=\min(h,\ell)$, its maximum is bounded by

$$
 h_0+(\ell-h_0)\min\{A_*(S),(kU+V)/(k+\ell-U)\}-V.
$$

This follows from the crossing of the two affine functions, the second slope after the crossing being negative. For the half-baseline alternative use $h/2\le\ell$ and add $(h/2)\mu(J)$.

For a residual lag with central folded distance $z\in[l,u]$, let $B$ bound the translated $f_\rho$ integral against outer sample points. Its caps are the global bound on $P_\rho$, the repeated-convolution bound $(4Mm\eta/3+\delta/d(l-\eta))/e_2$ when $l>\eta$, and in the central transition

$$
 (1-(S-u)_+^2/\rho^2)\min\{A(\rho),A(u+\rho)-a\}.
$$

The last formula is used where $u\ge S-\rho$. Outside points seeing the window are in $B_{u+\rho}\setminus B_S$. Before $S-\rho$ the spill is zero. The charge per unit residual is $1-f_t+B/e$. Divide by $d$ and take an upper bound over the 12 closed shells through $2S$, followed by the tail. The first six shells divide $[S-\rho,S]$ equally and the next six divide $[S,2S]$ equally, widening endpoints to grid points. For a shell $[l,u]$ use the smaller of $[\min(1,u^2/t^2)+B/e]/d(l)$ and $1/d(t)+B/[e\,d(l)]$. The bound $1-f_t\le d/d(t)$ applies on the central side. On the double circle treat the pole ball separately, then the remaining remote distance is at least $\min(2S,.15)$. This yields an additive error at most $\delta$ times the largest shell coefficient, plus the separate pole charge in section 5.

R3 tests additional radii $t$ on the **same seed**. Let $\beta=\mu-\sigma$. For $t\le r$, $\|P_t\|_\infty\le p$. For $t>r$, interpolate $f_t\le (r/t)^2 f_r+[1-(r/t)^2]\mathbf1_{B_t}$. Denote the resulting cap by $p_t^+$. For a point outside $B_r$, the fraction of seed potential it sees is at most

$$
 T_0=\min\left(1,\min_{0<g\le r}\{[1-(r-g)^2/t^2]_++v/g^2\}\right).
$$

Split the seed at distance $g$ from its barycenter and use the second-moment inequality on the outer portion. With $S\ge r+t$, the first orientation containing a seed sample costs at most $a p_t^+$. The opposite seed–bulk orientation costs at most $a T_0[A_*(r+t)-a]$. Both points of a bulk–bulk pair with first point in $B_S$ and lag within $t$ lie in $B_{S+t}\setminus B_r$. Adding the outer baseline gives the upper estimate

$$
 a p_t^+ + aT_0[A_*(r+t)-a]+h(1-a)
  +[A_*(S)-a]\,[A_*(S+t)-a-h]_+ .
$$

For the overlap alternative replace $h$ by $h/2$ and add $(h/2)\mu(J)$. The residual spill here starts at $S-\rho$ and uses the global and repeated-convolution caps. Any single contradiction excludes its box. The recursive cover bounds $a=p/(1-x)$, $2a^2r^2x\le T(r)$, and discards a box only when a necessary inequality fails throughout. Otherwise it bisects on closed intervals. The depth limit raises an exception upon an unresolved branch.

## 5. Antipodal mass, diffuse arcs and winding

For a pole lag, the old global cap on $P_\rho$ can be replaced by

$$
 P_\rho(y)\le\mu(B_{.15+\rho}(L))
 \le\frac{U-a(1-\kappa v)}{\min_{|u|\le .21}Q(u)}
 \quad(\rho\le .06).
$$

The two spatial regions are disjoint and the kernel $Q$ is $L$-periodic. The cosine amplitude $2\sum_{j=0}^2w_j\cos((5/2-j)\theta u)$ is positive and decreasing on this interval, as checked at its endpoint. This proves the estimate for arbitrary measures, with no atom assumption. The pole charge is $(1+P_\rho^{\rm cap}/e)s_0$. Also $a^2\le4mr+b-s_0$ since all same-seed differences lie in $B_{2r}(0)$, disjoint from the exceptional arc. This latter inequality by itself still permits substantial $s_0$.

For another direct split estimate, take two arbitrary restrictions to arcs of radii $r_0,r_1$ at 0 and $L$, with masses $a_0\ge a_1>0$, $a=a_0+a_1$, $q=5\theta/2$, $w=.398-r_0-r_1$. Test actual short lags with $(1-\cos qt)\mathbf1_{|t|\le w}$. Its required integral is at least $2mw(1-\operatorname{sinc}(qw))$. The bulk self-term is at most $(1-a)^2$ by subtracting its squared Fourier modulus from the untruncated integral. The same-arc self terms are bounded by $q^2\sum_i a_i^2 r_i^2$. The cross-arc terms miss the test.

For each short arc–bulk pair, sample an independent partner from the other normalized arc. Its lag lies in $L+[-.398,.398]$, strictly outside the baseline. The square roots of $1-\cos$ obey the triangle inequality by the chord formula. The short test's square root is at most $5/2$ times the partner's $d^{1/2}$, plus $q(r_0+r_1)/\sqrt2$. Indeed $\sin(5t/2)/(5t/2)\le\sin(t)/t$ on the half-angle range used. In both orientations the partner's $d$-integral costs at most $(a_0/a_1)\delta$, since the charged ordered pair types are disjoint. Minkowski's inequality and $2a(1-a)\le1/2$ bound the remaining integral by

$$
 \left(\tfrac52\sqrt{(a_0/a_1)\delta}+q(r_0+r_1)/2\right)^2 .
$$

At $c=2.434654377$, $a\ge .4$, the checked bounds on $a_1/a_0$ are 0.015 for both radii 0.0001, 0.020 for radii 0.001 or 0.002, and 0.050 for radii 0.005. R2's sharper 0.013 holds for genuine atoms. A pair of seed and bulk cannot meet the pole when the bulk excludes $B_{.15+r}(L)$. Two exterior points can still form such a pair.

There is a second, universal geometric test for those exterior pairs. Let $\epsilon=.05$, and let $A_\epsilon$ bound every physical radius-$\epsilon$ arc. For a projected midpoint $u$ define

$$
 F_\epsilon(u)=\int_{|z-u|_L<L-1-\epsilon/2}
 d((|z-u|_L-\epsilon/2)_+)\,d\bar\mu(z).
$$

Here $\bar\mu$ denotes the short projection. If $X,Y$ differ by $L+e$, $|e|\le\epsilon$, take the midpoint of their two nearby short projections. For a third sample counted in $F_\epsilon$, one of its physical differences from $X,Y$ is forbidden, at the indicated minimum weight. Integrate over the three independent samples. Any forbidden ordered pair can be charged through either endpoint, with at most $A_\epsilon$ choices in measure for the remaining partner. The portion of the pole outside $B_\epsilon(L)$ costs at least $d(\epsilon)$ per unit. Thus

$$
 s_0\le \frac{2 A_\epsilon\delta}{\inf_u F_\epsilon(u)}
                +\frac{\delta}{d(\epsilon)}
$$

whenever the infimum is positive. At $c=2.43450$, $A_\epsilon<.417$. If the infimum is at least .001732 then $s_0<.006999$, contradicting the doubled-circle window certificate. Consequently any survivor there must have **both** a sufficiently large pole mass and a midpoint with weighted short-neighbor mass below .001732. The four-arc winding argument alone bounds lifts of particular projections. This three-sample implication applies to every projected law. The verifier bins each frozen projection into 1,024 equal cells and bounds the kernel from below for all pairs of cells, allowing one cell of separation error. This gives infima above .0268349 for the circle witness and .0251487 for the line spline. The kernel is bounded by one because $L-1-.05<L/4$. Thus every survivor at 2.43450 must have total variation distance **greater than .02510 from the frozen short-circle projection and greater than .02341 from the projected real spline**. Total variation here is the supremum of event-probability differences. A uniform lower bound on the infimum for every projected measure remains open.

## 6. Obstruction to frequency mixtures and the primal search

At $c=2.43450$, positivity at frequency $5\theta/2$ implies $2s_0\le b+2m\operatorname{sinc}(5\theta/2)+(25/4)D$, so $s_0<.053745$. At the pole use $1-\cos(5\theta(L+u)/2)=1+\cos(5\theta u/2)\ge2-(25/4)d(u)$. This works for all odd translates on the real line through the doubled projection.

The following explicit **positive pair law** shows the limitation of every positive mixture of real-frequency tests. Set $s_1=.05168,s_5=.00123,s_7=.00021$, $s=\sum s_j=.05312$. Add mass $b-s$ at zero and mass $s_j/2$ at each of $\pm jL$ to the interval baseline. Its Fourier transform is

$$
 1-2m+2m\operatorname{sinc}\xi-\sum_{j=1,5,7}s_j(1-\cos(jL\xi)).
$$

The verifier proves it exceeds $1/200000$ on $[0,12]$ by checking nodes $1/1000$ apart, using a second-derivative interpolation error. Beyond 12 the bound $b-2s-2m/12>0$ applies. Thus the best universal upper bound on the pole obtainable from baseline, residual positivity and nonnegative Fourier transform alone lies **between .05312 and .053745**. This brackets the optimum of that relaxation. The pair law has no claimed nonnegative autocorrelation factor. The desired bound of .003 would need that additional structure.

For the total residual mass on **all** real wells $B_{.15}(jL)$, $j\ne0$, the bracket at $c=2.43450$ is **.06168 to .063708** for the Fourier-positivity relaxation. For the upper bound also average the frequencies $\theta+s$ for $s$ uniform on $[-.3,.3]$. The spatial cost is $w(t)=1-\cos(\theta t)\operatorname{sinc}(.3t)$. Its budget is $b+2m\,\mathbb E_s\operatorname{sinc}(\theta+s)$. Let $v_1,v_2$ be lower bounds on $w$ in the odd and nonzero even wells respectively. On the first eligible absolute well, the verifier uses .001-wide intervals for the displacement, monotonic cosine and a Taylor upper bound on sinc. For all subsequent wells, sinc decreases up to its first zero and is at most $1/\pi$ afterwards. Thus the total mass is at most $[\mathrm{budget}+(v_2-v_1)s_0]/v_2$. At the fixed-circle threshold the same argument gives **.064436**. For the lower side at $c=2.43450$, add symmetric masses totaling .05230 at $\pm L$ and .00938 at $\pm2L$, with the remaining residual at zero. Its Fourier transform is positive by the same node-and-curvature test through 16 and the tail bound beyond 16. The exact optima inside the two reported brackets remain undetermined.

The exploratory doubled-circle search optimized one atom and seven controls dividing diffuse mass between opposite sides. Its 512-cell half-period candidates were rescored at 8192 cells, with small adjustments for strict pole feasibility. Frozen integer arrays give **upper bounds** on the constrained infima. For each half-cell the atom–step contribution is constant and the diffuse autocorrelation is affine. Take the smaller adjacent node for the whole cell, including the cell meeting lag 1. For the pole integral sum fully contained cells, using the same lower endpoint rule and the upper mass normalization.

| Required $s_0$ | Certified $s_0$ at least | Feasible cost less than |
|---:|---:|---:|
| .001 | .00102972 | 2.4385940 |
| .005 | .00502671 | 2.4440108 |
| .010 | .01002333 | 2.4508746 |
| .050 | .05025723 | 2.5013551 |

This search found no example below 2.4367. It supplies no global lower bound on a constrained minimum. In particular, empirical costs above 2.437 cannot rule out a different competitor below 2.434654377.

## 7. Ablations, reproduction and formalization

| Hypotheses or method | Certified exclusion |
|---|---:|
| R2, arbitrary short projection | 2.4344805 |
| R3, short projection only, coupled probes and common annular budget | 2.4344808 |
| R3, unrestricted line, nonharmonic pruning and weighted overlap tests | **2.43448275** |
| R3, doubled circle, $s_0\le .007$ | **2.43450** |
| R3, doubled circle, $s_0\le .002$ | **2.43460** |
| R3, doubled circle, $s_0\le .0005$ | **2.4346544** |
| R3, doubled circle, $s_0=0$ | **2.434671** |
| R3, support diameter $\le1.001$ | **2.43470** |

For the first of the old 50 angular branches, at $c=2.434481$ and $r=.0101$, R2 left the box $p\in[.40231688041099,.40231698756134]$, $x\in[0,.00000056838156]$. A zero-variance endpoint survives that test. This motivates the shared Fourier budget and the nonharmonic test on the line. A correction proportional only to variance would vanish at that endpoint. The table gives the values attained in these runs. Optimality is open.

Run `python3 -B -O verify_r3.py` from this directory. The unrestricted cover closes 2,154 rectangles at seed radius .011. The restricted cover closes 6,044 at radius .039. Each covers all 50 first-mode intervals. The proof uses integer fixed point with directed rounding, rational roots, Taylor remainders and interval endpoints throughout. In the numerical tables displayed digits are rounded outward. The script rechecks the R1 full-lag circular and real witnesses, six small ruler examples, direct coverage and first gap for the 360-mark AlphaEvolve basis, and the four new forced-pole arrays. R1 and R2 files remain intact. For trigonometric tables the step rotation uses rational Taylor polynomials, with each component error below two fixed-point units including rounding. As long as the vector norm is below two, rotating and flooring adds less than twelve units of Euclidean error per step. Induction gives the stated $12n/\mathrm{scale}$ bound and preserves the norm condition for these table sizes. Linear interpolation adds at most $\sup|P''|h^2/8$ on a cell of width $h$. For polynomials in the cosine variable, nonnegative Bernstein coefficients imply nonnegativity because the Bernstein basis is nonnegative and sums to one. The optional search scripts can use SciPy or NumPy. Neither package is required by the verifier.

A Lean formalization would need the finite barycentric pruning identity, weak approximation with finitely many marked observables, the maximum-window derivative and barycenter lemma, the reflected-window convolution inequality, and the three-sample pole counting lemma. The directed roots, polynomial node interpolation, shell inequalities and closed rectangular cover are finite arithmetic suitable for independent replay. The code checks these finite decisions. The measure-theoretic bridges above are prose proofs and no Lean theorem is claimed.
