# Unrestricted difference bases, round 1

**For every integer $n\ge1$ and every finite $A\subset\mathbb Z$ with $[1,n]\subset A-A$,**

$$
 |A|^2>\frac{1217239}{500000}\,n=2.434478\,n.
$$

Consequently $\mathsf d^*\ge 2.434478$. Leech's constant is $2.43446725642244\ldots$, so the explicit gain exceeds $0.00001074$. The requested $2.435$ remains open in this work. There is a concrete obstruction to obtaining it at Bernshteyn and Tait's fixed frequency. A certified probability measure satisfies **all** the constraints on their circle at cost less than **2.434654377**.

| Problem | Certified lower bound from this report | Certified upper bound from this report |
|---|---:|---:|
| Bernshteyn–Tait circle, $2+\mathsf a$ | 2.434478 | 2.434654377 |
| Real-line measure relaxation, $c_{\mathbb R}$ | 2.434478 | 2.436776645 |
| Full Bohr measure relaxation | 2.434478 | 2.436776645 |
| Unrestricted integer bases, $\mathsf d^*$ | 2.434478 | No new integer construction |

The circle interval has width less than 0.000177. The real-line and full Bohr infima are equal, by the explicit cutting argument below. Neither endpoint construction establishes the exact infimum. A continuous witness alone gives an upper bound only for its relaxation.

## Prior work and the conflicting bound

Bernshteyn and Tait proved a strict improvement over Leech without specifying its size. At equality their argument extracts an actual atom, then tests the remaining probability measure. Their final question defines $\mathsf a$ on one particular circle. The problem of whether $2+\mathsf a=\mathsf d^*$ remains distinct from the real-line optimization. [Bernshteyn–Tait, Theorem 1.3 and concluding question](https://arxiv.org/abs/1901.09411)

Yang and Liao published **$\mathsf d^*>2.4421$** in 2022. Their equation (4.4) infers a positive-measure decomposition involving a square root of the residual in (4.3). Positivity of the residual does not supply such a factor inside the original measure. The circle witness below satisfies (4.3) below 2.435 and therefore rules out a contradiction from that circle identity alone. A December 3, 2026 preprint also identifies the factorization issue and claims an upper bound below 2.436778 for *restricted* rulers, which would carry over to unrestricted rulers. I have not independently verified its combinatorial transfer. I assign no unconditional priority or world-record status here. [Yang–Liao, Theorem 1.3 and equations (4.3)–(4.5)](https://doi.org/10.1360/SSM-2020-0323) · [December 3 transfer preprint](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/versions/v1/)

The reciprocal of the real-line cost is the Barnard–Steinerberger autocorrelation constant. A December 1, 2026 certificate by Sonny gives an upper bound of $0.410767175$ for that constant, corresponding to $2.43446911258\ldots$ here. Its concentration estimate and separation of the concentrated part from the remainder motivate the argument below. Our certificate uses a different parabolic window and charges spread within the concentrated part against the Fourier error. SeanSagait's separately checked real-line construction gives a slightly better ceiling of about $2.4367766378$ than our independent spline. [Sonny, v2](https://doi.org/10.5281/zenodo.24730598) · [Autocorrelation constant and construction references](https://teorth.github.io/optimizationproblems/constants/1c.html)

## 1. Exact transfer from an arbitrary finite basis

Let $k=|A|$. Put mass $1/k$ uniformly on each interval $[a/n,(a+1)/n)$, $a\in A$, and write $f$ for the resulting probability density. If $r_A(j)=|\{(a,b):a-b=j\}|$, its autocorrelation takes the value $nr_A(j)/k^2$ at $j/n$ and is affine between consecutive nodes. This follows by computing the overlap of two equal intervals. At node zero $r_A(0)=k$, and at all the other nodes from $-1$ through $1$, $r_A(j)\ge1$. Hence

$$
 f*\widetilde f\ \ge\ (n/k^2)\mathbf1_{[-1,1]}.
$$

This works for each $A$, even when its diameter is arbitrarily large. If $k^2/n\le C=1217239/500000$, it produces a real-line probability measure with autocorrelation at least $m=1/C$ on the interval. This interpolation is also the finite transfer used in generalized difference-basis work. [Kravitz, Theorem 3.1](https://arxiv.org/abs/2004.06611)

Let $\theta$ minimize $\sin x/x$ for $x>0$, $L=2\pi/\theta$, and $\mathbb T_L=\mathbb R/L\mathbb Z$. Periodization gives a probability measure $\mu$ on this circle. Its difference law $G=\mu*\widetilde\mu$ satisfies

$$
 G=mW(x)\,dx+H,\qquad W(x)=\sum_{j\in\mathbb Z}\mathbf1_{[-1,1]}(x+jL),\qquad H\ge0.
$$

Here $dx$ is length measure, $b=H(\mathbb T_L)=1-2m$, $W\le2$ almost everywhere, and $W=1$ on the arc $|x|<L-1$. Throughout, $|x|$ means distance to zero on the circle. We will exclude this decomposition for *any* circle probability measure, including singular ones.

## 2. Five Fourier modes bound the mass in every short arc

Write $z_j=\int e^{ij\theta x}d\mu(x)$, $d(x)=1-\cos(\theta x)$, and $D=b+2m\operatorname{sinc}(\theta)$. Fourier transformation gives

$$
 |z_1|^2+\int d(x)\,dH(x)=D,\qquad
 |z_j|^2\le b+2m\operatorname{sinc}(j\theta)\quad(j\ge1).
$$

The verifier splits the possible range of $|z_1|$ into four quarters of $[0,\sqrt{D_{\rm up}}]$, where $D_{\rm up}$ is a rational upper bound for $D$. In each case let $\delta$ bound $\int d\,dH$, using the lower endpoint for $|z_1|$.

Use $w=(66,174,260,260,174,66)/1000$ and define

$$
 Q(x)=\left|\sum_{j=0}^5 w_j e^{ij\theta x}\right|^2=q_0+\sum_{j=1}^5q_j\cos(j\theta x).
$$

All $q_j$ are positive and sum to one. In each branch take $U=q_0+\sum q_j u_j$, rounded up, where $u_j$ are the modulus bounds above with the branch upper endpoint for $u_1$. Then $Q*\mu\le U$ everywhere. Also $Q(x)\ge1-\kappa |x|^2$, where $\kappa\ge\theta^2\sum j^2q_j/2$. The small integer weights come from solving a six-by-six Toeplitz quadratic minimization with symmetric weights, then rounding. Their derivation is replayed, and only the stated elementary properties are needed for validity.

For an arc of radius $s$ with $2s<L-1$, let $a$ be its mass and $v$ the variance of its restriction normalized to mass one, in real coordinates on that arc. The unnormalized sum of squared differences within the arc is $2a^2v$. Thus

$$
 2a^2v\le T(s):=\tfrac{16}{3}ms^3+\frac{(2s)^2}{d(2s)}\delta.
$$

Indeed, the contribution of the baseline to the integral of $x^2$ over $[-2s,2s]$ is $16ms^3/3$, and $x^2/d(x)$ increases on $[0,L/2]$ because $\sin y/y$ decreases on $[0,\pi/2]$. All arcs in the certificate also satisfy $2s<L/2$. Integrating $Q$ about the arc's center of mass gives $a-\kappa av\le U$. Therefore the mass of **every** such arc is at most

$$
 A_s=\frac{U+\sqrt{U^2+2\kappa T(s)}}2. \tag{1}
$$

## 3. A window inequality that also detects spread inside the arc

Define $f_r(x)=(1-|x|^2/r^2)_+$ and $P_r=f_r*\mu$. For all radii at which we use the Fourier cap, $\kappa r^2<1$, so $f_r\le Q$ and $P_r\le U$. We know the baseline contribution exactly. Writing $I_r=\int P_r\,d\mu$ gives

$$
 J_0:=b+4mr/3=I_r+\int(1-f_r)\,dH. \tag{2}
$$

Suppose we already know an arc of radius $t$ has mass $a\ge p>0$. Call its restricted measure $\sigma$, translate its barycenter to zero, and retain $v$ for its normalized variance. Its support is inside $B_{2t}(0)$. Partition $0\le v\le T(t)/(2p^2)$ into rational subintervals $[v_l,v_h]$. For each, take $\rho\ge\sqrt{r^2+v_h}$ and $0<e\le pr^2/\rho^2$. Then

$$
 f_\rho*\sigma\ge e f_r,\qquad eP_r\le f_\rho*G. \tag{3}
$$

For $|x|\le r$, integration of the untruncated quadratic gives $a[1-(x^2+v)/\rho^2]\ge e f_r(x)$. Circle distance can only shorten the distance in the quadratic. Outside the window, positivity suffices. The same calculation holds for the reflected restriction. Convolving that inequality with $\mu$ and using $\widetilde\sigma\le\widetilde\mu$ proves the second assertion.

Choose $S\ge2t$, with $D_1=S-\rho>0$. On averaging (3) over $|u|>S$, the baseline contributes at most $h\,\mu(|u|>S)$, where $h=8m\rho/(3e)$. This uses $W\le2$ and $\int f_\rho=4\rho/3$. A point $y$ of the residual $H$ contributes to this outer integral only when $|y|\ge D_1$. Its multiplier is at most $q/e$, where $q$ bounds $P_\rho(y)$ on that region.

We can always use $q=1$, or $q=U$ if $\kappa\rho^2<1$. A sharper option follows by applying (3) a second time with $\eta\ge\sqrt{\rho^2+v_h}$, $e_2\le p\rho^2/\eta^2$. When $D_1>\eta$, we may take the smaller cap

$$
 q\le\frac{8m\eta/3+\delta/d(D_1-\eta)}{e_2}
$$

in the sense that the right side is another admissible upper bound for $P_\rho$. The residual inside a ball of radius $\eta$ about such a $y$ costs at least $d(D_1-\eta)$ per unit mass in the deficit.

For the inner integral, assume $P_r\le\ell\le U$ everywhere and put $\pi_S=\mu(B_S)$. Its first upper bound is $\ell\pi_S$. On $\sigma\times\sigma$ we improve it using

$$
 Q(x-y)-f_r(x-y)\ge\gamma |x-y|^2,
 \qquad \gamma=\min(r^{-2},(2t)^{-2})-\kappa>0.
$$

In fact the integral of $P_r$ over $\sigma$ is at most $Ua-2a^2v\gamma$, since $Q*\mu\le U$ and $Q-f_r\ge0$ everywhere. On the rest of the inner arc the bound $\ell$ still applies. By (1), the following amount can therefore be deducted from $\ell\pi_S$:

$$
 V=\max\{0,2p^2v_l\gamma-(U-\ell)A_t\}. \tag{4}
$$

Finally $1-f_r(x)\le d(x)/d(r)$ on the entire circle, by the same monotonicity used for $T$. On $|x|\ge D_1$ the combined residual multiplier in (2) is at most $1+q/e$. Thus the *total* residual charge is at most

$$
 E=\delta\max\{1/d(r),(1+q/e)/d(D_1)\}.
$$

Combining these estimates and using $\pi_S\le A_S$, whenever $\ell\ge h$ we have the necessary inequality

$$
 \boxed{\quad b+4mr/3\ \le\ A_S\ell+(1-A_S)h+E-V.\quad} \tag{5}
$$

If (5) fails on every variance subinterval, some center has $P_r>\ell$. Its radius-$r$ arc has mass larger than $\ell$ and can serve as the next seed. If $\ell=U$, failure is a contradiction. This method needs no limit measure or qualitative compactness step.

## 4. Rational certificate and finite results

For the first seed take $t=0.00492077$. The mean mass of a radius-$t$ arc centered at a sample from $\mu$ is $G(B_t)\ge b+2mt-\delta/d(t)$, which gives the initial $p$. The successive fixed pairs $(r,S)$ are

| Step | $r$ | $S$ |
|---:|---:|---:|
| 1 | .00600533 | .01984090 |
| 2 | .00732894 | .01796013 |
| 3 | .00809642 | .01984090 |
| 4 | .00894427 | .02191863 |

Each step divides the possible variance into 24 closed intervals, all checked by (5). The following decimal figures are display approximations. The program uses the full rational lower bounds between steps.

| Quarter of first-mode range | Step 1 | Step 2 | Step 3 | Step 4 |
|---|---:|---:|---:|---:|
| 1 | .326409686 | .391985991 | .402421501 | contradiction |
| 2 | .330700078 | .394114328 | contradiction | |
| 3 | .343255550 | .401067678 | contradiction | |
| 4 | .362633313 | contradiction | | |

The verifier brackets $\theta$ in $[4.493409457909,4.493409457910]$ using the signs of $\sin x-x\cos x$. Its derivative is $x\sin x<0$ on $(\pi,3\pi/2)$. This root gives the global sinc minimum by monotonicity on the first negative lobe and the envelope $1/|x|$ on later negative lobes. Machin's formula and alternating arctangent series bracket $L/2$. The proof uses rational Taylor remainders for sinc, $1-\cos x\ge x^2/2-x^4/24$ at small positive arguments, and upward integer square roots. The denominator for directed rounding is $10^{18}$. Bisection only chooses new rational seeds. Each seed is then independently tested against all 24 branches. Errors raise exceptions even under `python -O`.

This proves the headline for all $n$, equivalently $D(n)\ge\lfloor\sqrt{1217239n/500000}\rfloor+1$. For small $n$ one can also retain Leech's finite bound $k^2\ge 2n+1-\sin\theta/\sin(\theta/(2n+1))$, obtained by summing $1-\cos(2j\theta/(2n+1))$ over mandatory ordered differences. The verifier checks the small optimal rulers at $n=1,3,6,7,12$, an example with diameter greater than $10^{18}$, and the 360-mark Leech–Golay-type AlphaEvolve basis. Direct enumeration gives coverage through 49109, first missing difference 49110 and diameter 55033. On this basis, interval evaluation of all five Fourier inequalities gives minimum slack greater than 0.0646. [AlphaEvolve's original construction data, pinned version](https://github.com/google-deepmind/alphaevolve_repository_of_problems/blob/8f447457957deac61e28bf1676746f0753b3b2f8/experiments/difference_bases/difference_bases.ipynb)

## 5. Two independently scored primal measures

Use an unnormalized positive measure of mass $M$. If its autocorrelation dominates $g$ times the required baseline, its normalized cost is at most $M^2/g$. A feasibility check gives a ceiling, regardless of how its parameters were found.

**Real line.** Put an atom of mass $626600000/10^9$ at zero and a nonnegative linear spline with 16,384 equal intervals on $[0,1]$. Each knot height is an integer divided by $10^9$. The search iterates the pointwise update $h(t)\leftarrow\max(0,[1-(h*\widetilde h)(t)]/a)$ with damping, where $a$ is the atom mass. For $0<t<1$ the autocorrelation density is $ah(t)+(h*\widetilde h)(t)$. Between consecutive grid nodes this is a cubic polynomial. The product of the linear pieces is quadratic in the integration variable and the overlap endpoints depend linearly on the shift.

We evaluate each cubic exactly at its endpoints and at both trisection points. For linear functions with endpoint values $(a,b)$ and $(c,d)$ on a cell of width $h$, the integrated product is $h(2ac+ad+bc+2bd)/6$. The minimum of the four cubic Bernstein coefficients bounds the polynomial from below throughout that cell. At zero and one we use the one-sided density limits, which suffice for measure domination. This verifies

$$
 c_{\mathbb R}\le\frac{872156329865685544009814643}{357913939997277214408474624}<2.436776645.
$$

Arbitrary measures and integrable densities have the same real-line infimum. Convolve a feasible measure with a probability density supported on an interval of diameter $s$. Its autocorrelation retains the baseline on $[-1+s,1-s]$. Dilating by $1/(1-s)$ preserves a fraction $1-s$ of the floor on $[-1,1]$. This proves the claimed reciprocal relation to the function formulation without a tightness assumption.

**Bernshteyn–Tait circle.** Write $h=L/2\in(0.699155659642,0.699155659644)$ and $N=131072$. Divide each half-circle into $N$ equal intervals. Use an atom $a=623141788/10^9$ at zero and constant densities $w_i/10^9$ on the $2N$ cells in positive cyclic order. The search chooses how to divide the density between $t$ and $-t$. This freedom matters where the two copies of $[-1,1]$ overlap. A radial fixed-point update supplies the required sum of the opposite densities. All orientation parameters, the update and the resulting integer witness are supplied.

Let $R_j=\sum_i w_iw_{i+j\bmod 2N}$ and write $D=10^9$. On positive cell $j$ the autocorrelation density is bounded below by

$$
 a(w_j+w_{2N-1-j})/D+
 \frac{h_{\rm lo}}{ND^2}\min(R_j,R_{j+1}).
$$

The first term counts both atom–density cross terms. The diffuse autocorrelation is affine between nodes. Divide the bound by one when the whole cell has $W=1$, and by two otherwise, treating the cell that contains the jump conservatively. The mass has upper bound $a+h_{\rm hi}\sum w_i/(ND)$. Their ratio gives

$$
 2+\mathsf a\le
 \frac{4182704367006667092434075509582307675159919943729}
 {1717986917329713820945012249365400151654400000000}
 <2.434654377.
$$

Each lag array is extracted by a carry-free integer polynomial product. These checks cover all real lags, including cell interiors. With each witness's own certified cost, outward rational quadrature also checks the five Fourier inequalities used in the dual. The minimum slacks exceeded $0.0007987$ on the line and $0.0000754$ on the circle. The circle witness satisfies the entire measure domination condition, including positivity of the residual, and hence every finite Toeplitz condition at this frequency.

**Direct check of the disputed square-root step.** The same witness remains feasible at $c=2.435$. Rotate it so that its first Fourier coefficient is positive real, as used in Yang–Liao's first-mode calculation. Put $\beta=\sqrt{1-2/c}$ and let $z_j$ denote the coefficients before rotation. The real part required by their equations (4.4)–(4.6) at mode five is

$$
 \operatorname{Re}\eta_5=
 \frac{\operatorname{Re}\!\left(z_5\overline{z_1}^{\,5}/|z_1|^5\right)
 -\sqrt{|z_5|^2-(2/c)\operatorname{sinc}(5\theta)}}{1-\beta}.
$$

The rational outward calculation gives a numerator **less than $-(1-\beta)-0.1619$**. In particular $\operatorname{Re}\eta_5<-1$, which no probability measure can satisfy. To audit the phase division, if the computed centers for $z_1,z_5$ have errors $e_1,e_5$ and $R=|z_1^{\rm est}|+e_1$, the error in the unnormalized numerator $\operatorname{Re}(z_5\overline{z_1}^{\,5})$ is at most $e_5 R^5+5|z_5^{\rm est}|R^4 e_1$. Its upper bound is negative and $|z_1|$ is bounded away from zero. Division by $R^5$ therefore gives a valid upper bound. This exhibits the precise failure of the inference for the specified phases. It makes no claim that the integer-basis statement is false independently of the disputed transfer.

## 6. Long circles recover the full real-line relaxation

Let $c_P$ denote the relaxed cost on a circle of circumference $P>2$, with the projected interval baseline. Then

$$
 c_P\le c_{\mathbb R}\le (1+1/P)^2c_P. \tag{6}
$$

Projection proves the first inequality. For the other direction, start with any feasible circle probability measure. Choose a cut $s$ for which the forward arc of length one has mass at most $1/P$. Such a cut exists by averaging over $s$. Lift the circle to $[s,s+P)$. Copy the part in its first unit onto $[s+P,s+P+1)$, retaining all original mass. For a pair with oriented circular difference $0<t\le1$, either its ordinary representatives already have difference $t$, or the point that must be moved forward by $P$ lies in the first unit. The copied point supplies the missing difference. Integrate any nonnegative test function on $(0,1]$ over these two disjoint classes of pairs to obtain domination as measures. Negative lags follow by symmetry. The new total mass is at most $1+1/P$, proving (6) after normalization. The half-open choice of representatives works for atoms.

In particular $\lim_{P\to\infty}c_P=c_{\mathbb R}$, with an explicit error. If the full Bohr problem means probability measures on the Bohr compactification of the real line with the **pushforward of interval Lebesgue measure** as baseline, its cost equals $c_{\mathbb R}$. Push a real witness forward for one inequality. For the other, project any Bohr witness to every long circle via its character of frequency $2\pi/P$, then apply (6).

There is also a finite approximation with a quantitative guarantee. Let $P\ge3$ and $K$ be integers, $0<s<1/2$, and $T=1-2s$ with $KT$ an integer. On the simplex of $PK$ nonnegative bin masses define

$$
 u=\max_p\min_{0\le j\le KT} K\sum_i p_i p_{i+j\bmod PK}.
$$

Writing $m_{\mathbb R}=1/c_{\mathbb R}$ gives

$$
 \frac{Tu}{(1+T/P)^2}\le m_{\mathbb R}\le u+\frac{2}{Ks^2}. \tag{7}
$$

For the left inequality the step density $Kp_i$ gives the node values exactly, with linear interpolation at every lag. Use the cut-and-copy construction with strip width $T$, then dilate the resulting line measure by $1/T$. For the right inequality project any feasible real measure to the circle and convolve it with the triangular probability density $(1-|x|/s)_+/s$. Its difference law still dominates the original floor on $[-T,T]$. The smoothed density has Lipschitz constant at most $1/s^2$. Replacing it by cell averages changes it by at most $1/(Ks^2)$ in supremum norm. The autocorrelation changes by at most twice that because both densities have integral one. Equation (7) provides a rigorous accuracy target for a finite global solver. A local optimizer for $u$ certifies only the constructive direction.

There is an entirely rational exhaustive version. Restrict $p$ to denominator $H$ and let $u_H$ be the resulting maximum. Rounding $Hp_i$ down and distributing the leftover units to the largest remainders gives an admissible vector at $\ell^1$ distance at most $PK/H$. Every cyclic correlation changes by at most twice that distance before multiplying by $K$, since the entries of both probability vectors are at most one. Hence $u_H\le u\le u_H+2PK^2/H$. These brackets and (7) determine the unrestricted real-line value to any prescribed accuracy in principle. R1 did not enumerate a grid fine enough to give a stronger numerical bound.

## 7. Discrete constraints and the next round

**The fixed-circle obstruction.** At $2.435$ there is already a feasible witness on this circle. Larger Toeplitz matrices and arbitrary polynomials in the same Fourier modes cannot rule it out. A real-line witness pushes forward to any finite tuple of frequencies. Thus $2.436776645$ is a separate ceiling for these pure measure arguments. Equations (6) and (7) describe how to retain information lost on the short circle. A first test for a multi-frequency certificate is to exclude the *explicit* short-circle witness when lifting to a circle of twice the period, without excluding the real spline. Beating the short-circle ceiling requires a universal exclusion of all feasible lifts at the proposed threshold.

**Finite rank checks.** At the Leech equality data, a local phase search found numerical positive-semidefinite fits for the first 24 harmonic moments on the original circle. This is diagnostic only. A separate semidefinite search on physical grids of 12, 20, 32, 48, and 64 intervals relaxed the pair-mass matrix to be positive semidefinite and entrywise nonnegative. Its dual values in the cost normalization were approximately 2.42938, 2.43264, 2.43375, 2.43415, and 2.43429. None improves Leech. The proof above uses positivity of one underlying measure at a selected center, which the relaxed pair-mass matrix can lose.

These numerical searches can be replayed with `python3 -B explore_relaxations.py --grid 12 20 32 48 64 --phase 5 12 24`. They use SciPy and CVXPY and are independent of the exact verifier.

**A finite pruning identity.** Suppose a probability vector on a finite set has two support points $x,y$ with $|x-y|>n$, of masses $a,b$. Move their combined mass to $x$ with probability $a/(a+b)$ and to $y$ otherwise. Every interaction with a third point is preserved in expectation. The expected change in the difference law is exactly $ab(2\delta_0-\delta_{x-y}-\delta_{y-x})$. After finitely many steps each outcome has diameter at most $n$, and the original masses at every nonzero short lag are preserved **in expectation**. If $G$ is the original difference law, the mean squared modulus of a Fourier coefficient at frequency $\xi$ increases by $\int_{|t|>n}(1-\cos(\xi t))\,dG(t)$. The expected Fourier coefficient itself is unchanged, so this expression is its variance across outcomes. A piecewise-linear short-lag test can also be transferred exactly to a grid by rounding all positions with one common uniform shift. At spacing $h$, a pair at separation $(j+v)h$ rounds to $jh$ or $(j+1)h$ with probabilities $1-v,v$. These identities support future cut or branch certificates. Selecting one clique with simultaneous coverage at every lag would require a further argument.

**The missing discrete estimate.** For disjoint dense and diffuse parts $B,D\subset A$, let $r_E(h)$ count ordered differences within $E$ and $s(t)$ count representations $t=b-d$. Counting parallelograms gives

$$
 \sum_{h\ne0}r_B(h)r_D(h)=\sum_t s(t)(s(t)-1).
$$

Also $r_A(h)^2\ge3r_A(h)-2$ for every required lag, since $r_A(h)$ is a positive integer. These inequalities count collisions. Converting them into *distinct lost required lags* needs control of multiplicities where the collisions concentrate. A fixed parity or fixed residue quotient alone has an obstruction: tensoring any continuum witness with the uniform measure of the finite quotient tensors its pair law with that same uniform measure. No stronger numerical unrestricted bound follows here from these discrete observations. A discrete R2 certificate would need to force a positive fraction of the collision loss away from the narrow concentration region while retaining validity for large-diameter bases.

## Reproduction

Run in the track directory. No network access, external optimization service, or theorem prover is needed.

```sh
python3 -B verify_r1.py
python3 -B primal_explore.py
```

The first program recovers the small rational Fourier window, verifies the full branch cover and checks actual bases. The second scores the frozen integer primal arrays and checks the five Fourier modes against both witnesses. `python3 -B primal_explore.py --rebuild` regenerates candidates from the displayed parameters. NumPy accelerates generation when available. The final signs, lag minima and bounds use Python integers and rational arithmetic. The optional `--search` varies the real-line atom mass. The lower-bound proof is independent of every primal array and all exploratory solver results.
