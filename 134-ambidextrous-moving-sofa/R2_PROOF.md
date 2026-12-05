# An unrestricted upper bound for the ambidextrous moving sofa

**Theorem.** For the unit-width Z-corridor with sufficiently separated turns,

$$
                     C_{41b}\le T=413/250=1.652 .
$$
This covers every compact connected planar sofa and every continuous rigid motion. The two middle-strip visits may have different orientations. The angle may reverse, overshoot a right angle, or stop short of one.

| Result | Area | Scope |
|---|---:|---|
| Baek | $2.2195\ldots$ | Upper bound inherited from the ordinary moving sofa |
| Patankar | $2\sqrt2-1=1.8284271\ldots$ | Unrefereed one-angle comparison |
| Kirschenman | $433/250=1.732$ | Unrefereed unrestricted two-angle certificate |
| Track 134 R1 | $333/200=1.665$ | Unrestricted, 16 inclinations |
| Track 134 R2 | **1.652** | Unrestricted, 48-inclination schedule and an exact certificate |
| Romik | $1.64495521842544\ldots$ | Lower bound from an explicit movable sofa |

The new bound is a local computer-assisted result. The public comparison and the constructions can be checked against the [41b problem record](https://teorth.github.io/optimizationproblems/constants/41b.html), [Baek's theorem](https://arxiv.org/abs/2411.19826) and [Romik's Theorem 5](https://arxiv.org/abs/1606.08111).

## 1. Orientations along an arbitrary motion

Use sofa coordinates at entry, with $S\subset\mathbb R\times[0,1]$. In world coordinates take the first hallway to be
$$
 L=\{(X,Y):X\le1,\ Y\ge0,\ X\ge0\ \text{or}\ Y\le1\}.
$$
The second is a translate of $(1,1)-L$. Sufficient separation means that one placement cannot meet both end arms outside the middle strip. A separation of their nearest edges greater than the sofa diameter suffices.

Lift the rotation continuously from zero. At $-\pi/4$ the section of the first hallway at height $y$, relative to translation, runs from $\min(-y,y-\sqrt2)$ to $\min(\sqrt2-y,y)$. Its length is $\sqrt2$. Central reflection and a half turn give the same estimate for the second hallway and at $3\pi/4$. A body of area greater than $\sqrt2$, viewed in its entry strip, cannot reach either barrier. Its lift stays in $(-\pi/4,3\pi/4)$.

The sets of times when the whole sofa is in the first or the second closed hallway are closed and cover the motion. Start wholly in the exclusive entry arm and finish wholly in the exclusive exit arm. The end of the initial interval in the first hallway and the start of the final interval in the second each belong to both closed sets. At each time the body lies in the middle strip. Denote the two angles by $b_1,b_2$, and the exit angle by $e_*$.

Two unit strips at relative angle $\alpha$ intersect in area $1/|\sin\alpha|$ when their directions differ. The middle and exit placements give bounds $1/|\cos b_j|$ and $1/|\sin e_*|$. For the first 24 inclinations use the half-angle tangents
$$
 1/20,\ 1/10,\ 4/29,\ 1/6,\ 3/16,\ 1/5,\ 3/14,\ 5/22,\
 6/25,\ 1/4,\ 5/19,\ 3/11,\ 2/7,\ 3/10,\ 4/13,\ 8/25,\
 1/3,\ 17/50,\ 7/20,\ 4/11,\ 3/8,\ 5/13,\ 2/5,\ 7/17 .
$$
Set $(c,s)=((1-t^2)/(1+t^2),2t/(1+t^2))$. Append all complements $(s,c)$ in reverse order. Index the angles from 0 to 47. At index 17 the sine is $1700/2789$. The proof uses thresholds at least $T_p=16499/10000>2789/1700>\sqrt2$. The strip bounds and barriers force $b_j>\pi/2-\theta_{17}$ and $e_*<\theta_{17}$, including the cases of parallel strips.

Put $h=(0,2,4,7,10,13,16,17)$. Let $m$ be the smallest list position with $\min(b_1,b_2)\ge\pi/2-\theta_{h_m}$, and $e$ the smallest with $e_*\le\theta_{h_e}$. The intermediate value theorem supplies first-turn poses at indices $0,\ldots,47-h_m$ and second-turn poses at $h_e,\ldots,47-h_m$. If $m>0$, the smaller middle angle lies between the adjacent complementary endpoint angles. If $e>0$, the exit angle lies between the adjacent ordinary endpoint angles. All 64 cases include their required endpoints.

Translate the horizontal projection to $[0,d]$. An area at least $T_p$ implies $d\ge T_p$. At first-turn angle 17, write $h_0$ for the physical outer corner height. If $h_0<-(s+c)$, the inner corner is below zero and the two arms are separated within the entry strip. Indeed the common face of the arm decomposition ends at height $h_0+s+c<0$. Connectedness then puts the body in a single unit arm strip, with area at most $1/s=2789/1700$. In the remaining case the entire horizontal projection lies in the section of the upward outer cone at height one. Its width is at most $(1+s+c)/(sc)<5$. Thus $z=1/d\in[1/5,61/100]$.

## 2. Finite-pose inequalities

Divide both coordinates by $d$. Now $0\le x\le1$ and $0\le y\le z$. Reflect the body for the second turn across $y=z/2$. A downward hallway at $\theta$ becomes an upward hallway at $\pi/2-\theta$, up to translation. The rotated coordinates $u=cx-sy,\ w=sx+cy$ are interchanged with the translated coordinates $w-cz,u+sz$. The reflected body has upward poses at indices $h_m,\ldots,47-h_e$.

For each upward pose of either body put
$$
 P=\min(sx+cy),\qquad Q=\min(c(1-x)+sy),
$$
with minima over that body. Tightening a containing hallway's outer supports to these values keeps the body between the outer walls and shrinks its forbidden open quadrant. Every point therefore satisfies
$$
 \max((P-sx)/c,(Q-c(1-x))/s)\le y
 \le \max((P+z-sx)/c,(Q+z-c(1-x))/s).                 \tag{1}
$$
Here $0\le P\le cz,\ 0\le Q\le sz$. At the same leftmost point before and after reflection, any cross-body pair satisfies $P/c+P'/c'\le z$. At the rightmost point $Q/s+Q'/s'\le z$. As a function of $t=s/c$, $P/c=\min(y+tx)$ is concave, nondecreasing and 1-Lipschitz. Its ratio to $t>0$ is nonincreasing. The analogous assertions hold for $Q/s$ at slope $c/s$ with coordinate $1-x$.

Every vertical slice is nonempty because a compact connected set projects to a closed interval. Its minimum height and the distance from its maximum height to $z$ define two bounded measurable deficits. Their sum is at most $z$. If $G_i,H_i$ are their averages on $n$ equal cells, area at least $T_0$ implies
$$
 (2T_0v-1)z+n^{-1}\sum_i(G_i+H_i)\le T_0v^2
$$
for every real $v$, since $z^2\ge2vz-v^2$.

The two upper lines of (1) cross at $a=c^2+(s-c)z+sP-cQ$. Their maximum is the first line plus $(x-a)_+/(sc)$. On $[l,r]$ the hinge mean $J(a)$ is $(l+r)/2-a$ to the left of the cell, zero to its right, and $(r-a)^2/(2(r-l))$ inside. This mean is convex in $a$. On a proved bracket $[A,B]$, its secant is an upper bound. Substitution gives a linear lower bound on the opposite deficit. Averaging the two outer walls at the cell midpoint gives linear lower bounds on the body's own deficit.

A partial middle strip has slope between the cotangents of the enclosing middle angles and vertical thickness at most $z/\sin\theta_{47-h_m}$. A partial exit strip has slope between the negatives of the tangents of the enclosing exit angles and thickness at most $z/\cos\theta_{h_e}$. A lower intercept can be taken as $\min_S(y-kx)$, whose absolute value is at most 2. These bounds follow by writing the physical vertical thickness as $\sqrt{1+k^2}$. The two strips have independent slopes and intercepts. Their cell-mean rows use the midpoint of each cell.

The partial-case certificate uses these inequalities at $T_0=T_p$, on selected subsets of the attained inclinations. The support values determine each inner corner. Its coordinates are independent of the integration grid. Each recursive split covers both children.

## 3. Separating the two turns

Write $q=1/4$. For each turn count its left outer wall losses on $[0,q]$, its right outer wall losses on $[1-q,1]$, and its upper cuts on $[q,1-q]$. Use the largest nonnegative applicable lost height at each abscissa. Denote this integral by $E_i$. On the ends the two outer losses are on opposite sides of the actual slice. In the center the two inner losses are on opposite sides. Thus
$$
                   |S|z^2\le z-E_1-E_2 .
$$
At least one turn satisfies $2E_i\le z-Tz^2$ if $|S|\ge T$. Both turns in the four cases $m,e\le1$ contain all indices $2,\ldots,45$. We can test a single turn on that complement-symmetric subfamily. Its horizontal reflection gives another valid representative.

For a pose put $t_i=s_i/c_i,\ n_i=c_i/s_i,\ B_i=P_i/c_i,\ C_i=Q_i/s_i$. The initial left quarter profile is $O(x)=\max(0,\max_i(B_i-t_i x))$. On that quarter replace each $B_i$ by $\min_{0\le x\le q}(O(x)+t_i x)$. The new supports are at least the old ones, and their outer envelope on this quarter is exactly $O$. Make the same replacement for $C_i$ on the right, using distance from the right end. Increasing either support can only decrease the counted inner loss. Consequently the selected turn still satisfies its area upper test with the new supports. In the following formulas $B_i,C_i$ denote these restricted supports.

They lie in $[0,z]$. In increasing order of their respective slopes the supports are nondecreasing and concave, their adjacent secants lie in $[0,q]$, and support divided by slope is nonincreasing. These follow from their definition as minima of affine functions with spatial coordinate in $[0,q]$. By reflecting horizontally, assume $\delta=B_1-C_M\ge0$. Here and below index the retained support list from $1$ to $M$, with $t_i$ increasing and $n_i$ decreasing.

Let $u=O(q)$ and insert the zero-slope support $u$. If successive support and slope increments are $\Delta B,\Delta t$, the profile is
$$
 O(x)=u+\sum \Delta t\,(\Delta B/\Delta t-x)_+ .
$$
Indeed the positive increments form a prefix by concavity, and summing that prefix gives the active wall. Since every secant lies in $[0,q]$, its integral is $qu+\tfrac12\sum(\Delta B)^2/\Delta t$. Put $t_0=t_1=n_M$. The first term $qu+(B_1-u)^2/(2t_0)$ is at least
$$
 F(B_1),\qquad F(v)=\max_{0\le h\le q}\{hv-t_0h^2/2\}.
$$
For each $0\le h\le q$, complete the square in $B_1-u$ and use $qu\ge hu$. The same argument on the right gives $F(C_M)$ and the squared increments of $C$ in order of increasing $n$.

## 4. Convexity of the central integral

For arbitrary real intercept vectors $b,c$, define tents
$$
 h_i(x)=\min(t_i x-b_i,\ n_i(1-x)-c_i).
$$
Fix a subinterval $[L,R]\subset[q,1-q]$. Let $I(b,c)$ be the maximum of $\int_L^R h_{i(x)}(x)\,dx$ over piecewise-constant **nonincreasing labels** $i(x)$. This maximum exists because the space of ordered cut positions is compact and zero-length pieces are allowed. Its value is a lower bound on the actual inner loss over this interval, which is the integral of the pointwise nonnegative maximum over all tents. Label order is a choice in the lower-bound calculation. It imposes no order on attained poses or on actual apexes.

Define a piecewise-linear function of slope on the ordered nodes
$$
 -n_1<\cdots<-n_M<t_1<\cdots<t_M
$$
whose values there are respectively $c_1,\ldots,c_M,b_1,\ldots,b_M$. Let $D(b,c)=\tfrac12\sum (\Delta v)^2/\Delta s$ over all consecutive nodes. In particular the middle edge contributes $(b_1-c_M)^2/(4t_0)$.

**Lemma.** $D+I$ is convex in all intercepts jointly.

**Proof.** Vary the intercepts along a line. Write $\dot b_i,\dot c_i$ for their velocities. A switch of two affine graphs with slopes $p,p'$ contributes $(\dot v'-\dot v)^2/(p'-p)$ to the second derivative of the integral of the active graph. This follows by differentiating the two integrals with common endpoint at the intersection. The intercept of each line varies by the negative of its node velocity; the sign disappears on squaring.

Inside a tent the slope decreases from $t_i$ to $-n_i$ at a peak. Its contribution is negative, of magnitude $(\dot b_i-\dot c_i)^2/(t_i+n_i)$. At a freely chosen cut from a positive-length label $i$ to a positive-length label $j<i$, the values agree. The previous slope must be smaller than the next one at a nondegenerate optimum, since the second derivative with respect to the cut position is previous slope minus next slope. Both positive slopes and both negative slopes decrease when the label decreases. Thus a genuine cut switches from $-n_i$ to $t_j$ and contributes the positive edge from $c_i$ to $b_j$.

For a peak followed by this cut, route from $c_i$ to $b_j$ along the positive cut edge, and then along the positive-slope nodes from $b_j$ to $b_i$ in $D$. The sum of the slope lengths on this route is exactly $n_i+t_i$. Cauchy–Schwarz bounds the magnitude of the negative peak contribution by the sum of the positive edge energies on the route. The routes use disjoint intervals of positive-slope nodes because the labels decrease. If the last active label has a peak, route from its negative node to its positive node along the consecutive nodes in $D$, including the middle edge. Its positive-slope edges lie below the ones already used. No edge is charged twice. This proves nonnegative second derivative on every generic smooth regime.

For completeness, on any fixed partition the integral along the parameter line has second derivative bounded below by $-\sum_i(\dot b_i-\dot c_i)^2/(t_i+n_i)$. Integrating a tent explicitly shows this also across a peak meeting a fixed endpoint. Adding half this positive constant times the squared line parameter gives a convex function for every fixed partition, and hence for their supremum. Thus the first derivative has no downward jumps. On a generic line there are finitely many regimes: active labels form a subsequence, and every internal cut is the affine intersection of two specific arms. The corresponding values are quadratic polynomials with finitely many possible changes of feasibility or maximizing polynomial. The preceding second-derivative and jump tests give convexity on the entire line. Continuity, which also follows from the uniform Lipschitz bound in the intercepts, extends the conclusion to nongeneric lines. This proves the lemma.

## 5. Turning the lemma into rational rows

Set $f_i=1/c_i^{\rm ang}-1,\ g_i=1/s_i^{\rm ang}-1$, where the superscript distinguishes the angle cosine and sine from the intercept vector. The inner deficits in (1) have precisely the tent form with intercepts $b_i=B_i+zf_i,\ c_i=C_i+zg_i$. Each rational reference gives an affine lower bound $h+\gamma\cdot b+\eta\cdot c$ for $D+I$. To find its subgradient, differentiate $D$ and subtract from each intercept derivative the length of its active arm in a maximizing partition. The fixed maximizing partition is a differentiable lower support for the integral at the reference. Its derivative therefore gives a subgradient of the convex sum. Ties in the choice of partition are harmless.

The verifier finds a maximizing partition by dynamic programming. For states $i>j$, the only candidate for a switch between positive-length labels is
$$
 x_{ij}=(n_i-c_i+b_j)/(n_i+t_j).
$$
It must lie in the test interval and between the two relevant apexes. The recursion keeps the best preceding integral ending at each incoming switch, then adds the exact tent integral up to an outgoing switch or to $R$. It also permits a single label throughout. Degenerate switches at peaks are included. Distinct slopes preclude an interval of ties between two different affine arms. All integrations, comparisons, reference coordinates and gradients are rational.

In the next sums take adjacent increments on each side in increasing order of that side's slope. Exclude the middle edge and the two zero-slope prefixes. Write
$$
 \ell=\sum\Delta B\,{\Delta f\over\Delta t}
       +\sum\Delta C\,{\Delta g\over\Delta n},\qquad
 N=\sum{(\Delta f)^2\over\Delta t}+\sum{(\Delta g)^2\over\Delta n}.
$$
The effective middle-edge difference is $\delta$, since the two smallest slopes have equal $f$ and $g$. Expanding the other squares of $D$ and using Section 3 gives
$$
 O_{\rm left}+O_{\rm right}+I
 \ge h+\gamma\cdot b+\eta\cdot c -z\ell-\tfrac12Nz^2
       +F(B_1)+F(C_M)-{\delta^2\over4t_0}.
$$
Here $O_{\rm left},O_{\rm right}$ denote integrated outer losses. On the parts of the central half outside $[L,R]$, use averaged single-tent bounds from the hinge secant in Section 2. Call their aggregate counted loss $W_{\rm out}$. Put $K=N-T>0$, $H=\ell+Kz$ and
$$
 V=2z\ell+Kz^2=(H^2-\ell^2)/K,\qquad
 J=1+F(B_1)+F(C_M)-\delta^2/(4t_0).
$$
The area hypothesis requires the following linear row for each reference and test interval:
$$
 2(h+\gamma\cdot b+\eta\cdot c)+2W_{\rm out}+2J-2-z\le V .
$$
The program upper bounds $H^2$ on a certified interval by its secant and lower bounds $\ell^2$ by tangents. Additional upper rows for $V$ use the secant of $z^2$ and the inequalities $(z-z_l)(\ell_u-\ell)\ge0$, $(z_u-z)(\ell-\ell_l)\ge0$. For $J$, the program lower bounds each $F$ by its defining tangents and upper bounds $\delta^2$ by a secant. It also uses the exact identity
$$
 F(B)+F(C)-{(B-C)^2\over4t_0}
 ={(B+C)^2\over4t_0}
 -{(B-qt_0)_+^2+(C-qt_0)_+^2\over2t_0}.
$$
The positive square is bounded below by tangents, and the two convex excess squares above by secants. The ordinary slice estimate from Section 2 is an additional area test on these same supports. Unused angles in a wing may be omitted from its pointwise maximum.

All auxiliary variables have explicit finite bounds. Each dimensionless support and slice height lies in $[0,0.61]$, and $0\le F(B),F(C)\le qz$. Since the secants of $\sqrt{1+t^2}-1$ lie in $[0,1]$, $0\le\ell\le2z$. The numerical angle constants give $0\le V\le(4+K)(0.61)^2<20$. Also $t_0>0.1$ and $|\delta|\le0.61$ give $0\le J\le2$. These bounds justify the residual estimates even away from the best numerical shape.

## 6. Exact certificate

The partial-case verifier uses coefficient denominator $10^9$. For a real row $a\cdot x\le b$, it floors each scaled coefficient, ceils the scaled right side, and adds 2 for each inexact coefficient. All partial-case variables have absolute value at most 2. The ordered-integral verifier uses denominator $10^{11}$; all its variables are nonnegative, so flooring every coefficient and rounding the right side upward is sufficient. The objective, when rounded, is rounded in the upper direction with an appropriate error allowance. Objective constants are included.

For integer multipliers $y\ge0$, rows $Mx\le b$, objective $c$, and a coordinate box $[l,u]$, the arithmetic check is
$$
 c\cdot x\le y\cdot b+\sum_j
 \max\{(c-M^Ty)_j l_j,(c-M^Ty)_j u_j\}.
$$
It follows from multiplication and addition of the inequalities. The verifier uses integer common denominators, including for the outward-rounded variable box. Multiplier scale is $10^8$; aperture endpoint scales are $10^5$ for the partial cases and $10^6$ for the ordered proof. A contraction group uses the old box for every row in that group. A split must be strictly inside its interval and both closed children must pass. A terminal zero-objective dual must give a strictly negative upper bound. Every required root and every proof record is checked. Floating-point optimization only suggested the multipliers.

At 1.652 the certificate has **61 roots, 110 terminal boxes, and 9,266 exact dual checks**. Sixty partial cases close at $1.6499$. The four remaining angle cases share a 50-terminal-box proof at 1.652. Thus no individual sofa reaches the stated threshold; taking the supremum proves the theorem.

## Exact bottleneck / theoretical floor

On the selected 48 angles, Romik's actual rotation path has finite-pose enclosure area strictly between $1.647371148557455172$ and $1.647371148557455173$. Its continuous sofa has area $X+\arctan Y=1.64495521842544\ldots$, where $X,Y>0$ satisfy $X^2(X+3)=8$ and $4Y^3+3Y=1$. The stress suite evaluates the three analytical path phases with outward dyadic arithmetic. It bounds the two cubics and arctangent in [Romik's Theorem 5](https://arxiv.org/abs/1606.08111).

For a distinct construction take width $23412294/10^7$. The integer list LEFT in the stress suite gives physical left offsets in units of $10^{-7}$. Reverse it for the right offsets and use the same poses for the reflected body. The sections are symmetric intervals. An exact envelope calculation gives one run of positive slabs; their closure is connected because the horizontal midline meets each section. Its area is exactly
$$
 {32343564893974361739352672441304427540684979840253630105328959395012295990950038566958573119701703395934933389004467841136368738512047421
 \over19632731681720194269582925541439769078277330314938175252291669682244764940445408622682389838673560062161687271466406744110000000000000000}
 =1.647430699829156983\ldots .
$$
This certifies feasibility at all 48 orientations of both turns. The horizontal entry and exit strips, and a middle strip at a right-angle rotation, also contain the construction. Its continuous movability is unknown. Every upper bound using these pose constraints alone must therefore stay at least $0.00247548$ above Romik’s continuous area. The finite-pose optimum is at least this area and at most $T$, so the certificate exceeds that optimum by at most $T$ minus this rational number. This difference is $0.004569300170843016\ldots$. The exact finite-pose optimum remains unknown. Relative to the unrefereed 1.732 upper bound, 1.652 closes about 91.9% of the gap to Romik. Relative to R1 at 1.665, it closes about 64.9%.

Across 96 sampled hallway poses and all the integration grids used by the certificate, the stress suite calibrates 39,080 rows on Romik’s path. The additional 14,336 conditional strip rows are tested on explicit thin parallelograms at both angular endpoints and an interior angle. Those rows apply only when the corresponding partial turn is assumed. The suite also compares the ordered integral with an independent all-crossings calculation in 28 rational examples, including coincident peaks, tied optima and misordered apexes. The negative controls include a failed convexity test when the necessary quadratic term is removed.

The comparison schedules below give the first 12 decimal places of rigorously enclosed areas. For the uniform schedule, use $j\pi/(4(k+1/2))$ for $j=1,\ldots,k=M/2$. The nonuniform schedule maps the normalized positions $j/(k+1/2)$ linearly through $(0,0),(0.24,\beta),(1,\pi/4)$, where $\tan\beta$ is the positive root of $4t^3+3t-1=0$. Approximate each half-angle tangent by the nearest rational of denominator at most 100, then add complements.

| Angles per turn | Uniform | Nonuniform |
|---:|---:|---:|
| 24 | 1.651322883281 | 1.650361865503 |
| 32 | 1.649716203623 | 1.648973032603 |
| 40 | 1.648750313263 | 1.648148308351 |
| 48 | 1.648115283139 | 1.647607548013 |
| 64 | 1.647316600582 | 1.646933085596 |

The 32-to-64 uniform refinement reduces the observed excess over Romik's continuous area by about half. The proposed quadratic rate would give a reduction by about three quarters. The table measures this particular path and establishes no asymptotic rate.

## Reproduction

Run these commands from this directory. Both use only Python's standard library. The optional command `python3 -B r2_stress.py --schedules` reproduces the ten comparison entries.

~~~sh
python3 -B r2_cert.py
python3 -B r2_stress.py
~~~

On the local verification run, the integer certificate passed in 29.00 seconds and the independent stress suite passed in 13.85 seconds. The compressed certificate occupies 6,287,584 bytes.
