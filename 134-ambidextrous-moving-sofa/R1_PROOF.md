# An unrestricted upper bound for the ambidextrous moving sofa

**Theorem.** The ambidextrous moving sofa constant satisfies

$$
                         C_{41b}\le\frac{333}{200}=1.665.
$$

The turns have unit width and are sufficiently far apart that one placement cannot meet both horizontal arms outside the middle strip. Separation of their nearest edges by more than the sofa diameter suffices. The shape can be any compact connected planar set. Its translation and rotation can vary continuously, in either direction.

The proof uses the fact that a connected sofa has a point at every horizontal coordinate between its ends. At each such coordinate a tilted hallway gives a lower and an upper height. Integrating those heights produces small systems of linear inequalities. In the case with the most information, each turn contributes sixteen orientations. If some orientations are missed, a tilted middle or exit strip contributes additional inequalities. An integer certificate rules out area at least 1.665 in every case.

| Result | Area | Comparison |
|---|---:|---|
| Baek, inherited from the ordinary sofa | 2.2195… | The new bound lies more than 0.5545 below Gerver's area. |
| Patankar, one angle per turn, unrefereed | $2\sqrt2-1=1.8284271\ldots$ | Strict comparison follows from $(533/400)^2<2$. |
| Kirschenman, two angles per turn, unrefereed | $433/250=1.732$ | The exact improvement is $67/1000$. |
| This certificate | $333/200$ | Unrefereed computer-assisted upper bound. |
| Romik, explicit movable shape | $1.64495521842544\ldots$ | The remaining gap is between 0.02004478157455 and 0.02004478157457. |

The comparison uses the [optimization-problems entry for 41b](https://teorth.github.io/optimizationproblems/constants/41b.html), [Baek's theorem](https://arxiv.org/abs/2411.19826) and [Romik's Theorem 5](https://arxiv.org/abs/1606.08111).

## 1. Which orientations are forced?

Use sofa coordinates at entry, with $S\subset H=\mathbb R\times[0,1]$. The physical first corner is

$$
 L=\{X\le1,\ Y\ge0,\ X\ge0\text{ or }Y\le1\}.
$$

The second is a translate of $(1,1)-L$. The middle strip $V$ is vertical. Lift the physical rotation angle continuously to the real line with initial value zero. At angle $\theta$ the containing hallway in sofa coordinates is translated and rotated by $-\theta$.

Here are the orientation barriers from Kirschenman's reduction. At $\theta=-\pi/4$, write $(x',y')$ relative to the translation. A horizontal section of the first hallway extends from $\min(-y',y'-\sqrt2)$ to $\min(\sqrt2-y',y')$. Its length is exactly $\sqrt2$. A half turn and central reflection give the other hallway and the barrier $3\pi/4$. Thus a sofa of area at least $T_0=16599/10000>\sqrt2$ can never reach either barrier while it is in either hallway. Its angle stays in $(-\pi/4,3\pi/4)$.

For completeness, the following choice of switching times only needs the stated separation. The sets of times when the whole sofa is in the first or the second closed hallway are closed. They cover the motion, because points outside the middle strip in opposite end arms would be farther apart than the diameter. Start with the sofa wholly in the exclusive entry arm and finish in the exclusive exit arm. The end of the initial interval spent in the first hallway belongs to both closed sets. The start of the final interval spent in the second hallway also belongs to both. At each of these times the sofa is wholly in the middle strip. Write their orientations as $b_1,b_2$, and the final orientation as $e_*$. This argument allows the two intervals to overlap or to have a gap between them.

Two unit strips with direction angle $\alpha$ intersect in area $1/|\sin\alpha|$ when their directions are different, by the determinant of their unit normals. In particular a finite middle-strip bound is $1/|\cos b_j|$ and a finite exit-strip bound is $1/|\sin e_*|$. Define the sixteen inclinations $\theta_0<\cdots<\theta_{15}$ as follows. The tangents of the half angles for the first eight are

$$
 1/17,\quad 1/9,\quad 1/6,\quad 2/9,\quad 5/18,\quad 17/50,\quad 3/8,\quad 2/5 .
$$

The last eight are their complementary angles in reverse order. Thus all cosines and sines are rational, via $(c,s)=((1-t^2)/(1+t^2),2t/(1+t^2))$. In particular $\sin\theta_5=\cos\theta_{10}=1700/2789$. An area at least $T_0>2789/1700$ gives $|\cos b_j|<1700/2789$ and $|\sin e_*|<1700/2789$, including zero determinants. Within the barrier interval, these inequalities force $b_1,b_2>\theta_{10}$ and $e_*<\theta_5$.

Take $m$ to be the greatest index with $\theta_m\le\min(b_1,b_2)$, and $e$ to be the least index with $\theta_e\ge e_*$. Thus $10\le m\le15$, $0\le e\le5$. The intermediate value theorem supplies first-turn poses at indices $0,\dots,m$ and second-turn poses at $e,\dots,m$. The poses need no common ordering or translations. If $m<15$, a middle-strip pose has angle between $\theta_m$ and $\theta_{m+1}$. If $e>0$, the exit strip has angle between $\theta_{e-1}$ and $\theta_e$. All 36 cases appear in the certificate. The excluded small-angle cases have area at most $2789/1700<T_0$. In the 35 cases other than $(15,0)$, the proof excludes area at least $T_0=1.6599$. In $(15,0)$, where both turns reach all sixteen sampled inclinations, it excludes area at least $T=333/200$. In the remaining argument let $T$ denote the threshold specific to the case being checked.

Translate horizontally so that the horizontal projection is $[0,d]$. For area at least $T_0$, we have $T_0\le d\le5$. For the upper bound use the first corridor at $\theta_5$, writing its outer corner height as $h$ and its cosine and sine as $c,s$. Its outer cone opens upward. Its horizontal section at height 1 has length $(1-h)/(sc)$ and contains the projection of the portion below height 1. If $h<-(s+c)$, the inner corner is below height zero. The two arms then separate inside $H$. Indeed, partition at the inner corner's first rotated coordinate. The common face of the arms is below $H$, since its maximum height is $h+s+c$. Connectedness would put the sofa into a single unit arm strip, of area at most $\max(1/s,1/c)=2789/1700$ inside $H$. Therefore $h\ge-(s+c)$ and $d\le(1+s+c)/(sc)<5$. We may henceforth use $1/5\le z=1/d\le61/100$.

## 2. Vertical slices and canonical supports

Divide both physical coordinates by $d$. Write $x\in[0,1]$ and $y\in[0,z]$ in this section. For the second turn use the reflected body $(x,z-y)$. Reflection changes a downward corridor at $\theta$ to an upward corridor at $\pi/2-\theta$, up to a translation. Indeed, if the original rotated coordinates are $u=cx-sy,\ w=sx+cy$, the new ones are $w-cz,\ u+sz$. These identities interchange the coordinate axes in both the outer and inner wall inequalities. Thus the two bodies use the same formulas. The second uses indices $15-m,\ldots,15-e$. They share the original horizontal coordinate and width.

For a body $B$ and an attained upward angle $(c,s)$, use

$$
 P=\min_B(sx+cy),\qquad Q=\min_B(c(1-x)+sy).
$$

The outer walls give $sx+cy\ge P$ and $c(1-x)+sy\ge Q$. Replacing any containing hallway's outer supports by these tight values preserves containment. Increasing the lower support and decreasing the opposite upper support shrink its forbidden open quadrant. The arms have scaled width $z$. Every vertical slice of $B$ therefore satisfies

$$
 \max\{(P-sx)/c,(Q-c(1-x))/s\}\le y\le
 \max\{(P+z-sx)/c,(Q+z-c(1-x))/s\}.                 \tag{1}
$$

The upper maximum expresses the choice of arm.

**Opposite niches are disjoint over the sofa's projection.** At a fixed abscissa, the first turn's forbidden inner region is an open upper ray and the second turn's is an open lower ray. If two such rays intersected, their union would cover the entire vertical line. Connectedness supplies a point of the sofa on that line for every abscissa between its ends. Consequently the union of all first-turn niches and the union of all second-turn niches are disjoint over this entire interval, even for different inclinations and translations. This applies to arbitrary families of attained inclinations in $(0,\pi/2)$, including a continuum. In the physical strip the tight upper niche at height $y\in[0,1]$ lies strictly between $(1-cy)/s$ and $d-(1-sy)/c$ by nonnegativity of the unscaled supports. Thus tight niches are horizontally contained in the sofa projection there. The reflected statement applies to the second turn.

In particular, intersecting the outer walls with the entry strip and the two vertical supports gives one convex cap $K$. The area left after both turns is at most $|K|-|K\cap N_1|-|K\cap N_2|$, where each $N_i$ is the union of its turn's inner niches. For the region defined by just these constraints the formula is an equality. Overlap of niches belonging to the same turn still matters. The slice proof below evaluates the two sides without a smoothness assumption on the cap.

Let $g(x)$ be the lowest height of the original sofa and $h(x)$ the distance from $z$ to its highest point. The sections are nonempty by connectedness. The two functions are bounded and measurable, by compactness, and $g+h\le z$. Each slice has length at most $z-g-h$, even when it contains gaps. The two body frames have lower deficits $g,h$, respectively. Let $G_i,H_i$ be their averages on $[i/n,(i+1)/n]$. The area assumption implies

$$
 z-\frac1n\sum_i(G_i+H_i)\ \ge\ Tz^2.                 \tag{2}
$$

For each $t=19/100,20/100,\ldots,62/100$, use $z^2\ge2tz-t^2$. This supplies the 44 linear area rows. The cell averages obey $G_i,H_i\ge0$ and $G_i+H_i\le z$.

The following additional inequalities hold for the tight supports.

* $0\le P\le cz$ and $0\le Q\le sz$, by evaluating at the left and right endpoints of the projection. For directions of either body, $P/c+P'/c'\le z$ across the two bodies, by evaluating at the same leftmost point before and after reflection. At the right endpoint, $Q/s+Q'/s'\le z$.
* At slope $t=s/c$, $P/c=\min_B(y+tx)$. This function is concave, is nondecreasing, and increases by at most $u-t$ from $t$ to $u$. Its value divided by $t>0$ is nonincreasing because $y\ge0$. The same statements hold for $Q/s$, with slope $c/s$ and coordinate $1-x$. The program checks the corresponding adjacent-pair and adjacent-triple linear inequalities.

## 3. A linear bound on the choice of arm

The two upper lines in (1) cross at

$$
                    a=c^2+(s-c)z+sP-cQ.
$$

Their maximum is the first line plus $(x-a)_+/(sc)$, where $u_+=\max(u,0)$. On a cell $[l,r]$ write $t=(l+r)/2$. The mean of $(x-a)_+$ is

$$
 J_{l,r}(a)=
 \begin{cases}
 t-a & a\le l,\\
 (r-a)^2/(2(r-l)) & l<a<r,\\
 0 & a\ge r.
 \end{cases}
$$

This is convex in $a$, as the integral of a maximum of affine functions. Given a proved bracket $[A,B]$ for $a$, replace $J_{l,r}$ by the line through its values at $A,B$. The chord is an upper bound on the entire bracket. If $D_i$ denotes the lower deficit for this body and $D_i'$ the lower deficit for its reflection, (1) now gives three **linear** rows,

$$
 D_i\ge(P-st)/c,\qquad D_i\ge(Q-c(1-t))/s,\qquad
 z-D_i'\le(P+z-st)/c+\operatorname{chord}_{A,B}J_{l,r}(a)/(sc).
$$

For the initial brackets use $0\le P\le cz$, $0\le Q\le sz$, $1/5\le z\le61/100$ in the displayed formula for $a$. Round their endpoints outward to multiples of $10^{-5}$. These bounds apply even when the meeting point is outside the sofa's projection.

A middle or exit strip in the original body frame has lower line $y=b+kx$. Its vertical thickness in the scaled coordinates has an upper bound $wz$. In the middle-strip case use $k\in[\cot\theta_{m+1},\cot\theta_m]$, $w=1/\sin\theta_m$. In the exit-strip case use $k\in[-\tan\theta_e,-\tan\theta_{e-1}]$, $w=1/\cos\theta_e$. The vertical thickness of an actual unit strip before scaling is $\sqrt{1+k^2}$, which gives both bounds. Its lower intercept can be chosen as $\min_S(y-kx)$ in scaled coordinates, so $|b|\le2$. Averaging gives $G_i\ge b+kt$, $z-H_i\le b+kt+wz$. The middle and exit strips have independent intercepts and slopes.

## 4. Checking the finite certificate

In the case $(m,e)=(15,0)$ both bodies have every inclination and only the horizontal strip is needed for the proof. Let $A_j=a_{j,7}+a_{j,8}$ be the sum of the two central, complementary apex coordinates on side $j$. Reflecting the sofa vertically swaps $A_0,A_1$. Reflecting it horizontally sends each to $2-A_j$, because it exchanges the two inclinations and sends each abscissa to $1-x$. These operations preserve the full finite relaxation and its area. First arrange $A_0+A_1\le2$ by horizontal reflection, and then $A_0\le A_1$ by vertical reflection. These two linear rows remove symmetry-related copies. The representative is chosen separately for each shape and may be asymmetric.

The verifier constructs the preceding rows anew using 32, 64, 96, or 128 cells as specified by each proof node. An apex coordinate is intrinsic to the shape and independent of the integration grid. Thus an interval proved on one grid can be used to enclose chords on another. Every variable has absolute value at most 2. For a row $v\cdot x\le b$, set $D=10^8$, replace each coefficient by $\lfloor Dv_j\rfloor$, and use right-hand side $\lceil Db\rceil+2k$, where $k$ counts inexact coefficient roundings. The resulting integer inequality contains every solution of the original one.

The certificate supplies nonnegative integer multipliers for these rows. In ordinary unscaled notation, if $Mx\le b$ and $l\le x\le u$, every such multiplier vector $y$ proves

$$
 c\cdot x\le y\cdot b+\sum_j\max\{(c-M^Ty)_j l_j,(c-M^Ty)_j u_j\}.        \tag{3}
$$

This is direct multiplication and addition of inequalities. Exact cancellation is unnecessary. The verifier applies (3) using common integer denominators and outward-rounded variable bounds. It also accounts outward for rounding a requested objective.

There are three proof operations. A dual bound on $a$ or $-a$ contracts an apex interval. All contractions in one group use the old intervals. Bisecting one interval into two closed subintervals requires both children to pass. At a terminal box, (3) with zero objective gives a strictly negative upper bound on zero. The program checks every multiplier, contraction, split and terminal inequality. The 36 roots have **106 terminal boxes and 13,579 exact dual checks** in total. During discovery, linear programs minimized and maximized each apex coordinate over the current box. Their dual multipliers proposed the interval updates. When these updates stalled, the search split an apex whose chord overestimated the hinge integral. Some terminal boxes used a finer integration grid. The verifier reconstructs the inequalities with rational arithmetic and checks the integer multipliers directly.

Hence an area at least $333/200$ is impossible for an individual sofa. Taking the supremum proves the theorem.

## Exact bottleneck / theoretical floor for R2

For the full sixteen-angle case, take physical width $d=2364458/10^6$. For the original and reflected bodies use the same upward corridors. Their physical left support offsets, in the angle order above, are

$$
 (65868,117575,164696,202931,231698,252357,258946,261475,262134,260816,255582,235225,204895,162143,104968,52759)/10^6.
$$

Use this list in reverse order for the physical right offsets. Intersect all these corridors with $[0,d]\times[0,1]$. In each vertical section the intersection is a symmetric interval about height $1/2$, when nonempty. The stress program splits at all crossings of its boundary lines and of the zero- and half-height lines. The positive-width sections form a single interval of abscissae, so their closure is a compact connected witness. Integrating rational trapezoids gives

$$
 1.654899739868 < |F| = \frac{16455226441031847047750096021114971755606619445588337945031367333}{9943337378457733493466388583740450966907693899181700000000000000} < 1.654899739869 .
$$

The end strips for a full turn coincide with the horizontal strip. This is a feasible witness for the geometric sixteen-angle relaxation. Its unrestricted continuous movability is unknown. The global maximum of that relaxation is therefore at most **0.010100260132** above this numerically located, exactly evaluated example. In particular, those sixteen poses per turn alone cannot prove 1.65, however accurately their translations are optimized. More orientations or information linking poses between them is needed to beat that threshold.

The stress test also reconstructs Romik's actual rotation path at the sixteen inclinations using (SOL1), (SOL6), (SOL5) and interval arithmetic. Equation (8) and Theorem 5 of Romik identify his sofa as the intersection for the continuous path and its vertical reflection. This supplies containment at every chosen pose. The 32-pose enclosure for that specific path has area between 1.654251201524 and 1.654251201525. The program encloses its slice means, checks all 7,086 structural rows in its applicable case, and separately checks the area tangents using Romik's actual area. The path constants used in (SOL6) can be recovered without nested radicals. If $a_1=1/(4\sin\beta)$ and $r=\sqrt2-1$, matching the first rotated component of (SOL1) and (SOL6) at $\beta$ gives $f_1=(4a_1\cos\beta/3)/(\cos(\beta/2)-r\sin(\beta/2))$ and $f_2=-r f_1$. The horizontal span is $8a_1/3$. The actual area interval comes from bisection of the two defining cubics and alternating rational bounds on the arctangent. Thus replacing the continuous path by these 32 poses already loses more than 0.00929 on the known sofa itself.

Disjointness in Section 2 removes the opposite-turn inclusion–exclusion term for a cap cut off at the sofa's horizontal ends. A loose cap can give a different answer. In rotated coordinates centered at height $1/2$, take outer supports defining the square $[-3/2,3/2]^2$ at $(c,s)=(4/5,3/5)$. The two open forbidden quadrants both contain $[-1/4,1/4]^2$ inside the horizontal strip. A small connected shape near $(1,1)$ fits both hallways. The overlap lies entirely outside that shape's horizontal projection. The stress test checks this distinction.

For the next universal target of 1.6599, the 35 other orientation cases are already closed by the delivered certificate. The remaining case has both turns reaching every sampled inclination. It includes partial, reversing and full turns. The exact maximum of that finite relaxation remains open within the interval bounded by the witness and 1.665.

The continuous cap route still requires lower bounds for the portions of each one-turn niche **inside the common cap** and control of the signed-area functional along that turn. Baek's final quadratic comparison uses one-turn maximality and an injectivity theorem for its optimizing cap. Neither hypothesis follows from the two-turn problem. The slice certificate avoids both. [Baek, Chapters 2, 7 and 8](https://arxiv.org/abs/2411.19826)

## Reproduction

Run these commands from this directory. They require Python 3 and its standard library. The verifier embeds the complete proof data. Its `records(m,e)` iterator exposes the integer certificates in preorder.

```sh
python3 -B r1_cert.py
python3 -B r1_stress.py
```
