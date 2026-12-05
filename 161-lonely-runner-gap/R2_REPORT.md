# Track 161, round 2. A universal lonely-runner gap with denominator $2^{912}-1$

For $n\ge2$ distinct positive integer speeds $V$, write $g(V)$ for the length in one period of the times when every $\|vt\|>1/(2n)$. Write $\mathrm{ML}(V)=\max_t\min_{v\in V}\|vt\|$, where $\|x\|$ is distance to the nearest integer. Then
$$
 \boxed{g(V)>2^{-912},\qquad \mathrm{ML}(V)>\frac{1+1/(2^{912}-1)}{2n}.} \tag{1}
$$
R1's separation exponent **43,600,000,000** falls to **900**. Its rectangle density parameter **21,000,000,000** falls to **202**. Under the additional hypothesis of at most $n^2/64$ unordered pairs with reduced height at most $64n$, we have $g(V)>59/1024$ and $\mathrm{ML}(V)>1.15029/(2n)$.

## 1. Circle geometry

Write $g_x$ for the uncovered length at radius $d=x/(2n)$. Place arcs of half-length $d/v$ at $j/v$ modulo one. If $N$ counts them, $w_x=\int(N-1)_+=x-1+g_x$. At each repeated center retain the arc from the smallest speed there. The total deleted length at baseline is
$$
 R_0=\frac1n\sum_{v\in V}p_v\le g_1,\qquad
 p_v=\operatorname{dens}\bigcup_{u<v,\ u\in V} H(u,v)\mathbb Z,\quad H(u,v)=\max(u,v)/\gcd(u,v).
$$
Indeed $j/v$ is a center for $u<v$ exactly when $v/\gcd(u,v)\mid j$. These moduli divide $v$. The kept arcs still cover the same union. Thus $p_v<1/M$ forces height greater than $M$ to every smaller speed.

Let $Q_x$ sum unequal-center intersections over ordered distinct speeds. Write $a<b$ for the coprime reduced speeds of one pair. Reduction preserves lengths under multiplication of time by the common gcd. Put $D_2(t)=\{t\}(1-\{t\})$ and $B(t)=\sum_{j\ge1}(t-j)_+$. The unequal-center length for the pair is
$$
 q_d=\frac{2[B((b+a)d)-B((b-a)d)]}{ab}
 =4d^2-\frac{2d}{b}+\frac{D_2((b+a)d)-D_2((b-a)d)}{ab}.
$$
The nonzero center displacements on the line are $j/(ab)$, once per integer translate, by coprimality. The overlap trapezoid at positive displacement is the difference of the two positive parts divided by $ab$. Summing the arithmetic progression for $B$ gives the second identity. The trapezoid decreases on the positive half-line, so its rectangular sum is bounded by its integral, giving $0\le q_d\le4d^2$. The equal-center contribution for this ordered pair is $2d/b$.

For $0<x<y<n,\ s=y/x$, interval dilation gives
$$
 g_x\ge1-1/s-\tfrac12(Q_y/s-Q_x),\qquad 1-g_y\le s(1-g_x).       \tag{2}
$$
Here is a proof. Real intervals can be colored with $k$ colors so exactly $\min(N,k)$ occur at each point off endpoints. At a left endpoint use an unused color if fewer than $k$ intervals are active. Otherwise copy the color of the active interval with the $k$-th largest right endpoint. The largest $\min(N,k)$ right endpoints have distinct colors throughout, as insertion replaces at most the last and departure removes the smallest first. Fix tie orders consistently. For a fixed color, expanding all centers by a common factor cannot shrink its union. Between endpoint crossings each component length has derivative $c_j-c_i\ge0$, since the intervals furnishing its left and right extremities have both endpoints ordered and hence their original centers satisfy $c_i\le c_j$. Length varies continuously. Maximizing the sum of colored union lengths proves that $\int\min(N,k)$ is nondecreasing under center expansion. Subtract from total length and rescale to see that $\int(N-k)_+/x$ is nondecreasing under radius dilation. Apply the line result to lifts over finitely many consecutive periods and divide by their number. Only bounded end strips differ, with bounded multiplicity, so the circle follows. Now $N(N-1)-2(N-1)_+=2\sum_{k=2}^{n-1}(N-k)_+$. The equal-center part of $\int N(N-1)$ is linear in $x$ and cancels. Substituting $w_x$ and $g_y\ge0$ gives the first inequality in (2). The $k=1$ case gives the second.

For rational $s=m/k>1$ in lowest terms, $G(t)=D_2(st)/s-D_2(t)$ has derivative $2(\{t\}-\{st\})$ between breakpoints. Its absolute derivative is at most $2(1-1/m)$. The fractional-part difference is affine between breakpoints. Its one-sided values there have denominators $k$ or $m$, with absolute value at most $1-1/m$. Simultaneous integer breakpoints have difference zero in both limits. The linear pair term cancels, so
$$
 n^2(q_{sd}/s-q_d-4(s-1)d^2)
 \le \min\big(x^2,\ 2(1-1/m)xn/b,\ n^2\operatorname{osc}(G)/(ab)\big).
$$
The first cap uses $q_{sd}\le4s^2d^2,\ q_d\ge0$. For $s=3/2$ the values of $G$ at $0,2/3,1,4/3,2$ are $0,-2/9,1/6,-2/9,0$. Its derivative cannot vanish in the interiors since $(s-1)t$ would be integral. Periodicity gives oscillation $7/18$.

At $x=1,\ s=3/2$ define
$$
 w(u,v)=\min\left(1,\frac{4n}{3b},\frac{7n^2}{18ab}\right).
$$
Equation (2) gives $g_1\ge1/12-\sum_{u\ne v}w(u,v)/(2n^2)$. On the sparse branch the close ordered pairs have mass at most $1/32$. Bounding the rest by the Lipschitz cap gives
$$
 g_x>1-1/s-\tfrac12(s-1+1/32)x^2-\tfrac{31}{32}(1-1/m)x/64
$$
for the stated choices, where the close cap exceeds the far cap. Strictness follows already from $n(n-1)<n^2$ in the quadratic main term. Take $x=1,s=3/2$ and $x=115029/100000,s=5/4$, respectively. Both enlarged radii have $sx<2$.

## 2. Three budgets for the same graph

Assume $g_1\le 1/J$, where $M=2^{900}$ and $J=4096M$. Delete speeds with $p_v\ge1/M$. At most $n/4096$ are deleted. The survivors have pairwise height $>M$. In two copies of $V$ keep the ordered distinct surviving pairs with $w\ge t$, at density $L(t)$ relative to $n^2$. Integration of each edge indicator gives
$$
 \int_0^1L(t)\,dt\ge1/6-2/J-2/4096.
$$
At threshold $t$, a reduced ratio in **oriented** lowest terms $X/Y$ satisfies $X\le U,\ Y\le V_0,\ XY\le S$, initially
$$
 U=V_0=4n/(3t),\qquad S=(7/18)n^2/t,\qquad R=UV_0/S=32/(7t).
$$
Here $V_0$ denotes the denominator budget.

The counting interpretation of the following functions is proved in Section 6. Put $P=32768,\ q=49/12,\ r=3/4,\ \sigma=1/48,\ W=97$. All logarithms are natural unless a base is shown. Define
$$
 K=\min(4\sqrt R,\ 2+\tfrac{21}{5}\log\max(R,37/5)),\quad
 j=K/144,\quad i=2(1+\min(1,\sqrt{R/P})),\qquad
 K_*=\min\left(4+j,\frac{i+j+\sqrt{(i-j)^2+16j}}2\right).
$$
These functions are nondecreasing in $R$; the last eigenvalue is monotone in each nonnegative matrix entry. Also $K_*\ge2$. The exact left-rectangle sum with 4096 equal cells proves
$$
 \int_0^1\min\left(1,\left[\sqrt{7/(18t)}\,K_*(R)/97\right]^{2/q}\right)\,dt
 <16617/100000<1/6-2/J-2/4096.
$$
The first cell is bounded by one. Thus some positive $t$ has
$$
 L(t)^q n^2/S>K_*(R)^2/W^2.                                      \tag{3}
$$
In particular $t>(7/18)4/W^2>2^{-13}$. A surviving edge has height $>M$ and at most $4n/(3t)$, so $n>2^{886}$. This implication handles every smaller $n$.

A state is obtained by restricting the two vertex sets to subsets and optionally fixing individual prime valuations on each side. At a prime fixed to levels $i,j$, divide $U$ by $p^{(i-j)_+}$, $V_0$ by $p^{(j-i)_+}$, and $S$ by $p^{|i-j|}$. The residual ratio obeys all three budgets and $R$ is invariant. For side sizes $a,b$, edge density $\rho$, and $z=ab/n^2$, maximize
$$
 F=\rho^q ab z^\sigma/S.
$$
There are only finitely many choices of subsets and relevant fixed primes. Begin with the graph from (3); zero-degree original vertices may be present. At the maximum $F>K_*^2/W^2$. Write $\mu$ for uniform probability on its edges, and $\alpha,\beta$ for uniform vertex probabilities. For any two subsets $A,B$, and for levels at any unprocessed prime, maximality gives
$$
 \mu(A,B)\le(\alpha(A)\beta(B))^r,\qquad
 \mu_{ij}\le\lambda^{|i-j|}(\alpha_i\beta_j)^r,\quad \lambda=p^{-1/q}.       \tag{4}
$$
Indeed the $q$-th power of the ratio obtained by dividing the left side by the right side equals the change factor in $F$, since $qr=q-1-\sigma$. Free subset restrictions in (4) are essential.

## 3. Prime medians and a shared cut

For each remaining prime let $k$ be a median of $(\alpha+\beta)/2$ on the valuation line. For the two endpoint levels $I,J'$ of a random edge, put $\Delta=I-J'$. For any one-sided tail cut away from $k$, its average vertex mass is $u\le1/2$. If $C$ is the edge probability of crossing this cut, (4) gives
$$
 C\ge1-u^{3/2}-(1-u)^{3/2}\ge 2(1-2^{-1/2})u .
$$
The last step is the chord bound for the concave function on $[0,1/2]$. The sum of endpoint probabilities inside the tail is $2\mu(\text{both inside})+C\le2u^{3/2}+C\le C/(1-2^{-1/2})$. Sum over the unit cuts on both sides of $k$. Hence
$$
 \mathbb E(|I-k|+|J'-k|)\le C_p\,\mathbb E|\Delta|,\qquad C_p=(1-2^{-1/2})^{-1}.
$$
There is a refinement if a common level has mean missing mass $t<1/2$. It is then a median, and every such tail has $u\le t$. Its average endpoint probability $v$ is at least $ru$, because the probability of missing a vertex subset of mass $a$ is at most $(1-a)^r\le1-ra$. Thus $C=2(v-\mu(\text{both inside}))\ge2v(1-\sqrt t/r)$. Use the smaller of the two coefficients when applicable. The refined coefficient could improve the first one only for $t<9/32$.

For $p\le P$, on each vertex define $b_+,b_-$ by summing $(I-k)_+\log_2p,(k-I)_+\log_2p$, respectively, over the unprocessed small primes. Choose **one shared** uniform real $s\in[0,B]$, where $B=575$, and keep vertices on both sides with $b_+\le s,\ b_-\le B-s$. For an edge the measure of bad choices is at most
$$
 \max(b_+(u),b_+(v))+\max(b_-(u),b_-(v))
 \le \tfrac12\sum_{p\le P}(|I-k|+|J'-k|+|\Delta|)\log_2p .
$$
This follows from the max formula and the triangle inequality for positive and negative parts. Section 4 certifies that the expectation is less than **410 bits**. Some choice loses an actual edge fraction $\delta\le d_0=410/575$. On either retained side the ratio of two removed small-prime factors has height at most $2^B$: its numerator is bounded by $2^{b_+(u)+b_-(v)}\le2^B$, and the reverse bound is identical. Strip these primes completely. Since height is submultiplicative, distinct surviving vertices on the same side still have height $>2^{325}$ relative to each other. In particular stripping is injective there. Primes fixed earlier were common scalings on each side. It suffices throughout to use vertices incident to an edge; all such vertices were in the original separated set.

For $p>P$, discard edges with neither endpoint at a designated common level $k_p$. Section 4 bounds the sum of these probabilities by $T=2736/100000$. Factor out the reference $\prod_{p>P}p^{k_p}$ over the remaining primes. Each retained vertex is now a reduced fraction $c/d$, with $c,d$ free of primes through $P$. On any good edge with right vertex $f/g$, at least one exponent at every remaining prime equals its reference. Consequently $X=cg,\ Y=df$ are the residual reduced numerator and denominator, and
$$
 cg\le U,\qquad df\le V_0,\qquad cdfg\le S.                        \tag{5}
$$
Stripping the small primes could only decrease both oriented budgets' actual usage. All packing is within one side. The original two sides may have different fixed scaling factors.

## 4. Certified one-prime estimates

Let $m(l)$ be the supremum of $\sum l^{|i-j|}(\alpha_i\beta_j)^{3/4}$ for finitely supported probability vectors. The Gram identity $l^{|i-j|}=(1-l^2)\sum_{h\le\min(i,j)} l^{i-h}l^{j-h}$ reduces the supremum to identical vectors by Cauchy–Schwarz. Hölder with exponents $4,4,2$, applied to $(l^{2|i-j|}\alpha_i)^{1/4}(l^{2|i-j|}\beta_j)^{1/4}(\alpha_i\beta_j)^{1/2}$, gives $m(l)\le\sqrt{(1+l^2)/(1-l^2)}$.

**A sharper small-prime norm.** For a real square-summable sequence $z$, put $A=\sum z_i^2,\ x^2=\sum(z_i-z_{i+1})^2/A,\ w_i=z_i^2/A,\ G_i=2\sum_{j\le i}w_j-1$. Telescoping $z_i^2$ in both directions and applying Cauchy–Schwarz gives $\max w_i\le x$, since $\sum(z_i+z_{i+1})^2\le4A$. Summation by parts gives
$$
 2\sum z_i^4/A=-\sum (z_{i+1}-z_i)(z_i+z_{i+1})G_i .
$$
Bound the square of the second factor by $2(z_i^2+z_{i+1}^2)G_i^2$. The trapezoid rule for the quadratic on each interval $[G_{i-1},G_i]$, of length $2w_i$, gives $\sum w_i(G_{i-1}^2+G_i^2)/2=1/3+(2/3)\sum w_i^3\le(1+2x^2)/3$. Consequently $\|z\|_4^2\le A\sqrt x[(1+2x^2)/3]^{1/4}$.

The kernel $K_l=(l^{|i-j|})$ has inverse with quadratic form $((1-l)^2 A+l\sum(z_i-z_{i+1})^2)/(1-l^2)$, as multiplication by the tridiagonal matrix verifies. These bounded operators are inverses on square-summable sequences, first on finite vectors and then by density (the geometric convolution is bounded by its row sum). Cauchy–Schwarz in this quadratic form, or completing a square in $\sup_z(2\langle b,z\rangle-\langle z,K_l^{-1}z\rangle)$, gives
$$
 m(l)\le(1-l^2)\max_{0\le x\le2}
 \frac{\sqrt{x}[(1+2x^2)/3]^{1/4}}{(1-l)^2+l x^2}.
$$
Putting $y=x^2,\ A_0=(1-l)^2$, the sign of the derivative of the fourth power is the sign of $A_0+(4A_0-3l)y-4ly^2$. The positive root suffices even if one enlarges the domain. Finite rational witnesses $\alpha_i=z_i^4/\sum z_j^4$ give the lower endpoints below. The intervals enclose the **infinite-lattice supremum**; the lower endpoints are also the numerical variational estimates. A local optimizer alone cannot certify equality with the supremum.

| $p$ | Certified interval for $m(p^{-12/49})$ | Previous Hölder formula |
|---:|---:|---:|
| 2 | [2.110064, 2.118480] | $\sqrt{(1+2^{-24/49})/(1-2^{-24/49})}$ |
| 3 | [1.685854, 1.702902] | same formula with 3 |
| 5 | [1.408514, 1.439564] | same formula with 5 |
| 7 | [1.293546, 1.335680] | same formula with 7 |
| 11 | [1.184686, 1.243704] | same formula with 11 |

**Larger primes.** If the identical-vector sum reaches one, its largest atom is at least $a_0=((1-l)/(1+l))^2$: shifted-diagonal Cauchy–Schwarz bounds the sum by $(1+l)/(1-l)\sum\alpha_i^{3/2}$. For a largest atom $a$, the two arms cost at most $2h[a(1-a)]^{3/4}$, where $h^4=2l^4/(1-l^4)$, by Hölder. The remaining square costs at most $m(l)(1-a)^{3/2}$. The maximum of $a^{3/2}+(1-a)^{3/2}+2h[a(1-a)]^{3/4}$ is $(1-h^2)/\sqrt{1-2h^2}$ for $h\le1/2$, and $(1+h)/\sqrt2$ otherwise. With $v=\sqrt{a(1-a)}$, differentiate $(1-v)\sqrt{1+2v}+2hv^{3/2}$ on $[0,1/2]$. Subtract one and divide by $1-(1-a_0)^{3/2}$ to bound $m(l)-1$, by taking a maximizing sequence. In the first case the subtracted numerator is at most $h^4/[2(1-2h^2)]$, by rationalization. The verifier takes the best of these three norm estimates.

To bound the missing mass at a common level, put $k_0^2=2l^2/(1-l^2)$ and $H=\sum_i\alpha_i\beta_i$. The off-diagonal Hölder bound is $k_0\sqrt{1-H}$ by the same $4,4,2$ calculation. On the diagonal the bound is at most $\sqrt H$, by Cauchy–Schwarz and $\sum\sqrt{\alpha_i\beta_i}\le1$. It is also at most $(\max_i\sqrt{\alpha_i\beta_i})^{1/2}$. Thus the level maximizing $\alpha_i\beta_i$ has mean missing mass $t$ at most both
$$
 1-(1-k_0)_+^2,\qquad 1-\big[(1-k_0^2)_+/(1+k_0^2)\big]^2 .
$$
For the second, solve $1\le\sqrt H+k_0\sqrt{1-H}$ and use $\max_i\sqrt{\alpha_i\beta_i}\ge H$.

For endpoint missing masses $t+s,t-s$, sum the central cell, the two arms by Hölder, and the remaining square by $m=m(l)$. Concavity bounds their sum by
$$
 ((1-t)^2-s^2)^r+2h[t(1-t)+s^2]^r+m(t^2-s^2)^r .
$$
For $h\le1$ this decreases in $s^2$: at zero its derivative is nonpositive by AM–GM and $m\ge1$, and the expression is concave in $s^2$. Therefore
$$
 1\le(1-t)^{3/2}+2h[t(1-t)]^{3/4}+mt^{3/2}.                    \tag{6}
$$
The verifier starts at the preceding seed and excludes consecutive intervals $[a,b]$ downwards whenever
$$
 a^{1/4}\left(y+\frac1{1+y}-m\sqrt b\right)>2h(1-a)^{3/4},\quad y=\sqrt{1-b}.
$$
Indeed $y+1/(1+y)$ equals $[1-(1-b)^{3/2}]/b$. This procedure needs no assumption about uniqueness of a root.

**Mean displacement.** The verifier takes the minimum of the following three upper bounds on $\mathbb E|\Delta|$.

1. For $\lambda<l<1$, (4) and Jensen give $\mathbb E|\Delta|\le\log m(l)/\log(l/\lambda)$.
2. An entropy bound works even without a sharp norm. Write $H_X,H_Y,H_{XY},H_\Delta$ for the finite Shannon entropies of the edge variables. Taking logarithms in (4) and averaging gives $(\log p/q)\mathbb E|\Delta|\le H_{XY}-r(H_X+H_Y)$. Here cross entropy is at least entropy, by $\log z\le z-1$. Since $H_{XY}\le H_X+H_Y$ and $H_{XY}\le(H_X+H_Y)/2+H_\Delta$, the right side is at most $2(1-r)H_\Delta$ (split at $H_X+H_Y=2H_\Delta$). These entropy bounds follow from the same cross-entropy inequality against product marginals and the bijections $(X,Y)\leftrightarrow(X,\Delta)\leftrightarrow(Y,\Delta)$. Comparing the law of $\Delta$ to the normalized signed geometric law proportional to $w^{|j|}$ gives
   $$
   \mathbb E|\Delta|\le\frac{\log((1+w)/(1-w))}{\log p/[2(1+\sigma)]+\log w}
   $$
   for each positive denominator. The verifier tries $w=1/64,\ldots,63/64$.
3. Weight the same two arms and outside square by $|i-j|$. Their total is at most $2h_1t^{3/4}+[2l/(1-l)^2]t^{3/2}$, with $h_1^4=2\sum_{j\ge1}j^4l^{4j}$. This uses Hölder on the arms and shifted Cauchy–Schwarz on the square. For $v=l^4$, $h_1^4=2v(1+11v+11v^2+v^3)/(1-v)^5$, by differentiating a geometric series.

Summing $(1+C_p)\mathbb E|\Delta|\log_2p/2$ gives the following outward cumulative bounds.

| Prime ceiling | 64 | 128 | 256 | 1024 | 4096 | 32768 |
|---|---:|---:|---:|---:|---:|---:|
| Expected shared-cut loss in bits, rounded up | 205 | 278 | 308 | 344 | 372 | 410 |

For grouped primes the lower endpoint supplies the kernel envelope, the entropy denominator and all uniform estimates, and the upper endpoint supplies $\log_2p$. This is valid because (4) with a smaller kernel implies (4) with a larger one. At any unused prime $p>P$, $\lambda<1/12$. At $l=1/12$ the verifier gets $m<1.01,\ t<0.001$. Since $(1-t)^{3/2}\le1-3t/2+t^2/2$, (6) gives
$$
 t^{1/4}\le A\lambda,\qquad
 A=\frac{2(2/(1-12^{-4}))^{1/4}}{3/2-t_{\rm up}/2-m_{\rm up}\sqrt{t_{\rm up}}},\qquad m_{\rm up} A^6<18 .
$$
Both-missing edge mass is at most $mt^{3/2}<18p^{-s}$, $s=6/q=72/49$. The exact sieve groups primes through $2^{20}$ into intervals with upper endpoint at most $65/64$ times the lower. Beyond $N=2^{20}$, partial summation and Section 5 give
$$
 \sum_{p>N}p^{-s}\le\frac{1.152\,sN^{1-s}}{(s-1)\log N}.
$$
Indeed replace $1$ by $\log p/\log N$, integrate against $\theta$, and drop the negative endpoint term. The resulting total including the factor 18 is below $0.02736$.

## 5. Packing both coordinates

Here are the sieve facts with their proofs. Let $\theta(x)=\sum_{p\le x}\log p,\ \psi(x)=\sum_{p^k\le x}\log p,\ T(x)=\log(\lfloor x\rfloor!)$. Put $B(x)=T(x)-T(x/2)-T(x/3)-T(x/5)+T(x/30)$. Each prime power contributes its log-prime times $b(v)=\lfloor v\rfloor-\lfloor v/2\rfloor-\lfloor v/3\rfloor-\lfloor v/5\rfloor+\lfloor v/30\rfloor,\ v=x/p^k$. The 30-periodic coefficient takes only values 0 and 1 and equals 1 on $[1,6)$, by checking 30 residues. Thus $\psi(x)-\psi(x/6)\le B(x)$. Integral comparison with $\log t$ gives $|T(x)-(x\log x-x)|\le1+2\log(x+1)$, also for $0<x<1$. The $x\log x$ terms cancel, giving a linear coefficient $\log(2^{15}3^{10}5^6/30)/30<0.922$. Sum on the scales $x/6^j\ge1$: the geometric series and at most $1+\log x$ errors give
$$
 \theta(x)\le\psi(x)\le(6/5)0.922x+20(1+\log x)^2\quad(x\ge2).
$$
The relative error decreases for $x>e$. Hence $\theta(x)\le1.2x$ for $x\ge P$, $1.152x$ for $x\ge2^{20}$, and $1.107x$ for $x\ge2^{32}$.

For integer $z\ge2$, the count through $X$ of integers having no prime factor $\le z$ is at most $X/H_z+z^2$, $H_z=\sum_{i\le z}1/i$. To see this, let $\mu(d)$ denote the Möbius function and $\phi(d)$ Euler's totient. Put $G=\sum_{r\le z}\mu(r)^2/\phi(r),\ y_r=\mu(r)/(G\phi(r)),\ w_d=d\sum_{d\mid r\le z}\mu(r/d)y_r$, where the last sum is over multiples of $d$ up to $z$. Divisor inversion gives $\sum_{r\mid d}w_d/d=y_r$ (sum over $d\le z$), and $w_1=1$. This follows by expanding $\sum_{h\mid m}\mu(h)=\mathbf1_{m=1}$. For squarefree $d$,
$$
 |w_d|=\frac d{\phi(d)G}\sum_{s\le z/d,\ (s,d)=1}\mu(s)^2/\phi(s)\le1.
$$
Indeed $G$ includes all $st$ with such squarefree $s,\ t\mid d$ and $\sum_{t\mid d}1/\phi(t)=d/\phi(d)$. Other $w_d$ vanish. The square of $\sum_{d\mid m,d\le z}w_d$ majorizes the indicator. After summation the floor error is at most $z^2$, and the main coefficient is $\sum w_dw_e/\operatorname{lcm}(d,e)=\sum_r\phi(r)y_r^2=1/G$. Use $\sum_{r\mid h}\phi(r)=h$ by classifying fractions of denominator $h$. Finally $G\ge H_z$: numbers with squarefree prime support $r$ have full reciprocal sum $\prod_{p\mid r}(p-1)^{-1}=1/\phi(r)$.

Call an integer $Z$-rough if no prime $\le Z$ divides it. Write $M'=2^{325},\ D=202,\ \gamma=13/100,\ \tau=1.108/\log M'$. We need only the following two one-dimensional estimates.
* The number of $P$-rough integers **greater than 1** through $X$ is at most $\gamma X$. It vanishes through $P$. Up to $P^2$ they are primes and their number is at most $1.2X/\log P$. Beyond $P^2$, sieve with $z=2048$: $H_z\ge\log z+1/2$ by trapezoidal integration of $1/t$, and $z^2/X\le1/256$.
* For $X\ge M'$, all $M'$-rough integers through $X$ number at most $\tau X$. Up to $M'^2$ they are 1 and primes greater than $M'$, bounded by $1+1.107X/\log M'$. Above $M'^2$ use the sieve with $z=M'/2^{10}$. Relative to $X/\log M'$ its cost is at most $325/315+325\log2/2^{20}<1.108$.

Take a pairwise $M'$-separated family of fractions $c/d$ in lowest terms, each coordinate $P$-rough. On either axis (integers $c>1$ or reciprocals $1/d$ with $d>1$), the count with nontrivial coordinate $\le L$ is at most $L/D$. For $L\le M'$ there is at most one by separation, and any nontrivial coordinate exceeds $P>D$. For $L>M'$, factor out one assigned prime in $(P,M']$, if present. The map $c\mapsto c/p$ is injective on the assigned members, as a collision would give height at most $M'$. The rest are $M'$-rough. Thus the count is at most $L(1/P+\tau)<L/D$.

An **interior** fraction has both coordinates greater than 1. Its count in *every* anchored rectangle $c\le A,\ d\le B'$ is at most
$$
 AB'(2\gamma/P+\tau^2)<AB'/(144D).                              \tag{7}
$$
If the numerator has an assignable prime, $(c,d)\mapsto(c/p,d)$ is injective and contributes at most $\gamma AB'/P$. Otherwise try the denominator identically. If neither has an assignable prime, **both** coordinates are $M'$-rough and greater than 1. This class vanishes unless both sides exceed $M'$, and otherwise contributes at most $\tau^2 AB'$. This second sieve is important. Treating every denominator as arbitrary loses most of the final improvement.

For the comparison computations a generic rectangle bound $AB'/D$ holds after removing the unit fraction. Swap coordinates so $A\ge B'$. If $A\le M'$, there is at most one fraction per second coordinate; when $A>D$ this suffices, and $A\le D<P$ permits no nonunit. For $A>M'$ apply the numerator injection and the rough count with arbitrary denominator. If the denominator must be greater than 1, replacing its count by $\gamma B'$ gives the single-sieve interior bound $\gamma AB'/D$.

## 6. Counting edges without a real size coordinate

Write $u^*=cd,\ v^*=fg$, and give a vertex weight $1/\sqrt{u^*}$. Suppose the count of interior points in every anchored rectangle is at most $\eta$ times its area. At fixed $u=(c,d)$ their neighbor weight is at most
$$
 \eta K(R)\sqrt{S/(cd)}.                                         \tag{8}
$$
Indeed $f\le V_0/d,\ g\le U/c,\ fg\le L=S/(cd)$. Dropping the last constraint and integrating the product of the two decreasing weights gives the first constant $4\sqrt R$. Nonnegative mixtures of anchored rectangle indicators may be integrated against the counting bound.

For the other constant, majorize $(fg)^{-1/2}\mathbf1_{fg\le L}$ by $L^{-1/2}\phi(\log(fg/L))$, where $\phi(v)=e^{-v/2}$ for $v\le0$, and $(1-v/2)_+$ otherwise. This decreasing convex function is a positive mixture of $(h-v)_+$ (integrate its second derivative measure twice). Each such function of $\log(fg/L)$ is a positive mixture of anchored rectangles: integrate $\mathbf1_{f\le e^s,\ g\le Le^{h-s}}$ in $s$. Intersecting with the two upper coordinate bounds preserves this property. After continuous integration the coefficient of $\sqrt L$ is
$$
 I(R)=\int_{-\infty}^{\log R}e^v\phi(v)(\log R-v)\,dv .
$$
This follows by integrating first along products $fg$ in the rectangle of area $RL$. For $\log R\ge2$, direct integration gives $I(R)=2+(1+e^2)\log R/2$. It is nondecreasing. Since $e^2<37/5$, the logarithmic expression defining $K$ majorizes $I(R)$ throughout. The reversed edge estimate has identical constants.

We next show that the good-edge matrix has Euclidean operator norm at most
$$
                    K_*(R)\sqrt S/D .                             \tag{9}
$$
For now omit the unit $1/1$. On either ray of axis points the rank bound from Section 5 gives weight sum through $L$ at most $2\sqrt L/D$, by integration of the decreasing weight. At any vertex the two rays together cost at most $4\sqrt{S/u^*}/D$. By (7) and (8) the interior costs at most $j\sqrt{S/u^*}/D$. Thus the first coefficient $4+j$ in (9) works on both sides.

For the sharper coefficient, if either oriented budget is less than $P$, (5) forces the two participating sides onto single rays, since any nontrivial rough coordinate exceeds $P$. The coefficient 2 suffices. Otherwise both budgets are at least $P$. For a vertex on a ray, neighbors on the same ray satisfy $u^*v^*\le S$. Those on the opposite ray satisfy $u^*v^*\le U$ or $\le V_0$; both $U/S=R/V_0$ and $V_0/S=R/U$ are at most $R/P$. Thus the ray-to-ray row coefficient is at most $i$. For the two types (axis, interior), the coefficients for a weighted row sum are consequently bounded by the matrix
$$
 \begin{pmatrix}i&j\\4&j\end{pmatrix}.
$$
The bounds hold on both sides of the bipartite graph. Multiply the weights of each type by the corresponding component of the positive right eigenvector of this matrix. Its larger eigenvalue is exactly the second coefficient defining $K_*$. To verify the operator assertion behind this argument, if $\sum_v A_{uv}w_v\le Lw_u$ and the analogous column bounds hold, Cauchy–Schwarz applied to $A_{uv}^{1/2}(w_v/w_u)^{1/2}x_u$ and $A_{uv}^{1/2}(w_u/w_v)^{1/2}y_v$ gives $\sum A_{uv}x_uy_v\le L\|x\|_2\|y\|_2$.

There is also a preliminary version of (9) with $D$ replaced by 1, **including** the unit on either side. Each ray now has count $\le L$ even if it includes 1, and (7) is stronger than the required interior count. Assign the unit to one ray. If a budget is less than $P$, assign the unit to the forced ray on its side. All the previous row estimates hold. This resolves the possible singleton explicitly.

## 7. Contradiction and strictness

At least $h_0\rho ab$ good edges remain before excluding units, with $h_0=1-d_0-T$. Apply the preliminary operator bound to two indicator vectors. It gives $h_0\rho ab\le K_*\sqrt{Sab}$, and thus (3) and maximality imply
$$
 \rho^{q-2}z^\sigma>h_0^2/W^2.
$$
Since $q-2>\sigma$ and $\rho\le1$, we have $\rho\min(a,b)\ge n\rho z>2^{886}(h_0^2/W^2)^{48}>8192$. There is at most one unit per retained side. Removing edges incident to them costs at most $a+b<\rho ab/4096$ edges.

Let $a',b'$ be the sizes just after the small-prime vertex cut. It removed $\delta\rho ab$ edges by removing vertices, so $a'b'\le(1-\rho\delta)ab$. This improves the use of (9): the surviving indicator vectors have product of norms at most $\sqrt{(1-\rho\delta)ab}$. With $\epsilon=1/4096$ it follows that
$$
 (1-\delta-T-\epsilon)\rho ab\le (K_*/D)\sqrt{S(1-\rho\delta)ab}.
$$
Combined with $F>K_*^2/W^2,\ z\le1$, this requires
$$
 D<W\frac{\rho^{q/2-1}\sqrt{1-\rho\delta}}{1-\delta-T-\epsilon}
 \le W\frac{2}{3\sqrt3\,d_0(1-d_0-T-\epsilon)}<202 .
$$
For the middle bound, the fraction for fixed $\rho$ increases with $\delta$ (differentiate, or square and cross-multiply). Put $\delta=d_0$, use $q/2-1\ge1$, and maximize $\rho\sqrt{1-d_0\rho}$; its unrestricted positive maximum is $2/(3\sqrt3\,d_0)$. The final strict arithmetic comparison contradicts $D=202$. Thus $g_1>1/J$. Equation (2) gives $g_{J/(J-1)}\ge1-[J/(J-1)](1-g_1)>0$, proving (1).

## 8. Comparison, ablations, and limits

| Result | Universal relative gap | Additional quantitative information |
|---|---:|---|
| Hu–Jing, printed parameter recipe | $<2^{4-2^{43}}$ | Upper bound on that recipe; their theorem proves existence. Their sparse choice is $5/192$. |
| R1 | $1/(2^{43,600,000,011}-1)$ | $g>2^{-43,600,000,011}$; sparse relative gap $>0.14010$. |
| R2 | $1/(2^{912}-1)$ | $g>2^{-912}$; sparse relative gap $>0.15029$. |

For the first comparison, in Hu–Jing's displayed choices $C=64,\varepsilon=1/64,\eta\le1$ give $f'\le\varepsilon^{5/2}/(4C^2)=2^{-29}$ and $C'\ge512/f'\ge2^{38}$. Their $X=\lceil e^{8C'}\rceil$, $N_0\ge(8C'2^{\pi(X)})^2$ and $\kappa(C')\le1/(C'N_0^2)$ imply an upper bound $2^{-4\pi(X)}$. The finite Euler product through $X$ dominates $H_X$; its $j$-th prime factor is at most $(j+1)/j$, so $\pi(X)+1\ge H_X\ge\log(X+1)>8C'$. The later parameter choices only decrease the number. This compares printed recipes independently of their unspecified constants, without assuming that either result is optimal. The circle-dilation and valuation-graph framework follows [Hu and Jing, arXiv:2610.23790v1](https://arxiv.org/abs/2610.23790). The primary text is also supplied locally in the track.

**What each counting change buys.** The following are exact sufficient parameters from the same verifier. They hold $q,\sigma,P$, the 575-bit small-prime allowance, and the maximum discarded fraction fixed. The $D$ column rounds the final density inequality upward. Packing bits are the ceiling required by $1/P+1.108/(e\log2)<1/D$ in these rows. The last row additionally checks (7). The integral column is a certified upper bound in millionths.

| Counting method | Layer scale $W$ | Integral | $D$ | Packing bits |
|---|---:|---:|---:|---:|
| Residual real-size bins, base 4 | 1540 | 165774 | 3206 | 5681 |
| Two oriented height budgets, no size bins | 760 | 166088 | 1582 | 2658 |
| Use the exact $ab$ cap as the third budget | 584 | 165977 | 1216 | 2019 |
| Separate axes, sieve one interior coordinate | 252 | 165619 | 525 | 853 |
| Sieve both interior coordinates and use ray orientation | 97 | 165910 | 202 | 325 |

For the first row, bin $c/d$ by powers of 4, offsetting the two origins by $U/V_0$. Within one bin the rectangle up to complexity $L$ has area at most $2L$, giving a weighted rank bound $4\sqrt L/D$. At bin difference $h$ the extra product restriction is $XY\le UV_0\,4^{1-|h|}$, because $(X/Y)/(U/V_0)$ or its inverse is at least $4^{|h|-1}$. The row coefficient is consequently $4\sum_{h\in\mathbb Z}\min(1,\sqrt{4R}\,2^{-|h|})$, exactly the expression evaluated in the verifier. The height-only row uses $4\sqrt R$. The third row uses $K$, the fourth $\min(K,4+0.13K)$. These are method comparisons, not claims about optimum constants for all real-bin arguments.

The cancellation itself saves **366** units of $D$ in the matched 1582-to-1216 comparison. The subsequent two arithmetic refinements save **691** and **323** units. R1 paid for a small-prime product bounded by 5900 raised to $q$. In R2 the initial graph quality (3) has **no multiplicative prime-product penalty**. The replacement spends 575 separation bits and a directly certified expected loss below 410 bits. The concentration constant drops from 737 to 18, the explicit prime cutoff from $2^{32}$ to $2^{15}$, and the certified discarded square mass is below $0.02736$. The final packing cost changes from $43{,}600{,}000{,}000/21{,}000{,}000{,}000$ to $325/202$ bits per unit of $D$. These changes interact; they cannot all be added as independent savings. The total difference in the uncovered-measure exponents is exactly **43,599,999,099**.

The local norm and the shared cut have separate matched certificates. Keeping the rest of the computation fixed, dropping the discrete Sobolev norm raises the rounded cut-cost bound from **410 to 493 bits**. Dropping exponential tilting also gives 493. Using independent cuts on the two sides gives **574**. Thus the Sobolev-plus-tilt gain is 83 bits and sharing the cut saves another 164 relative to independent cuts with the same norm. These are differences between outward-rounded sufficient bounds. With the same tail coefficient 18, the all-integer integral benchmark $18P^{1-s}/(s-1)$ lies between 0.29123 and 0.29124, compared with the prime-only bound 0.02736.

**Why retain both height budgets?** Pure $ab$ gives the desired linear layer budget $S=(7/18)n^2/t$. A universal rank bound $O(L)$ for all separated rough fractions $cd\le L$, with no ratio control, is false for fixed $P,M$. Let $Q$ be the product of primes through $P$, take a fixed list of prime denominators $d>P$, and use $c\equiv1\bmod Q,\ d\nmid c$. For each $d$ there are $L(1-1/d)/(Qd)+O(1)$ such numerators through $L/d$. The reciprocal sum of the primes diverges: otherwise the Euler products would be bounded by summing $-\log(1-1/p)\le2/p$, contrary to divergence of $H_X$. Taking the list long and then $L$ large makes the count divided by $L$ arbitrarily large. Each fraction conflicts with at most $M^2$ others at height $\le M$, since there are at most $M^2$ reduced ratios of that height. Greedy deletion retains a positive fixed proportion. R2 avoids a real coordinate while still using the two oriented caps on actual edges.

**The next bottleneck.** Of the 900 separation bits, 575 protect the original within-side heights while stripping primes; 325 pay for packing. The preliminary bound gives a quantified cardinality estimate only with $\sigma>0$. At $\sigma=0$ an all-fixed one-edge state can have $a=b=S=1,\ F=1$, satisfying every local upper envelope. Both rank-one vertices could then have to be removed. This is a genuine missing inference in that version of the argument, not a counterexample to the theorem. Very small positive $\sigma$ explicitly costs the power $1/\sigma$ in Section 7. Improving the joint distribution of the two small-prime endpoint costs, or retaining the unit without a cardinality cutoff, are concrete next targets.

The Fourier calculation gives the same pair correction: the interval's nonzero coefficients are $\sin(2\pi kd)/(\pi k)$, and only common frequencies $kab$ survive for a coprime pair. The resulting absolutely convergent sine-product sum has a $1/(ab)$ envelope. This observation alone supplies no stronger high-density packing bound. There is also a real obstruction on an integer ray. The primes in $(\sqrt X,X]$ are pairwise of height $>\sqrt X$ and, for large even $X$, number $\gg X/\log X$. Indeed $\binom{X}{X/2}\ge2^X/(X+1)$ divides $\operatorname{lcm}(1,\ldots,X)$ by the factorial floor formula. Thus $\psi(X)\ge X\log2-\log(X+1)$; higher prime powers and primes below $\sqrt X$ together cost at most $2\sqrt X\log X$. Consequently an exponential separation scale in a generic one-ray density lemma is unavoidable. The argument does not rule out a better bound using the full original speed graph. Similarly the density near $M'^2$ does not give a uniform factor $1/2$ in the rough-number bound for every $X\ge M'$.

### Parameter search

The exploratory program searches 936 triples over 26 choices of $q$ from 2.051 to 5.99, six penalties $0,1/96,1/64,1/48,1/36,1/24$, and six prime cutoffs from 1024 through 262144. It varies $r=1-(1+\sigma)/q$. The large-prime tail power is $2r/(1+\sigma)$, which must exceed one for this summation. The search estimates the cost of the same proof with a general atom-peeling estimate, grouped primes, numerical integration, and no special discrete Sobolev inequality. Representative minimum predicted separation exponents at each $q$, rounded to the nearest integer, are:

| $q$ | 2.051 | 2.5625 | 3 | 3.5 | 4 | 4.5 | 5 | 5.99 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Exploratory exponent | no passing candidate | 3600 | 1269 | 969 | 919 | 978 | 1137 | 1788 |

The smallest value of this generic numerical estimate occurred at $q=4,\sigma=1/48,P=262144$. The exact proof uses $q=49/12$ to retain $r=3/4$, which makes the sharp discrete Sobolev and rational fourth-power estimates available. It certifies 900 with a smaller cutoff. This is a grid search, not a proof of global optimality over continuous parameters. A zero penalty is counted as a failed cardinality certificate, as explained above. No output of the search is an input to the theorem.

## 9. Reproduction

Run these commands from this directory:

    python3 -B verify_r2.py
    python3 -B stress_test_r2.py

The verifier uses the Python standard library. Square and higher roots are enclosed by taking integer roots of the rational radicand times a fixed dyadic scale to the appropriate power, rounding down or up by one grid unit. For logarithms reduce to $[1,2]$ and use $2\sum_{j\ge0}u^{2j+1}/(2j+1)$, $u=(x-1)/(x+1)\le1/3$. Sixteen terms, an explicit geometric tail and four grid units per term enclose the sum even after intermediate round-downs. The separate faster upper logarithm in the layer sum uses the first three terms and a geometric bound starting at degree seven. Prime lists use the ordinary sieve of Eratosthenes. For a lower norm witness, iteration merely chooses rational test data; the final quotient is independently evaluated from below.

The deterministic stress test checks 1,834 distinct speed sets, 5,000 additional large-pair cap comparisons, and exact endpoint sweeps. It exhausts vertex-subset pairs in small graphs, maximizes the actual powered graph functional, and checks its arbitrary-cut and coordinate envelopes. Further checks cover 2,200 packing injections and shared cuts, 1,600 operator and induced-edge cases, 1,000 signed Sobolev sequences, 900 large-prime models with genuinely nonzero discarded square mass, and 600 rectangle mixtures. The proof, not sampling, covers all speeds and all $n$.

The optional exploration can be reproduced with NumPy and SciPy installed:

    python3 -B explore_r2.py
