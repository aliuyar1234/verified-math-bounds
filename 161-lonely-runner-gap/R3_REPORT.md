# Track 161, round 3 · A universal lonely-runner gap

For a set of $n\ge2$ distinct positive integer speeds, let $g_x$ be the length in one period of the times when every $\|vt\|>x/(2n)$. Let $g=g_1$ and $\mathrm{ML}=\max_t\min_v\|vt\|$. The universal result of this round is

$$g>2^{-117},\qquad \mathrm{ML}>\frac{1+1/(2^{117}-1)}{2n}.$$

If at most $n^2/64$ **unordered** pairs have $\max(u,v)/\gcd(u,v)\le64n$, then $g>0.0630289$ and $\mathrm{ML}>1.19018/(2n)$.

The main saving comes from counting the neighbors of one speed at a time. If two speeds differ by a large small-prime factor, their remaining ratio has a correspondingly smaller budget. A single cut chosen in advance for every speed loses this information. The proof below also explains why the conjectured improvement to the single-radius uniform pair cap fails.

## 1. Circle inequalities and exact caps

At $d=x/(2n)<1/2$ place intervals of half-length $d/v$ at the centers $j/v$ on the circle. Their multiplicity $N$ satisfies $\int N=x$ and $w_x=\int(N-1)_+=x-1+g_x$. Retain the longest interval at each repeated center. At $x=1$ the sum of removed lengths is $n^{-1}\sum_v p_v\le g$, where $p_v$ is the density of the union of the multiples of $v/\gcd(u,v)$ over $u<v$ in the set. Indeed all those moduli divide $v$ and exactly those center indices are removed. A speed with $p_v<1/M$ therefore has reduced height greater than $M$ to every smaller speed.

We also need $g\ge1/(\pi n)$. The Fourier coefficient of $N$ at the least speed is $\sin(\pi/n)/\pi$. Every larger speed has that coefficient zero by summing roots of unity. This coefficient has modulus at most $\int|N-1|=2g$. Concavity of sine on $[0,\pi/2]$ gives the assertion. The inequality $\pi<4$ follows from the circumscribed square. Under the putative failure this already forces $n\ge16$. Then $\sin z\ge z-z^3/6$ at $z=\pi/n$ (integrate $\cos z\ge1-z^2/2$) improves the bound to $g>49/(100n)$.

For a pair of reduced coprime speeds $a<b$, set $B(t)=\sum_{j\ge1}(t-j)_+$ and $D(t)=\{t\}(1-\{t\})$. The unequal-center intersection length is
$$q_d=\frac{2[B((b+a)d)-B((b-a)d)]}{ab}
=4d^2-\frac{2d}{b}+\frac{D((b+a)d)-D((b-a)d)}{ab}.$$
Reduction preserves measure under multiplication of time by the gcd. Positive center displacements on the lifted line are $j/(ab)$, once per simultaneous integer translate. The intersection length is the difference of the two indicated positive parts divided by $ab$. The second identity follows by summing the arithmetic progression for $B$. Equal centers contribute $2d/b$.

Write $Q_x$ for the sum of $q_d$ over ordered distinct speeds. For $0<x<s x<n$,
$$g_x\ge1-1/s-\tfrac12(Q_{sx}/s-Q_x),\qquad 1-g_{sx}\le s(1-g_x). \tag{1}$$
Here are details of the dilation step. For finitely many real intervals, color them with $k$ colors so that exactly $\min(N,k)$ colors occur at each point off endpoints. At a left endpoint use an unused color if fewer than $k$ are active. Otherwise copy the color of the interval with the $k$-th largest right endpoint. The largest $\min(N,k)$ active right endpoints have distinct colors at every step. Resolve ties consistently. For a fixed color, expanding all centers by a common factor cannot shrink the union. Between endpoint crossings the derivative of each component length is the difference of the original centers furnishing its right and left extremities. These are ordered because both corresponding endpoints are ordered. Length varies continuously. Maximizing the sum of colored lengths over colorings and rescaling space proves that $\int(N-k)_+/x$ is nondecreasing in $x$. Apply this on finitely many consecutive lifted periods and divide by their number. The bounded end strips have bounded multiplicity, so the circle inequality follows. For $k=1$ this gives the second part of (1). For the first, use $N(N-1)-2(N-1)_+=2\sum_{k=2}^{n-1}(N-k)_+$ and note that the equal-center part of $\int N(N-1)$ is linear in $x$. Substitute $w_x=x-1+g_x$ and $g_{sx}\ge0$.

For a probability mixture of dilations $s>1$, put $m=\mathbb E(s-1)$ and $G(t)=\mathbb E[D(st)/s]-D(t)$. The pair correction after subtracting the quadratic term is $[G(t)-G(u)]/(ab)$, $t=(b+a)d$, $u=(b-a)d$. For finite rational mixtures $G$ is periodic with period the lcm of the denominators. On each interval between integer or rescaled-integer knots,
$$G'(t)=2(\mathbb E\lfloor st\rfloor-\lfloor t\rfloor-mt).$$
Let $c_0=\sup_{t>0}G'(t)/(2t)$, $c_b=\sup G'$ and $c_{ab}=\max G-\min G$, using one-sided limits. These bound the normalized correction by
$$\min(c_0 x^2,\ c_b xn/b,\ c_{ab}n^2/(ab)). \tag{2}$$
The first bound integrates against $2t\,dt$, since $t^2-u^2=x^2ab/n^2$. The positive supremum of $G'(t)/(2t)$ occurs at a right limit in the first period. Its numerator before subtracting $m$ is a nonnegative constant divided by $t$ between knots. The derivative repeats thereafter. The concave quadratic on each knot interval attains its maximum at an endpoint or its vertex and its minimum at an endpoint. This proves the finite exact algorithm in the verifier.

**Every single dilation $1<s<2$ has true uniform supremum 1.** At $t=1/s+$ the derivative quotient tends to $s-(s-1)=1$. For the reverse bound, $\lfloor st\rfloor-\lfloor t\rfloor\le st$ for $t>0$. These derivative suprema are also suprema over integer speed pairs. Take $a=1$, $n\to\infty$ and $b/(2n)$ approaching an interior point from either side. The normalized divided difference tends to the derivative quotient there. Approach the maximizing knot in a second limit. The same realization proves sharpness of the uniform cap for the rational mixtures. The verifier checks the suggested six rational dilations individually.

Our dense-branch mixture uses equally spaced rational knots $s_j=j/k$, $l\le j\le v$, with survival probabilities $\Pr(s\ge s_j)=l/j$. The final triple $(k,l,v)$ and its certified caps appear in Section 8. Write $A=2\mathbb E(1-1/s)-m$. At baseline (1) gives $2g\ge A-n^{-2}\sum w$, where $w$ is the right side of (2) at $x=1$. The strict domain $sx<n$ holds for the mixture used here.

## 2. Selecting a graph and controlling the large primes

Let $E$ be the separation exponent, $j$ the additional bits, $M=2^E$, and suppose $g\le2^{-E-j}$. Delete speeds with $p_v\ge 1/M$. Their number is at most $n/2^j$. The remaining speeds have pairwise height $>M$. Let $L(t)$ be the number of ordered surviving edges with $w\ge t$ divided by $n^2$. Integration of edge indicators gives
$$\int_0^{c_0} L(t)\,dt\ge A-2^{1-E-j}-2c_0/2^j. \tag{3}$$
Orient a reduced ratio as $X/Y$. At threshold $t$ its three budgets are $U=V_0=c_bn/t$, $S=c_{ab}n^2/t$ for $X,Y,XY$. Write $R=UV_0/S$. For the moment let $C(R)$ and $H$ be the positive functions and constant certified below. Section 8 proves
$$\int_0^{c_0}\min(1,[\sqrt{c_{ab}/t}\,C(R)/H]^{2/q})\,dt
 < A-2^{1-E-j}-2c_0/2^j.$$
Thus at some positive $t$, $L(t)^q n^2/S>(C(R)/H)^2$.

In the bipartite graph on two copies of the original $n$ speeds we may restrict either vertex set and fix any prime $p>P$ to constant valuations $i,j'$ on the two sides. Divide the respective budgets by $p^{(i-j')_+},p^{(j'-i)_+},p^{|i-j'|}$. Hence $R$ stays constant. With side sizes $a,b$ (no longer the pair's speeds), density $\rho$ and $z=ab/n^2$, maximize $F=\rho^q ab z^\sigma/S$. The initial graph has the preceding strict quality bound, and the maximum is over a finite set after omitting primes absent from every speed. Write $\mu$ for the uniform edge distribution, $\alpha,\beta$ for the uniform vertex distributions. Put $r=1-(1+\sigma)/q$. For any pair of vertex subsets and for levels of an unfixed prime $p>P$, maximality gives
$$\mu(A,B)\le(\alpha(A)\beta(B))^r,\qquad
\mu_{ij'}\le p^{-|i-j'|/q}(\alpha_i\beta_{j'})^r. \tag{4}$$
Raise the ratio of the two sides to power $q$ to obtain the change in $F$. Independently $\rho\mu(A,B)\le\alpha(A)\beta(B)$ by simply counting possible edges.

For each such prime choose a reference level maximizing $\alpha_i\beta_i$. Let $t$ now denote the mean missing vertex mass there. Here is a self-contained estimate uniform over the two vertex distributions. Write $w_0=1/(1-r)$, $d=2r-1$, $\lambda=p^{-1/q}$, $x=\lambda^{w_0}$. Three-factor Hölder with exponents $w_0,w_0,1/d$ bounds the off-diagonal mass by $k=(2\sqrt{x}/(1-\sqrt{x}))^{2/w_0}$, splitting the kernel equally between the first two factors. The diagonal is at most $(\max_i\sqrt{\alpha_i\beta_i})^d\sum_i\sqrt{\alpha_i\beta_i}\le (1-t)^d$. Thus $t\le1-(1-k)^{1/d}$ when $k<1$.

If the individual missing masses are $t\pm u$, the central cell costs $((1-t)^2-u^2)^r$. Hölder on the two arms and concavity give their combined bound $2h[t(1-t)+u^2]^r$, where $h=(2x/(1-x))^{1/w_0}$. The outside rectangle costs at most $(t^2-u^2)^r$ by the free subset inequality. Their sum decreases with $u^2$ for $h\le1$. It is concave, and the derivative at zero is nonpositive by AM–GM on the first and last derivatives. Endpoint cases follow by continuity. Consequently
$$1\le (1-t)^{2r}+2h[t(1-t)]^r+t^{2r}.$$
Using $(1-t)^{2r}\le(1-t)(1-(2r-1)t)$ yields, whenever the denominator is positive,
$$ t\le c x,\qquad c=\frac{2}{1-x}\left[\frac{2}{2r-(2r-1)t-t^{2r-1}}\right]^{w_0}. \tag{5}$$
Start with the seed and substitute decreasing upper bounds on the right. Every iteration is an implication. On a prime block use its smallest prime to bound $c$ throughout.

Call an edge good if at every unfixed $p>P$ at least one endpoint is at reference. Split the primes into consecutive bands with upper endpoints $4P,16P,64P,\ldots$, ending the finite sum at $2^{20}$ and including the entire infinite remainder in its last band. The discarded fraction is at most $T(\rho)=\sum_i\min(T_{1i},T_{2i}/\rho)$, using both the free rectangle bound $t^{2r}$ and the elementary absolute-density bound $t^2$. Write $T_1=\sum_i T_{1i}$ and $T_2=\sum_i T_{2i}$. The numerical bounds sum (5) over primes through $2^{20}$, grouping with upper endpoint at most $65/64$ times the lower. For exponent $v>1$ and $N=2^{20}$,
$$\sum_{p>N}p^{-v}\le\frac{1.2vN^{1-v}}{(v-1)\log N}.$$
Replace $1$ by $\log p/\log N$, use partial summation and $\theta(y)\le1.2y$ proved below, and drop the negative endpoint term. The relative and absolute summands have exponents $2r/(1+\sigma)$ and $2/(1+\sigma)$.

Remove the fixed primes and divide out the large-prime reference on each vertex. Write the resulting vertex as its small-prime part times its remaining reduced fraction $c/d$, where $c,d$ have no prime factor $\le P$. On a good edge let the oriented ratio of the **small** parts be $N_1/N_2$, and the right rough fraction $f/g'$. At large primes the reference condition prevents any cancellation between vertex factors. Thus
$$ c g'\le U/N_1,\quad d f\le V_0/N_2,\quad c d f g'\le S/(N_1N_2). \tag{6}$$
Two original incident vertices on one side still have height $>2^E$ to each other. Fixed factors are identical on that side. The height $\max(h,k)$ of a reduced fraction $h/k$ is submultiplicative.

## 3. Two elementary sieves

Write $\psi(x)=\sum_{p^k\le x}\log p$, $\theta(x)=\sum_{p\le x}\log p$, and $T(x)=\log(\lfloor x\rfloor!)$. For balanced coefficients $\sum c_d/d=0$, the factorial combination $B_c(x)=\sum c_dT(x/d)$ has linear part $xL_c$, $L_c=-\sum c_d\log(d)/d$, with error at most $\sum|c_d|(1+2\log(x+1))$. This follows by integral comparison of $\sum\log i$ with $x\log x-x$, including $0<x<1$. Its prime-power coefficient is $b(v)=\sum c_d\lfloor v/d\rfloor$, $v=x/p^k$.

For $c_1=1,c_2=c_3=c_5=-1,c_{30}=1$, the 30 residue classes certify $b(v)\ge\mathbf1_{[1,6)}(v)$. Summing $B_c(x/6^j)$ bounds $\psi(x)$ by $(6/5)L_c x+20(1+\log x)^2$ for $x\ge2$. The relative error decreases for $x>e$. The verifier checks the bound at 32768 and sieves the smaller prime powers at each jump, yielding $\psi(x)\le1.2x$ for every $x\ge0$. The ten coefficients supported on divisors of 210 given in the verifier improve the asymptotic upper coefficient to $1.074$.

Here is a finite elementary refinement for the packing scale. Take $D_0=4096$, $c_d=\mu(d)$ for $d\le D_0$, and $c_{D_0+1}=-(D_0+1)\sum_{d\le D_0}\mu(d)/d$. Divisor cancellation gives $b(v)=1$ on $[1,D_0]$. For doubling intervals $[Z,2Z)$ starting at $D_0$ up to $2^{20}$, let $d_Z$ bound $(1-b(v))_+$ on that interval. Compute these bounds at the integers, rounding the balancing coefficient down on a $2^{-16}$ mesh. Beyond $2^{20}$ use $1+\sum|c_d|$, by balance and $|\lfloor u\rfloor-u|\le1$. Therefore
$$\psi(x)\le xL_c+\|c\|_1(1+2\log(x+1))
 +1.2x\left(\sum_Z d_Z/Z+(1+\|c\|_1)/2^{20}\right).$$
The integer sieve in the verifier computes all step values by accumulating the multiples of each $d$. It certifies $\psi(x)\le1.024x$ for $x\ge2^{27}$ by checking the decreasing relative error at the left endpoint. This proof uses finite arithmetic, not an external prime table.

An integer is $M$-rough if it has no prime divisor $\le M$; this includes 1. For the upper sieve at integer $z$, let $H_z=\sum_{i\le z}1/i$ and $G_z=\sum_{r\le z}\mu(r)^2/\phi(r)$. Use $y_r=\mu(r)/(G_z\phi(r))$ and $w_d=d\sum_{d\mid r,\ r\le z}\mu(r/d)y_r$ for $d\le z$. Möbius inversion gives $\sum_{r\mid d,\ d\le z}w_d/d=y_r$ and $w_1=1$. The square of $\sum_{d\mid n,d\le z}w_d$ majorizes the rough indicator. Summing through $X$ gives an upper bound $X/G_z+(\sum|w_d|)^2$. Indeed the main coefficient is $\sum w_dw_e/[d,e]=\sum_r\phi(r)y_r^2=1/G_z$, since $\sum_{r\mid h}\phi(r)=h$. Also $G_z\ge H_z$, since the reciprocal sum of all integers with prime support $r$ squarefree is $1/\phi(r)$.

For squarefree $d$ the weight magnitude is at most $(d/\phi(d))G_z^{-1}\sum_{s\le z/d}\mu(s)^2/\phi(s)$, and the other weights vanish. Write $C_1=\prod_p(1+1/(p(p-1)))<2$. The product through 32 and the remaining all-integer bound $\exp(1/32)\le32/31$ prove this last assertion. From $d/\phi(d)=\sum_{h\mid d}\mu(h)^2/\phi(h)$ we get $\sum_{d\le Y}d/\phi(d)\le C_1Y$. On summing the weight bound first over $d\le z/s$, the second factor is the same convergent Euler sum. Thus $\sum|w_d|\le C_1^2 z/G_z<4z/G_z$.

For $M_0=2^e$, $e\ge27$, the count of $M_0$-rough integers through any $X\ge M_0$ is at most $\tau_e X$, where
$$\tau_e=\max\left(\frac{1.024}{e\log2}+2^{-e},\quad
 \frac1{h_e}+\frac1{h_e^2}\right).$$
Up to $M_0^2$ there are only 1 and primes greater than $M_0$, so apply the prime bound. Above $M_0^2$ use $z=M_0/4$ in the sieve and $H_z\ge h_e=(e-2)\log2+1/2$ by the trapezoidal upper sum for the convex integrand $1/t$. This improves both the prime interval and the large-$X$ error. It accounts for the lower end of the prime interval, where a uniform factor $1/2$ cannot be obtained just by replacing $\log M_0$ with $\log(M_0^2)$.

## 4. Packing fractions and counting neighbors

Fix any family of reduced fractions $c/d$ with $P$-rough coordinates and pairwise height $>2^e$. Define $L_0=2^{\lfloor e/2\rfloor}$,
$$a_e=\max(1/P,\tau_e+1/L_0),\qquad b_e=2/L_0+(\tau_e+1/P)^2.$$
On either nonunit axis the count through coordinate $X$ is at most $a_e X$. The number of interior points ($c,d>1$) in each anchored rectangle $[0,X]\times[0,Y]$ is at most $b_e XY$.

To prove this, if the part of an integer supported on primes through $2^e$ exceeds $L_0$, it has a divisor $h\in(L_0,2^e]$. Either a single prime works, or multiply primes $\le L_0$ until first crossing $L_0$. Divide the coordinate by one assigned such divisor. Two equal images would have original height at most $2^e$, proving injectivity. On an axis this class costs at most $X/L_0$. Strip the entire small-prime part from the remainder, injectively, to leave a $2^e$-rough integer. If $X>2^e$ use $\tau_e X$. For $X\le2^e$ separation allows at most one axis member, and any such $X>P$. For interiors try the first coordinate, then the second, costing at most $2XY/L_0$. For what remains, strip both small parts. Equal images would give height at most $L_0^2\le2^e$. The number of possible rough images in one coordinate is at most $1+\tau_e X$, also when $X<2^e$. An interior rectangle is empty unless $X,Y>P$. This gives the asserted bound.

The following weighted row bounds need the packing hypothesis **only within each individual neighbor set**. Write $u^*=cd$, $v^*=fg'$, use vertex weights $1/\sqrt{u^*}$, and apply (6) with oriented budgets $U',V',S'$, $R'=U'V'/S'$. If the neighbors' interior count in each anchored rectangle is at most $bXY$, their weighted row sum is at most
$$b K(R')\sqrt{S'/u^*},\quad K(R)=\min(4\sqrt R,\ 2+(21/5)\log\max(R,37/5)).$$
Indeed $f\le V'/d$, $g'\le U'/c$, $fg'\le L=S'/u^*$. Without the product constraint, integrating the two decreasing weights gives the first coefficient. For the second, majorize $(fg')^{-1/2}\mathbf1_{fg'\le L}$ by $L^{-1/2}\phi(\log(fg'/L))$, with $\phi(v)=e^{-v/2}$ for $v\le0$ and $(1-v/2)_+$ otherwise. This convex decreasing function is a positive mixture of $(h-v)_+$ by integrating its second derivative measure twice. Each ramp is a positive mixture of anchored rectangles, by integrating $\mathbf1_{f\le e^s,g'\le Le^{h-s}}$ in $s$. Intersect with the two coordinate bounds. The resulting continuous integral divided by $\sqrt L$ is $\int_{-\infty}^{\log R}e^v\phi(v)(\log R-v)\,dv$. It is increasing and equals $2+(1+e^2)\log(R)/2$ for $\log R\ge2$. The elementary series check $e^2<37/5$ gives the displayed envelope, including $R<e^2$. If all rough fractions through a star are distinct, including the unit, simply use the full rectangle count $XY$ and the coefficient $K(R)$ for every vertex.

For nonunit edges put $b=b_e$, $a=a_e$, $j'=bK(R)$, $i'=2a(1+\min(1,\sqrt{R/P}))$, and
$$D_e(R)=\min\left(4a+j',\frac{i'+j'+\sqrt{(i'-j')^2+16aj'}}2\right).$$
The adjacency matrix has Euclidean norm at most $D_e(R)\sqrt{S'}$. The axis rank bound gives weighted sum $\le2a\sqrt X$ through $X$ by integration. Each of the two axes costs at most $2a\sqrt{S'/u^*}$. For a center on an axis, neighbors on the opposite axis also satisfy $u^*v^*\le U'$ or $V'$. If both budgets exceed or equal $P$, the ratio to $S'$ is at most $R/P$. If a budget is less than $P$, the two sides are forced onto single axes and coefficient $2a$ suffices. Otherwise the two-type row bounds are the matrix $\bigl(\begin{smallmatrix} i'&j'\\4a&j'\end{smallmatrix}\bigr)$. The same bounds hold for columns. Scale the weights by its positive right eigenvector or use the unscaled row bound $4a+j'$. The Schur inequality used here follows by Cauchy–Schwarz with factors $\sqrt{A_{uv}w_v/w_u}\,x_u$ and $\sqrt{A_{uv}w_u/w_v}\,y_v$ if both weighted rows and columns are bounded. In particular $D_e\ge\max(2a,j')$.

If the unit is included in a separated star, it contributes at most $\sqrt{S'/u^*}$, since it is unique there and a feasible neighbor implies $u^*\le S'$. Unscaled rows and columns then give coefficient $1+4a+j'\le D_e(R)(1/(2a)+3)$. This sharper preliminary estimate is used only to control the number of edges incident to units.

## 5. Using the small-prime part of the actual edge

Use integers $h<m<k_*=\lfloor E/2\rfloor$ and $B=E-1$. Write $L=N_1N_2$ in (6). In a fixed row the neighbors' small parts relative to the center have numerator and denominator reversed from the oriented ratios, while in a column they have the displayed orientation. Height is symmetric. If the small parts within a group have mutual height $\le2^b$, then the rough coordinates of distinct neighbors have mutual height $>2^{E-b}$ by submultiplicativity. This simultaneously proves injectivity. The estimates below apply to rows and columns of each edge class, so their Euclidean operator norms add.

1. For $L\le2^h$, small-part height within a star is at most $2^{2h}$. Apply $D_{E-2h}(R)$. For $2^h<L\le2^m$ use $S'=S/2^h$ and the old oriented budgets. The bound is $2^{-h/2}D_{E-2m}(2^hR)$. Coefficients here and below multiply $\sqrt S$.

2. For $2^m<L\le2^{k_*}$, group by $i=\lfloor\log_2N_1\rfloor$, $j'=\lfloor\log_2N_2\rfloor$. The three budgets divide by $2^i$, $2^{j'}$, $2^{i+j'}$, keeping $R$ invariant. Here $m-1\le i+j'\le k_*$ and within-star small height is bounded by $2^{i+j'+2}$. The contribution is at most $A(m-1)D_{E-k_*-2}(R)$, where
$$A(v)=\sum_{s\ge v}(s+1)2^{-s/2}
=2^{-v/2}\left(\frac{v+1}{1-2^{-1/2}}+\frac{2^{-1/2}}{(1-2^{-1/2})^2}\right).$$
In the first two numbered classes we omit edges incident to rough units. Across **all** these classes a fixed center has at most one opposite unit neighbor, since $L\le2^{k_*}$ gives within-star small height at most $2^{2k_*}\le2^E$. Their total number is at most $a+b$ for side sizes $a,b$.

3. For $2^{k_*}<L\le2^B$ use the same dyadic groups and include units. Their rough fractions are distinct within each star: for the same group the height bound is actually $<2^{B+1}$, since $N_1<2^{i+1}$ and $N_2\le2^{B-i}$. Thus the contribution is at most $A(k_*-1)K(R)$.

4. For $L>2^B$, take prime factors in increasing order in the numerator first, then in increasing order in the denominator. Stop just before the product would exceed $2^B$. Call the unused oriented ratio $A_1/A_2$. The selected product exceeds $2^B/p$, where $p$ is the next prime. If a numerator factor remains, the selected part is purely numerator, so for fixed $A_1/A_2$ its within-star height is at most $2^B$. Divide the oriented budgets by $A_1 2^B/p,A_2$ and the product budget by their product. The resulting coefficient is $K(R)2^{-B/2}\sqrt{p/(A_1A_2)}$. Here $p$ is the least prime divisor of $A_1$.

   In the other case only a denominator $A_2>1$ remains. Classify also by $i=\lfloor\log_2 N_1\rfloor$, $0\le i\le B$. The selected numerator is in $[2^i,2^{i+1})$, and its selected denominator is at most $2^{B-i}$ and greater than $2^{B-i-1}/p$. The within-star height is $<2^{B+1}$. Divide the oriented budgets by $2^i, A_2 2^{B-i-1}/p$, and the product budget by their product. The coefficient is $K(R)2^{-(B-1)/2}\sqrt{p/A_2}$. These bounds remain valid for fractional budget divisors less than 1.

For $l_p=1/\sqrt p$ let
$$Z=\prod_{p\le P}\frac{1+l_p}{1-l_p},\qquad Z_-=\prod_{p\le P}\frac1{1-l_p}.$$
Summing the two classes of remainders in step 4 gives factors
$$Y=Z\sum_{p\le P}\prod_{v\le p}(1+l_v)^{-1},\qquad
Y_-=Z_-\sum_{p\le P}\prod_{v<p}(1-l_v),$$
where $v$ also runs over primes. Indeed under the normalized signed geometric weight, the probability of a positive exponent at $p$ is $l_p/(1+l_p)$, independently at different primes. Multiplication by $\sqrt p$ cancels $l_p$. For a purely denominator remainder the probability is $l_p$. This proves the two identities for the weighted sums over every smooth rational remainder, including arbitrarily high exponents.

In particular the coefficient for all good edges after the unit exclusions is
$$\begin{aligned}
 C(R)={}&D_{E-2h}(R)+2^{-h/2}D_{E-2m}(2^hR)+A(m-1)D_{E-k_*-2}(R)\\
 &+K(R)\,[A(k_*-1)+2^{-B/2}Y+(B+1)2^{-(B-1)/2}Y_-].
\end{aligned} \tag{7}$$
For the preliminary estimate including every unit, $C(R)/b_0$ works with $b_0=2a_{E-2h}/(1+6a_{E-2h})$, provided $a_{E-2h}$ is the smallest of the three axis constants. This follows from the unit-inclusive estimate in Section 4 for each of the first three summands, and $b_0<1$ for the last. The verifier checks this ordering. In computations, outward-rounded axis and interior constants may be used throughout the argument.

## 6. The final density contradiction

All constants in this section are rational upper or lower witnesses as appropriate. For $s>0$ put $H_{\epsilon,s}=\min_{y\in Y}(1-\epsilon-T(y))/y^s$ where $Y=\{1\}\cup\{T_{2i}/T_{1i}\}_i$. This lower-bounds the same expression for every $0<\rho\le1$. Between switch points it has the form $a\rho^{-s}-b\rho^{-s-1}$ with $a>0$, $b\ge0$. Its derivative has the sign of $(1+s)b-sa\rho$, so an interior critical point can only be a maximum. Below the first switch the function decreases. We require $0<T_{2i}<T_{1i}$ and $T_1<1-\epsilon$. Use $H=H_{\epsilon,q/2-1}$ and $H'=H_{0,q/2-1-\sigma/2}$, rounding denominators upward in their evaluation. This uses the actual power of $\rho$.

The preliminary operator inequality applied to the two all-ones vectors gives $(1-T(\rho))\rho ab\le C(R)\sqrt{Sab}/b_0$. Since $F>(C(R)/H)^2$, rearranging gives
$$(\rho z)^\sigma>(b_0H'/H)^2.$$
The same preliminary comparison before bounding $T(\rho)$ also gives $\rho^{q-2}>(b_0(1-T_1)/H)^2$, since $z\le1$. The numerical certificate ensures $\rho>2^{-24}$. Write $n_0=(49/100)2^{E+j}<n$. Since $(n-a)(n-b)\ge0$, $(a+b)/(\rho ab)\le1/(n\rho z)+1/(n\rho)$. The certificate checks
$$n_0(b_0H'/H)^{2/\sigma}>1/(\epsilon-2^{24}/n_0).$$
Thus the excluded units cost less than $\epsilon\rho ab$ edges. The final operator bound gives
$$(1-T(\rho)-\epsilon)\rho ab\le C(R)\sqrt{Sab}.$$
It follows that $\sqrt F\le C(R)\rho^{q/2-1}z^{\sigma/2}/(1-T(\rho)-\epsilon)\le C(R)/H$. This contradicts strict maximal quality. We have proved $g>2^{-E-j}$. With $J=2^{E+j}$ the second part of (1) gives $g_{J/(J-1)}\ge1-[J/(J-1)](1-g)>0$. Positive uncovered length yields strict inequality for the maximum.

**Refining the layer budgets.** We use the positive part of the actual normalized correction as the edge weight in (3). It still integrates to at least the same right side, and its maximum is $c_0$. The following optional finite step uses the coupling between all three caps in (2). Divide $[0,c_0]$ into 64 slabs. For slab $j\ge6$ an eligible pair at baseline has $x+y\le c_b/(j c_0/64)$, where $x=(b+a)/(2n)$, $y=(b-a)/(2n)$. Cover this triangular domain by square cells of side $1/96$. At each coordinate cell enclose $G$ by its midpoint value plus or minus $c_b/(2\cdot96)$. The absolute derivative is bounded by $c_b$ since this even periodic function has odd derivative. Round the endpoints outward on a $2^{-28}$ mesh.

For coordinate cells indexed $i\ge k$, the lower heights and products are $(i+k)/96$ and $(i^2-(k+1)^2)/96^2$. If the first is positive it bounds the possible threshold by $c_b$ divided by that lower height. If the second is positive, divide the upper bound on $G(x)-G(y)$ by it to bound the possible threshold. A negative numerator is infeasible. Record the largest possible $(i+k+2)/96$ and $((i+1)^2-k^2)/96^2$ for every eligible slab. Multiply each by the upper end of its slab and take the minimum with $c_b,c_{ab}$ respectively. This supplies constants $b_j,d_j$ for $U=V_0=b_j n/t$, $S=d_j n^2/t$ throughout the slab. The first six slabs use (2) directly. The preceding argument applies with these refined budgets unchanged. The layer integrand on a slab is bounded by $\min(1,[\sqrt{d_j/t}\,C(b_j^2/(d_jt))/H]^{2/q})$, decreasing there since the positive Schur matrix entries increase in $R$. Left rectangles with a separate value 1 for the cell at zero prove (3)'s strict comparison. The grid aligns with all slab boundaries.

## 7. A larger sparse gap by smoothing both radii

Fix a target $x\ge1$. Choose $A$ uniform on $[1,1+w]$ and a dilation $s>1$ independently with $x(1+w)\sup s<2$. Since $g_x\ge g_{Ax}$, average (1) at radii $Ax,sAx$. Put $m=\mathbb E(s-1)$, $A_2=1+w+w^2/3$. The averaged quadratic main term per ordered pair, after multiplication by $n^2$, is $mA_2x^2$. The new periodicity-free function is $G(t)=\mathbb E[D(sAt)/s-D(At)]$ and $G'(t)=2\mathbb E[A(\{At\}-\{sAt\})]$ almost everywhere.

We use two elementary laws for $s$ supported below 2. In both, $\Pr(s\ge y)\le v/y$ for $y\ge1$. For uniform $s\in[a,b]$ take $v=a$ if $b<2a$, since $y(b-y)$ decreases for $y\ge a$. For the second law choose $S$ uniform on $[a,b]$ and, conditionally, take the minimum of $S$ and a variable with survival $1/y$ for $y\ge1$. Here $v=1$. At fixed $t>0$,
$$\frac{\mathbb E\lfloor st\rfloor-\lfloor t\rfloor}{t}
\le v\sum_{t<j\le2t}\frac1j\le v.$$
There are at most $\lfloor t\rfloor+1$ terms, each at most $1/(\lfloor t\rfloor+1)$. Applying the derivative quotient bound before averaging over $A$ proves the close-pair cap $(v-m)A_2 x^2$.

For far pairs of reduced speeds $a'<b'$, $b'>64n$. If $a'\ge n$ the product cap is at most $1/128$, since $\operatorname{osc}G\le(1+\mathbb E(1/s))/4\le1/2$. Otherwise $(b'-a')x/(2n)>63x/2$. The primitive $-\{y\}(1-\{y\})/2$ of $\{y\}-1/2$ has range of length $1/8$. Thus integrating this centered sawtooth against a nonnegative monotone density on an interval at frequency $t$ costs at most its maximum density divided by $8t$, by writing the density as a mixture of intervals. For the $A$ term its weighted density is $A/w$. For uniform $s$ the maximum is $V=1/(b-a)$. For the second law the density is $1/s^2$ on $[1,a]$ and $b/((b-a)s^2)$ on $[a,b]$ by differentiating its survival function. The sum of the two maxima is $V=1+b/((b-a)a^2)$. Conditioning on $A$ cancels the outer factor $A$ in the second error bound. Hence $G'(t)\le[(1+w)/w+V]/(4t)$. Integrating over the pair interval and using $b'>64n$ yields the far cap
$$f=\max\left(1/128,\ [(1+w)/w+V]/(2\cdot63\cdot64)\right).$$

At most $n^2/32$ ordered pairs are close. Since their cap is larger than $f$, and there are strictly fewer than $n^2$ ordered pairs, we obtain
$$g_x>\tfrac12\left(2\mathbb E(1-1/s)-[m+(v-m)/32]A_2x^2-31 f/32\right).$$
For the uniform law, $m=(a+b)/2-1$ and $\mathbb E(1/s)=\log(b/a)/(b-a)$. At $x=1$ use $(a,b,w)=(33/25,149/100,17/1000)$. For the second law, integrating the conditional survival gives $m=(b\log b-a\log a)/(b-a)-1$ and $2\mathbb E(1-1/s)=1-1/(ab)$. Use $(29/25,31/25,1/50)$ at $x=1.1842$. Exact logarithm intervals give $g_1>0.0629$ and $g_{1.1842}>0.000016$, respectively.

One more estimate captures where the base-radius window nearly averages a full period. For any number $u$ the integral of the centered sawtooth over an interval of length $u$ has absolute value at most $D(u)/2$. Drop the full periods and slide the remaining interval to its maximum or minimum, ending or starting at an integer. In the $A$ integral split the weight $A$ into $1+(A-1)$. The preceding exact rule handles the constant term, and the monotone remainder costs at most $1/(8t)$. Writing $y=wt$ gives the refined bound $G'(t)\le[D(y)+w(1+V)/4]/y$. Split on $a'\ge L n$, using $1/(128L)$ there. Otherwise at every $t$ in the pair interval we have $y\ge y_0=w(64-L)x/2$ and $b'/n\ge\max(64,2y/(wx)-L)$. Thus the other far cap is the supremum of
$$\frac{x[D(y)+w(1+V)/4]}{y\max(64,2y/(wx)-L)}.$$
Only $[y_0,y_0+1]$ is needed: translating later points back by whole periods preserves $D$ and decreases the denominator. The verifier splits this interval into 8192 cells. It bounds $D$ at the left endpoint plus the cell length using its unit Lipschitz bound, and takes the smaller of this and $1/4$. For the uncovered measure use uniform $(a,b,w,L)=(263/200,37/25,13/500,2)$, giving $g_1>0.0630289$. For the relative gap use the second law with $(23/20,247/200,1/40,5/2)$; at $x=1.19018$ the certified uncovered measure exceeds $0.000000986$. Both radius ranges are valid even at $n=2$.

## 8. Constants and matched comparisons

Take $E=109$, $j=8$, $P=1270$, $h=11$, $m=28$, $k_*=54$, $B=108$, $r=7/10$, $\sigma=1/11$, $q=40/11$, and $\epsilon=1/65$. Use the mixture $(k,l,v)=(60,61,90)$ and 2048 integration cells. The three separation exponents entering the packing estimates are 87, 53 and 53. The following numbers are outward-rounded integers. The unit in the first table is $10^{-6}$.

| Quantity | Certified interval or bound in millionths |
|---|---:|
| $A$, twice the baseline gap before deletion | $[151428,151429]$ |
| $c_0$ | $[607254,607255]$ |
| $c_b$ | $[1194599,1194600]$ |
| $c_{ab}$ | $[340578,340579]$ |
| Total $T_1$, total $T_2$ | $<980442$, $<32951$ |
| $H$, $H'$ | $>951664$, $>967049$ |
| Layer integral, available mass after deletion | **$<146588$, $>146684$** |

The upper pairs $(T_{1i},T_{2i})$ in millionths on the five prime bands are $(462101,26522)$, $(206839,4877)$, $(107982,1119)$, $(60239,282)$ and $(143282,153)$. Totals use the unrounded certificates. The primary ray estimate has $\lfloor1/a_{87}\rfloor=58$. The primary interior coefficient is below $320436/10^9$ and the coefficient of $K(R)$ in the last line of (7) is below $239970/10^9$. The verifier separately checks the exact powered cardinality inequality and the seed at tiny density.

R2 used 900 bits for separation. Here 109 suffice. The uncovered-measure exponent decreases by 795, so the certified measure lower bound increases by a factor of $2^{795}$.

The single-dilation certificates give the following exact numbers.

| $s$ | $A$ | True uniform supremum | $c_b$ | $c_{ab}$ |
|---|---:|---:|---:|---:|
| $4/3$ | $1/6$ | 1 | $3/2$ | $5/12$ |
| $5/4$ | $3/20$ | 1 | $8/5$ | $11/25$ |
| $7/5$ | $6/35$ | 1 | $12/7$ | $102/245$ |
| $8/5$ | $3/20$ | 1 | $7/4$ | $2/5$ |
| $3/2$ | $1/6$ | 1 | $4/3$ | $7/18$ |
| $5/3$ | $2/15$ | 1 | $8/5$ | $28/75$ |

| Result | Guaranteed uncovered measure | Universal relative gap $2n\,\mathrm{ML}-1$ | Sparse relative gap |
|---|---|---|---|
| Hu–Jing printed parameter recipe | Existence | Its chosen constant is $<2^{4-2^{43}}$ | $5/192$ |
| R1 | $>2^{-43,600,000,011}$ | $>1/(2^{43,600,000,011}-1)$ | $>0.14010$ |
| R2 | $>2^{-912}$ | $>1/(2^{912}-1)$ | $>0.15029$ |
| R3 | $>2^{-117}$ | $>1/(2^{117}-1)$ | $>0.19018$ |

The printed-recipe entry bounds that recipe from above. Its displayed $C=64$, $\varepsilon=1/64$, $\eta\le1$ give $f'\le2^{-29}$ and $C'\ge512/f'\ge2^{38}$. Then $X=\lceil e^{8C'}\rceil$, $N_0\ge(8C'2^{\pi(X)})^2$ and $\kappa(C')\le1/(C'N_0^2)$ imply a constant at most $2^{-4\pi(X)}$. The finite Euler product through $X$ dominates $H_X$, and its $j$-th prime factor is at most $(j+1)/j$. Thus $\pi(X)+1\ge H_X\ge\log(X+1)>8C'$. The subsequent choices only decrease the constant. The circle and valuation-graph approach originates in [Hu and Jing](https://arxiv.org/abs/2610.23790). The source is also included in this track.

These are matched exact sufficient-condition tests at $E=109$, $j=8$. All rows use the same graph exponents unless stated. A passing row has the layer upper bound below its available lower bound and also passes the cardinality check. Both numeric columns are in millionths.

| Method | Layer upper | Available lower |
|---|---:|---:|
| Full proof | **146588** | **146684** |
| Single dilation $3/2$ | 211773 | 158854 |
| Weights $3/16,13/16$ at $5/4,3/2$ | 180320 | 157316 |
| Global pair caps without slab refinement | 149631 | 146684 |
| Older prime and Selberg error estimates | 152846 | 146684 |
| Unordered smooth prefix with a worst-case next prime | 607255 | 146684 |
| Pool the five prime bands before taking the minimum | 527318 | 146684 |
| Increase the prime cutoff to 2048 | 482929 | 146684 |
| Fix $p=2$ with the one-prime Hölder certificate | 400623 | 146684 |
| Fix $p=3$ | 318008 | 146684 |
| Fix $p=5$ | 261769 | 146684 |
| Fix $p=37$ | 181911 | 146684 |
| Fix $p=67$ | 172644 | 146684 |
| Fix $p=127$ | 165560 | 146684 |

For the unordered-prefix comparator stop at product at most $2^B$ in either factor order. The selected product exceeds $2^B/P$. Grouping its two dyadic coordinate indices gives $i+j'\ge B-\lceil\log_2 P\rceil-2$ with the same within-star height bound as step 3. Sum over all signed remainders for a coefficient $ZA(B-\lceil\log_2 P\rceil-2)$. The older rough comparator uses $1.107$ in the prime range and $z=2^{e-7}$ with sieve error $z^2$ above it. For this error $|w_d|\le1$: for squarefree $d$ the exact weight formula has the coprimality restriction $(s,d)=1$, and $G_z$ contains all the $st$ with $t\mid d$. Their sum over $t$ supplies $d/\phi(d)$. At $r=7/10$, changing to $\sigma=1/10$, $q=11/3$ at the final cutoff raises the computed relative-tail upper certificate to $1100178$ millionths; it no longer meets the positivity condition. The sparse branch separately compares the unsmoothed R2 value, the two smoothed radii at $0.1842$, and the refined sawtooth bound at $0.19018$.

The original 575-bit global small-prime allowance is absent from the construction. Its replacement spends 22 bits of within-star separation on the first class, attenuates the second class by $2^{-11/2}$ and charges the others through (7). These contributions interact, so subtracting successive layer bounds would not give independent savings in the final exponent.

## 9. Direct one-prime tests and the cut alternative

These optional one-prime bounds assume both inequalities (4) at the prime tested, as obtained if that prime is available for fixing in the maximum. The proof of the final result uses (6) at the small primes. For any finite joint law on integer levels, the exact optimum shared cost is
$$\min_k\mathbb E\psi_k=\sum_m\big[C_m+\min(D_m^+,D_m^-)\big].$$
Here $C_m$ is the probability of crossing the cut at $m$ and $D_m^\pm$ the probabilities of both endpoints on the respective sides. A median of the two **edge** marginals averaged together chooses the cheaper side simultaneously at every cut. This follows either from monotonicity of the two tail costs or from the absolute-value formula for $\psi_k$.

A plain positive tilt of the cell majorant fails. Put half of each vertex distribution at 0 and half at $L$. Even optimizing $k$, the two diagonal cells alone contribute at least $2\cdot4^{-r}e^{\eta L/2}$ to the tilted kernel sum. The free rectangle inequalities in (4) are necessary for transferring any uniform positive-tilt bound to feasible edge laws.

Here is a direct uniform estimate using both inequalities. Take a vertex median for this bound, let $u_m$ be the average vertex mass on the outer side, and write $c=2(1-2^{1-2r})$. The opposite rectangles give $C_m\ge1-u_m^{2r}-(1-u_m)^{2r}\ge c u_m$ by concavity on $[0,1/2]$. Thus the outer double mass is at most $(C_m/c)^{2r}$. To control the crossings themselves, separate the kernel at the cut. In one direction it is
$$\lambda\left(\sum_{i\ge m}\lambda^{i-m}\alpha_i^r\right)
\left(\sum_{j<m}\lambda^{m-1-j}\beta_j^r\right),$$
and add the reversed direction. With $a_s^{-1}=1+1/(2s)-r$, Hölder and convolution give
$$\|C\|_s\le U_s=2\lambda(1-\lambda^{a_s})^{-2/a_s},\qquad
\min_k\mathbb E\psi_k\le U_1+(U_{2r}/c)^{2r}.$$
For completeness, the convolution bound $\|f*g\|_v\le\|f\|_p\|g\|_q$ with $1+1/v=1/p+1/q$ follows by factoring each summand as $(f_i^pg_{j-i}^q)^{1/v}f_i^{1-p/v}g_{j-i}^{1-q/v}$, applying Hölder and summing over $j$. Here $v=2s$ and $\|\alpha^r\|_{1/r}=1$. This gives a direct tail-by-tail certificate without assuming independence. Its outward bounds at $p=2,3,5,37,67,127$ for the final $r,q$ are respectively $90.325,39.350,19.611,4.149,3.011,2.202$ valuation steps. They are too expensive for the final theorem.

A true positive tilt for the feasible laws can also be proved directly. For the upper tail at distance $h$ from this median let $u_h$ be average vertex mass and use the same argument for the lower tail. We have $u_L\le2\lambda/[c(1-\lambda)^2 L]$ since $\sum C_m=\mathbb E|I-J|$ and shifted-diagonal Cauchy–Schwarz bounds the latter by $2\sum_{j\ge1}j\lambda^j$. For $h>b$, free rectangles and the two separated half-line kernel sums give
$$r u_h\le u_b^{2r}+C_\lambda\lambda^{h-b},\qquad C_\lambda=(1-\lambda^{1/(1-r)})^{-2(1-r)}.$$
Indeed an endpoint in the outer tail has probability at least $r$ times its vertex mass by applying (4) to the complement. If its partner is in the inner tail, their edge lies in the same inner rectangle. Otherwise the two cut sums factor at separation $h-b$. Average the two endpoint bounds. Choose $L$ with $u_L\le2^{-32}$ by the displayed uniform bound and $(C_\lambda/r)\lambda^{L/6}\le1/4$. For $r\ge2/3$, induction gives $u_{jL}\le2^{-j}$. For $j>32$ apply the recursion at $b=L\lceil4j/5\rceil$, using $j-\lceil4j/5\rceil\ge j/6$ and $2r\lceil4j/5\rceil\ge16j/15$. Each term after division by $r$ is at most $2^{-j-1}$. Marginal upper bounds from (4) now give $\Pr(\psi_k\ge2jL)\le4\,2^{-rj}$, hence $\mathbb E\,2^{r\psi_k/(4L)}<\infty$ with a uniform geometric-series bound. This direct tilt has a large localization length. The negative factor $(N_1N_2)^{-1/2}$ in the star calculation used for the theorem has no such length cost.

For the optional hybrid test fix a small prime to one pair of exact levels before maximal selection. Using the three-factor Hölder argument on all cells gives norm certificate $m_p\le[(1+\lambda^{w_0/2})/(1-\lambda^{w_0/2})]^{2/w_0}$. Some level pair loses at most a factor $m_p^q$ in $F$, by summing the cell bounds. The initial layer scale therefore multiplies by $m_p^{q/2}$, and that prime is removed from the smooth Euler products. The corresponding exact layer comparisons appear with the ablations. The strongest certificate here uses the small primes directly in (6). None of these comparisons asserts an optimum over all possible cell norms, mixtures or proof strategies.

## 10. Verification and Lean blueprint

Run from the track directory:

    python3 -B verify_r3.py
    python3 -B stress_test_r3.py

The proof certificate has no third-party imports or floating-point decisions. Rational powers are enclosed on a $2^{-112}$ grid by an integer nth root. For logarithms reduce to $[1,2]$, sum 18 terms of $2\sum_{j\ge0}u^{2j+1}/(2j+1)$ with $u=(x-1)/(x+1)$, add the explicit geometric remainder and four grid units per term for the intermediate roundings. The layer kernel uses a shorter upper series with its positive geometric remainder. An ablation that fails a chosen sufficient inequality does not refute the theorem at that exponent.

The proposed Lean modules are:

1. Circle multiplicity, endpoint coloring, dilation, Fourier size bound and the exact arithmetic-progression pair formula.
2. Finite rational dilation mixtures, the knot extrema and the rational interval certificate for each threshold slab.
3. Finite maximal graph states, the two subset inequalities, the scalar atom recursion and the finite prime-block tail certificates.
4. Factorial step functions and explicit floor sums, divisor inversion, the Selberg quadratic form and the elementary weight bound.
5. The divisor stripping injections, anchored rectangle mixtures and bipartite weighted Schur inequality.
6. Small-prime signed factor lists, greedy prefix stopping, within-star injectivity and the two finite Euler products. The geometric series extend finite support by monotonicity.
7. Assembly by averaging over thresholds, the exceptional unit estimate and the final rational contradiction. The sparse continuous averages use only polynomial primitives, logarithms, and interval integration.

The deterministic stress run includes 624 exact circle sweeps, 3500 rational pair and slab checks, 70 exhaustive maximal-graph searches, 1100 signed star partitions, 1200 divisor-packing trials, 63 Selberg quadratic forms, 1200 median identities, 500 density-switch models, 300 Schur graphs and 174 nonzero large-prime square models. All numeric witnesses can be checked using integer inequalities independently of Python's execution. The stress tests check concrete instances and deliberately include duplicate rough units across the whole graph. A Lean implementation and independent referee verification remain separate work.
