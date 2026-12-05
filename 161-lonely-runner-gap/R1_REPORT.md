# Track 161 · An explicit universal lonely-runner gap

Let $\|x\|$ be distance to the nearest integer, let $\mathrm{ML}(V)=\max_t\min_{v\in V}\|vt\|$, and let $g(V)$ be the fraction of times in one period when every distance exceeds $1/(2n)$.

Put $E=43\,600\,000\,000$, $M=2^E$, and $J=2048M$. For every set of $n\ge2$ distinct positive integer speeds the following strict inequalities hold.

$$
\boxed{\quad g(V)>1/J,\qquad \mathrm{ML}(V)>\frac{1+1/(J-1)}{2n}.\quad}
$$

Under the particular sparse-pair hypothesis used in Section 8 of Hu–Jing, namely at most $n^2/64$ **unordered** pairs with height at most $64n$, we also prove

$$
g(V)\ge\frac{390473}{7096320},\qquad
\mu\{t:\min_v\|vt\|>1.14/(2n)\}\ge\frac{20359}{591360000}>0.
$$

At radius $1/(2n)$, the lengths of the times forbidden by individual speeds add up to exactly one period. Whenever some of those times overlap, an equal amount of time is left free. The proof bounds this overlap in two ways, depending on how many speeds share simple ratios.

The second conclusion gives the relative gap **0.14** on the sparse branch. The universal constant is much smaller. Sections 1–8 below contain the proof, including the arithmetic estimates behind the universal constant. Section 9 gives the comparison, limits and tests. No quantitative GCD theorem or small-$n$ lonely-runner result is assumed.

## 1. The geometric quantities

Work modulo one with normalized length. At radius $0<d<1/2$, use the closed arcs centered at $j/v$, of half-length $d/v$, for $0\le j<v$. Write $N$ for their multiplicity, $g_x$ for the uncovered length at $d=x/(2n)$, and $w=\int(N-1)_+$. Thus $g=g_1$ and $w=x-1+g_x$, since $\int N=x$. Removing every arc except the longest at each center preserves the union. At baseline the sum of removed lengths is

$$
R=\frac1n\sum_{v\in V}p_v,\qquad
p_v=\operatorname{dens}\bigcup_{u\in V,\ u<v} H(u,v)\mathbb Z,\qquad H(u,v)=\max(u,v)/\gcd(u,v).
$$

Indeed $j/v$ is also a center for $u<v$ exactly when $v/\gcd(u,v)\mid j$. Those divisors divide $v$, so one period of length $v$ computes the density. A removed arc has length $1/(nv)$ at baseline. Thus $R\le g$. At general radius its removed length is $xR$. In particular, if $p_v<1/L$, its height to every smaller speed exceeds $L$.

Let $Q_x$ be the sum of intersection lengths **over ordered distinct speeds and unequal centers**. The full ordered-pair moment is $P_x=\int N(N-1)$. Equal centers contribute $2d/H(u,v)$ per speed pair. Thus $P_x-Q_x$ is linear in $x$.

For coprime reduced speeds $a<b=h$, let $F(s)$ be the intersection length of real intervals of half-lengths $d/a,d/b$ whose centers are $s$ apart. It is even and decreases on the positive half-line. The unequal-center pair contribution is $q_d=2\sum_{j\ge1}F(j/(ab))$. Indeed the differences of lifted centers are $j/(ab)$, with one pair of lifts per simultaneous integer translation, by coprimality. Each speed's arcs have disjoint interiors. Reduction by the common gcd preserves lengths of intersections by the measure-preserving map $t\mapsto\gcd(u,v)t$ and preserves the equal-center length. Since $ab\int_{\mathbb R}F=4d^2$ by integration of the two interval indicators, rectangular upper and lower sums give

$$
\max(0,4d^2-4d/h)\le q_d\le4d^2. \tag{1}
$$

An exact check uses $B(s)=\lfloor s\rfloor s-\lfloor s\rfloor(\lfloor s\rfloor+1)/2$. The trapezoid for $F$ gives $q_d=2[B((b+a)d)-B((b-a)d)]/(ab)$, by summing the differences of the positive parts $((b+a)d-j)_+-((b-a)d-j)_+$.


There is a useful two-radius refinement for pairs with a large reduced numerator as well as a large denominator. Write $D_2(t)=\{t\}(1-\{t\})$. Substituting $2B(t)=t^2-t+D_2(t)$ into the exact formula yields

$$
 q_d=4d^2-2d/b+\frac{D_2((a+b)d)-D_2((b-a)d)}{ab}.
$$

Thus the error after subtracting the quadratic and linear terms is at most $1/(4ab)$. In $q_{sd}/s-q_d$ the linear terms cancel, leaving an error at most $(1+1/s)/(4ab)$ from $4(s-1)d^2$. This gives a stronger computable version of the dilation estimate for specified speed sets.

One gets the same full pair intersection by Fourier averaging. The nonconstant Fourier coefficient of the centered interval at frequency $k$ is $\sin(2\pi kd)/(\pi k)$ by integration. For coprime speeds $a,b$, the common nonzero frequencies are the multiples of $ab$. Multiplying Fourier coefficients and summing gives $4d^2+2\sum_{k\ge1}\sin(2\pi kad)\sin(2\pi kbd)/(\pi^2abk^2)$ for the full intersection. This passage can use the Fejér kernels $m^{-1}|\sum_{j=0}^{m-1}e^{2\pi ijt}|^2$. Each has integral one, is nonnegative, and is bounded by $1/(m\sin^2(\pi\eta))$ when $\eta\le\|t\|\le1/2$, by the geometric series. Convolution therefore converges to the indicator off its finitely many endpoints and stays between zero and one. Integration against the other indicator and absolute convergence of the common-frequency sum justify the formula. The elementary fractional-part expression above evaluates the pair error exactly without a frequency cutoff.

## 2. Dilation and the sparse branch

Here is the geometric argument in full. For finitely many real intervals, one can color them with $k$ colors so exactly $\min(N,k)$ colors occur off the endpoints. Process left endpoints in order. If fewer than $k$ intervals are active, use an unused color. Otherwise copy the color of the active interval with the $k$-th largest right endpoint. The active intervals with the largest $\min(N,k)$ right endpoints always have distinct colors. An insertion either leaves that list intact or replaces its last entry with the same color. Departures remove the shortest remaining right endpoints first. Resolve ties by the same ordering throughout. Endpoints have measure zero.

For fixed half-lengths and centers multiplied by $t>0$, each color's union length is nondecreasing. Away from the finitely many endpoint crossings, each component has left and right extremities furnished by two intervals with centers $tc_i,tc_j$, respectively. Both endpoints of the first are at most the corresponding endpoints of the second, so $c_i\le c_j$. The component length has derivative $c_j-c_i\ge0$, and lengths vary continuously. For each coloring the sum of its union lengths is at most $\int\min(N,k)$. The coloring just constructed attains equality. Taking the maximum over colorings, then subtracting from the constant total length, shows $\int(N-k)_+$ is nonincreasing under expansion of centers. Rescaling space now gives that $s^{-1}\int(N_s-k)_+$ is nondecreasing when half-lengths are multiplied by $s$ at fixed centers. For the circle, take lifts over $2L+1$ consecutive periods, apply the real result and divide by $2L+1$. Only bounded-length end strips differ from the periodic integrand, and multiplicity is bounded by the finite number of original arcs, since each arc is shorter than one. The error tends to zero.

Use $N(N-1)-2(N-1)_+=2\sum_{k=2}^{n-1}(N-k)_+$. For $0<x<y<n$, $s=y/x$, the preceding result and cancellation of the linear equal-center moment give

$$
Q_y\ge sQ_x+2(w_y-sw_x),\qquad
g_x\ge1-x/y-\tfrac12[(x/y)Q_y-Q_x]. \tag{2}
$$

The second line uses $w_x=x-1+g_x$ and $g_y\ge0$. Also the $k=1$ inequality gives $1-g_y\le (y/x)(1-g_x)$. This last inequality retains strictness in the final universal bound.

Write $b_n=1-1/n$. In the sparse branch (1) gives $Q_y\le y^2 b_n$ and $Q_x\ge(x^2-x/32)(b_n-1/32)$ for the radii below. In (2) the coefficient of $b_n$ in the resulting lower bound is negative. Replacing it by one yields

$$
g_x\ge 1-x/y-xy/2+\tfrac12(x^2-x/32)(31/32). \tag{3}
$$

The optimal choice in this expression is $y=\sqrt2$, independent of $x$. The rational choice $y=99/70$ gives the two displayed fractions in the opening statement at $x=1$ and $57/50$. It satisfies $y<n$ even when $n=2$.

For the universal argument define the weighted close-pair count

$$
A(V)=n^{-2}\sum_{u\ne v}\min(1,2n/H(u,v)).
$$

At baseline (1) gives $Q_1\ge b_n-A(V)$. Use $y=7/5$ in (2), and $Q_y\le y^2 b_n$, to get $g\ge3/35-A(V)/2$. If $A(V)<171/1000$, then $g>3/14000>1/J$. It remains to prove $R>1/J$ in the other case.

## 3. Obtaining one dense graph at the right height

Suppose $A(V)\ge171/1000$ and $R\le1/J$. Delete the speeds with $p_v\ge1/M$. There are at most $nMR\le n/2048$. The surviving set $W$ has pairwise heights greater than $M$. Removing incident ordered pairs costs at most $1/1024$ in the weighted count, keeping the denominator $n^2$.

Use $\sigma=1/1024$, $q=4(1+\sigma)=1025/256$, $r=3/4$. For $0<t\le1$, let $L(t)$ count ordered distinct pairs in $W$ with $H\le2n/t$, divided by $n^2$. Its integral is the surviving weighted count, by integrating the indicator for each pair. The maximum $f=\max_{0<t\le1}t^2 L(t)^q$ is attained at a threshold endpoint. Since $L(t)\le\min(1,f^{1/q}t^{-2/q})$, splitting the integral at $t=\sqrt f$ gives

$$
171/1000-1/1024\ \le\int_0^1L(t)dt\le (q f^{1/q}-2\sqrt f)/(q-2).
$$

The upper envelope increases with $f$. At $f=2^{-14}$ it is strictly below the left side, as checked by raising the positive rational comparison to power 1025. Fix a maximizing $t$, put $T=2n/t$, and take two copies of $V$ with the counted pairs as edges of density $\rho_0=L(t)$. All incident vertices are in $W$. Then

$$
\rho_0^q n^2/(2T^2)=f/8>2^{-17}. \tag{4}
$$

For $n<2^{80000}$ one needs none of the extraction below. Since $A(V)\ge171/1000$, at least one pair has $H\le12n$, since larger heights would put every summand below $1/6$. That pair contributes $R\ge1/(12n^2)>1/J$. We assume $n\ge2^{80000}$ henceforth.

## 4. Explicit one-coordinate bounds

For $0<\lambda<1$ write $m(\lambda)$ for the supremum of
$\sum_{ij}\lambda^{|i-j|}(\alpha_i\beta_j)^r$ over two finitely supported probability vectors on the integers. The kernel is positive semidefinite by the Gram identity
$\lambda^{|i-j|}=(1-\lambda^2)\sum_{k\le\min(i,j)}\lambda^{i-k}\lambda^{j-k}$. Cauchy–Schwarz therefore reduces the supremum to identical vectors. A first bound is
$m\le\sqrt{(1+\lambda^2)/(1-\lambda^2)}$ follows by applying Hölder with exponents $4,4,2$ to the factors $(\lambda^{2|i-j|}\alpha_i)^{1/4},(\lambda^{2|i-j|}\beta_j)^{1/4},(\alpha_i\beta_j)^{1/2}$, summed over both indices.

Here is a sharper bound for the many larger primes. If the identical-vector sum is at least one, its largest atom is at least $a_0=((1-\lambda)/(1+\lambda))^2$. Indeed Cauchy–Schwarz on each shifted diagonal bounds the sum by $(1+\lambda)/(1-\lambda)\sum_i\alpha_i^{3/2}$, and the last sum is at most the square root of the largest atom. Let $a\ge a_0$ be this atom and $h=(2\lambda^4/(1-\lambda^4))^{1/4}$. Hölder bounds the off-diagonal row at this atom by $h a^r(1-a)^r$. The remaining square contributes at most $m(1-a)^{3/2}$. Define

$$
b(h)=\max_{0\le a\le1}\{a^{3/2}+(1-a)^{3/2}+2h[a(1-a)]^{3/4}\}=
\begin{cases}(1-h^2)/\sqrt{1-2h^2}&h\le1/2,\\ (1+h)/\sqrt2&h\ge1/2.\end{cases}
$$

For the equality set $z=\sqrt{a(1-a)}\in[0,1/2]$. The expression becomes $(1-z)\sqrt{1+2z}+2hz^{3/2}$ with derivative $3\sqrt z(h-\sqrt{z/(1+2z)})$. This gives the stated maximum. Consequently the identical-vector sum is bounded by $b(h)+(m-1)(1-a_0)^{3/2}$. Taking a maximizing sequence proves

$$
 m\le1+\frac{b(h)-1}{1-(1-a_0)^{3/2}}. \tag{5}
$$

If $m=1$ it holds directly. For $h\le1/2$, $b(h)-1\le h^4/[2(1-2h^2)]$ by squaring and rationalizing.

Put $P=2^{32}$. The following finite numerical bound includes one additional copy of the factor for 2, used for the real size coordinate.

$$
m(2^{-1/q})\prod_{p\le P}m(p^{-1/q})<5900, \qquad(p\text{ prime}). \tag{6}
$$

Here are reproducible details for (6). For $p\le8192$ use the smaller of the Hölder bound and (5). For $p\le2^j$, $1\le j\le32$, bound $\lambda^4\le(1+j/1400)/p$ using $(1+j/1400)^{1025}>2^j$. Taking square or fourth roots rounded up on the grid $2^{-52}$ gives a product below 2000 over these primes and the extra factor for 2. For each dyadic interval $(2^j,2^{j+1}]$, $13\le j<32$, use four equal subintervals $(l,u]$. Set $v=1+(j+1)/1400$, $s=(v/l)^{1/4}$, $a_0=((1-s)/(1+s))^2$, $h^4=2s^4/(1-s^4)$. Here $h<1/2$. Equation (5) and $\log(1+t)\le t$ bound the contribution to the logarithm by

$$
\frac{v[\pi(u)-\pi(l)]}{l(1-s^4)(1-2h^2)(1-(1-a_0)^{3/2})}.
$$

Cumulative upper bounds in thousandths through exponents $16,20,24,28,32$ are respectively $278,546,755,929,1079$. Thus $2000\exp(1079/1000)<5900$, as one can check by replacing $e^x$ by $(1-x/1024)^{-1024}$. The companion verifier gives all loops and outward rounding. Its prime counts start with $C(v)=v-1$ on distinct positive quotients $v=\lfloor N/i\rfloor$, and sieve each prime $p\le\sqrt N$ by subtracting $C(\lfloor v/p\rfloor)-C(p-1)$ in descending order for $v\ge p^2$. The subtraction counts integers whose least prime factor is $p$, omitting $p$ itself. Quotients needed by the update are again in the table. The test $C(p)>C(p-1)$ detects primes at that stage. This proves the integer algorithm used in the certificate.

## 5. Restricting coordinates of the graph

Give each vertex its prime-exponent coordinates and its real size coordinate $j(v)=\lfloor\log_2 v\rfloor$, the latter with base 2. On each edge,

$$
 2^{|j(u)-j(v)|}\prod_p p^{|\nu_p(u)-\nu_p(v)|}\le 2T^2.
$$

Indeed the prime product is $uv/\gcd(u,v)^2$. Multiplying by $\max(u/v,v/u)$ gives $H^2$, and the dyadic factor is at most twice this real ratio. Start with budget $S=2T^2$. Restricting both sides to levels $i,j$ of a coordinate of base $p$ divides $S$ by $p^{|i-j|}$. The product over just the unprocessed coordinates on every remaining edge is at most the new budget.

At any stage let $a,b$ be the two vertex counts, $\rho$ the edge density, $z=ab/n^2$, and
$$
F=\rho^q ab z^\sigma/S.
$$
For a coordinate let $\alpha_i,\beta_j$ be the relative vertex counts and $\mu_{ij}$ the relative edge counts. Direct substitution gives, on each nonempty slice,
$$
 F_{ij}/F=\big[\mu_{ij}/((\alpha_i\beta_j)^r\lambda^{|i-j|})\big]^q,\qquad \lambda=p^{-1/q}. \tag{7}
$$
Here $qr=q-1-\sigma$. Since $\sum\mu=1$, some slice costs at most $m(\lambda)^q$ in the sense $F_{ij}\ge F/m(\lambda)^q$. Process the size coordinate and all primes through $P$ this way. Now maximize $F$ over all further sequences of restrictions at the remaining primes, including the empty sequence. Only primes occurring among the finitely many original speeds need to be considered, and each occurs at most once in a sequence. By (4) and (6) the maximizing node satisfies
$$
 F>F_*:=2^{-17}5900^{-q}>2^{-68}. \tag{8}
$$
At every remaining prime maximality gives $\mu_{ij}\le\lambda^{|i-j|}(\alpha_i\beta_j)^r$.

We show that at least $39/40$ of the edges are simultaneously concentrated at all these primes. For a fixed $p>P$, $\lambda<1/250$. The total off-diagonal mass is at most $2\lambda/(1-\lambda)$ by Cauchy–Schwarz on the shifted diagonals, since $\sum\alpha_i^{2r},\sum\beta_i^{2r}\le1$. On the diagonal, the mass is at most $(\max_i\alpha_i\beta_i)^{1/4}\sum_i\sqrt{\alpha_i\beta_i}$. Thus there is a common index $k$ with $\alpha_k\beta_k\ge(247/249)^4>29/30$. Write $d_1=1-\alpha_k,d_2=1-\beta_k$, $t=(d_1+d_2)/2\le1/30$.

The central cell has mass at most $(1-t)^{3/2}\le1-t$. The two arms away from the central cell have total mass at most $2(2/(1-\lambda^4))^{1/4}\lambda t^{3/4}$ by Hölder and concavity. The square outside both arms has mass at most $(1+\lambda)(1-\lambda)^{-1}(d_1d_2)^{3/4}\le(251/249)t^{3/2}$, again by shifted Cauchy–Schwarz. Adding these bounds gives $t\le(3\lambda)^4$. Indeed when $t>0$, divide by $t^{3/4}$ and use $2(2/(1-250^{-4}))^{1/4} /[1-(251/249)/\sqrt{30}]<3$. The discarded square therefore has mass at most $(251/249)3^6\lambda^6<737p^{-6/q}$. Summing even over all integers beyond $P$, the integral bound gives a total discarded fraction at most
$$
 737\,P^{1-6/q}/(6/q-1)<1/40.
$$
For the last rational-power comparison use $6/q-1>255/512$. On each good edge, at every remaining prime at least one endpoint has the chosen valuation $k_p$. No restriction on the other endpoint's valuation is required.

Strip from the two sides the fixed prime powers, separately by side. Each is a common scaling on that side, so it preserves within-side heights. Each side now lies in a fixed real interval $[A,2A]$, with its own $A>0$, because its size coordinate was fixed. Set $N_*=\prod p^{k_p}$ over the remaining primes, and write each stripped speed as $N_* c/d$ in lowest terms relative to $N_*$. Write its complexity as $v^*=cd$. Both $c,d$ are free of primes through $P$. On every good edge,
$$
 u^*v^*=\prod_{p\text{ remaining}}p^{|\nu_p(u)-\nu_p(v)|}\le S. \tag{9}
$$
Indeed one exponent equals $k_p$, so the distances of the two exponents from $k_p$ add to their mutual distance. The stripped speed and original speed in a given side have the same residual valuations.

On one side, vertices with $v^*\le L$ have $c\le\sqrt{2AL/N_*}$ and $d\le\sqrt{N_*L/A}$, so their coordinate rectangle has area at most $\sqrt2 L$. The representation is injective, hence their count is at most $\sqrt2 L$. In particular, discard vertices with $u^*\le\rho a/(4\sqrt2)$ on the first side, and with $v^*\le\rho b/(4\sqrt2)$ on the other. Together they remove at most $\rho ab/2$ edges. A good edge remains and (9) implies $S>\rho^2 ab/32$. Thus
$$
 F<32\rho^{q-2}z^\sigma,\quad
 \rho>2^{-73},\quad z>2^{-73\cdot1024}.
$$
We used (8), $q-2>1$, $z,\rho\le1$. In particular $a,b\ge zn$ and $\rho\min(a,b)>2048$, using $n\ge2^{80000}$. This step replaces a separate external cardinality estimate.

## 6. A sieve and a packing bound for rough fractions

We need the following numerical packing statement. Put $D=21\,000\,000\,000$, $K=2^{39}$, $Y=M/K$. Consider any family of distinct fractions times a common rational factor, represented by $c\le A,d\le B$ with positive integer coordinates free of primes through $P$. If every pair has reduced height greater than $M$ and the family has at least two members, its cardinality is **less than $AB/D$**. Here and below a rational ratio has height the maximum of its numerator and denominator in lowest terms. This agrees with the speed-pair definition.

We give all estimates for the packing statement. For $z\ge2$ an integer and $X\ge1$, the count of integers $m\le X$ with no prime factor through $z$ is at most
$$
 X/H_z+z^2,\qquad H_z=\sum_{k=1}^z1/k. \tag{10}
$$
Let $\mu(r)$ be zero on integers with a squared prime factor and $(-1)^k$ on products of $k$ distinct primes. Write $\phi(r)$ for the number of reduced residues. Set $G=\sum_{r\le z}\mu(r)^2/\phi(r)$ and $y_r=\mu(r)/(G\phi(r))$. Take $w_d=d\sum_{d\mid r,\ r\le z}\mu(r/d)y_r$. Finite divisor inversion gives $\sum_{d:r\mid d}w_d/d=y_r$, and $w_1=1$. Inversion follows by expanding $\sum_{h\mid m}\mu(h)=\mathbf1_{m=1}$. For squarefree $d$,
$$
 |w_d|=\frac{d}{\phi(d)G}\sum_{s\le z/d,(s,d)=1}\frac{\mu(s)^2}{\phi(s)}\le1.
$$
Indeed $G$ contains all products $st$ with such squarefree $s$ and $t\mid d$, and $\sum_{t\mid d}1/\phi(t)=d/\phi(d)$. For other $d$, $w_d=0$. These formulas follow by multiplying the contributions of distinct primes (reduced residue classes multiply by the Chinese remainder bijection). The indicator of roughness is at most $(\sum_{d\mid m,d\le z}w_d)^2$. Summing gives a main term $X\sum_{d,e} w_dw_e/\operatorname{lcm}(d,e)=X\sum_r\phi(r)y_r^2=X/G$ and a floor error at most $z^2$. The main-term identity uses $\sum_{r\mid h}\phi(r)=h$, obtained by classifying fractions $j/h$ by their reduced denominator. Finally $G\ge H_z$ because all integers with the same squarefree prime support $r$ have reciprocal sum $\prod_{p\mid r}1/(p-1)=1/\phi(r)$. This proves (10).

For use near the lower end of the sieve range, we establish two prime estimates. Let $\theta(x)=\sum_{p\le x}\log p$, $\psi(x)=\sum_{p^k\le x,k\ge1}\log p$, and $T(x)=\log(\lfloor x\rfloor!)$. Then
$$
 \theta(x)\le1.107x\ (x\ge P),\qquad 1+\pi(x)\le (10/9)x/\log x\ (x\ge2^{1000000}). \tag{11}
$$
To prove the first, set $B(x)=T(x)-T(x/2)-T(x/3)-T(x/5)+T(x/30)$. For each prime power the coefficient of $\log p$ is $b(t)=\lfloor t\rfloor-\lfloor t/2\rfloor-\lfloor t/3\rfloor-\lfloor t/5\rfloor+\lfloor t/30\rfloor$, with $t=x/p^k$, by counting multiples in a factorial. This is periodic modulo 30 and takes only 0 and 1, with value 1 for $1\le t<6$, by checking the 30 integer residues. Thus $\psi(x)-\psi(x/6)\le B(x)$. Integral comparison with $\log t$ gives $|T(x)-(x\log x-x)|\le1+2\log(x+1)$, including $0<x<1$. Consequently
$$
 B(x)\le A_0x+5+10\log(x+1),\qquad A_0=\log(2^{15}3^{10}5^6/30)/30<0.922.
$$
Sum on the scales $x/6^j\ge1$. Summing the main geometric series and at most $1+\log x$ errors gives $\psi(x)\le(6/5)A_0 x+20(1+\log x)^2$ for $x\ge2$. The error divided by $x$ decreases for $x>e$. At $P$ it is at most $20\cdot33^2/P$. This gives the first assertion. For the second, primes above $x^{999/1000}$ each contribute at least $(999/1000)\log x$ to $\theta(x)$. The other primes and the extra 1 contribute at most $2\log(x)/x^{1/1000}$ to $(1+\pi(x))\log(x)/x$. This decreases above the stated lower limit, at which it is below $2\cdot10^6/2^{1000}$. Substitution gives (11).

We also need the reciprocal sum of $P$-rough integers less than $K$. Since $K<P^2$, each is 1 or prime. The counts $\pi(P)=203280221$ and $\pi(P/4)=54400028$ from the integer sieve in Section 4 show $\theta(P)\ge (\pi(P)-\pi(P/4))30\log2>0.7P$. Partial summation of $1/(t\log t)$ against $\theta$, using (11), gives
$$
 \sum_{P<p\le K}1/p\le1.107\log(39/32)+(1.107-0.7)/(32\log2)<6/25.
$$
Here $\log(39/32)<1/5$ by the exponential series, and $\log2>0.69$ follows by integrating the geometric series in $\log2=2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)$. Thus the reciprocal sum including 1 is at most $31/25$.

For every $X\ge Y$, the count of $Y$-rough integers through $X$ is at most $(10/9)X/\log Y$. For $X\le Y^2$ these integers are 1 or prime, so use (11). For $X>Y^2$, apply (10) with $z=Y/2^{32}$. Since $H_z\ge\log z$, the ratio of the resulting bound to $X/\log Y$ is at most $(E-39)/(E-71)+(E-39)/2^{64}<10/9$.

We now prove the packing assertion. Take integer floors of the sides. Interchanging the roles of the coordinates, if needed, preserves heights upon reciprocating the fractions, so assume $A\ge B$. If $A\le M$, at most one member has each second coordinate, since equal second coordinates give pair height at most $A$. For $A>D$ this yields $|U|\le B<AB/D$. For $A\le D$, any two members have height at most $AB\le D^2<M$, impossible. If $A>M$, classify the first coordinates. Whenever $c$ has a divisor $h\in[K,M]$, assign one such $h$. The map $(c,d)\mapsto(c/h,d)$ is injective among these members because a collision would give height at most $M$. This counts at most $AB/K$ members. For the other first coordinates, the product $s$ of the full powers $p^{\nu_p(c)}$ for primes $p\le Y$ is less than $K$. Otherwise the first partial product of those primes, with repetition, reaching $K$ would be at most $KY=M$. As $s$ is $P$-rough, its reciprocal sum over allowed values is at most $31/25$. The cofactor is $Y$-rough, and $A/s>Y$. Summing the preceding counting estimate and allowing every second coordinate gives
$$
 |U|\le AB\left(1/K+\frac{(10/9)(31/25)}{\log Y}\right)<AB/D.
$$
The final strict inequality follows from $\log Y>(69/100)(E-39)$ and rational arithmetic. This finishes the packing proof.

## 7. Use the packing bound on both sides

At the maximizing graph consider the vertices incident to a good edge. Each comes from $W$. Each side is still pairwise $M$-separated after its own common scaling. Sort each side's incident vertices by increasing complexity, using ranks $i,j$ starting at 1. For a vertex of rank $i\ge2$, the rectangle containing all vertices up to that rank has area at most $\sqrt2 u^*$ by Section 5. Section 6 therefore gives $i<\sqrt2 u^*/D$. The identical statement applies to rank $j\ge2$ on the other side. Drop edges with rank one at either end. Their number is at most $a+b<\rho ab/1024$ because $\rho\min(a,b)>2048$. At least $h\rho ab$ edges remain for $h=39/40-1/1024$. On each remaining edge (9) yields $ij<2S/D^2$.

Associate to $(i,j)$ its disjoint rectangle $((i-1)/a,i/a]\times((j-1)/b,j/b]$ in the unit square. Throughout that rectangle the coordinate product is at most $s=2S/(D^2ab)$. Therefore $h\rho\le\Psi(s)$, where $\Psi(s)=s(1+\log(1/s))$ for $0<s<1$ and $\Psi(s)=1$ for $s\ge1$, by integration over the unit square. Now $\Psi(s)^q/s\le7/6$. For $s\ge1$ this is immediate. Otherwise use $q\ge4$, put $s=e^{-t}$, and maximize $e^{-3t}(1+t)^4$ over $t\ge0$. Its maximum is $(4/3)^4/e<7/6$ at $t=1/3$, using the exponential series through degree six for the strict inequality.

It follows that $F\le\rho^qab/S\le (7/3)h^{-q}/D^2$. But
$$
 \frac{7}{3}h^{-q}/D^2 < 2^{-17}5900^{-q}=F_*,
$$
by raising both sides to power 256 and comparing integers. This contradicts (8). We have proved $A(V)\ge171/1000\Rightarrow R>1/J$, including the small-$n$ case. Using both sides gives the factor $D^2$ in the contradiction. A single rectangle supplies only one factor of $D$.

## 8. Strict gap and sharper conditional value

Sections 2 and 7 give $g>1/J$ in both cases. Put $x=1,y=J/(J-1)$ in the union dilation bound of Section 2. Then $g_y\ge1-y(1-g)>0$. At every point in this complement all the distances are strictly greater than $y/(2n)$. This proves the claimed universal constant $c=1/(J-1)$.

On the sparse branch the exact optimal radius in (3) gives a slightly stronger statement than the rounded one at the top. Set $b=\sqrt2+31/2048$, and define
$$
 x_* = \frac{2}{b+\sqrt{b^2-31/16}}.
$$
Then $g>3009/2048-\sqrt2$ and $\mathrm{ML}>x_* /(2n)$, with $0.14010<x_*-1<0.14011$. Indeed (3) before replacing $b_n$ by one is **strictly stronger** for every finite $n$, since $y>x$. At $y=\sqrt2$ its relaxed right side is $1-bx+31x^2/64$, whose smaller zero is $x_*$. This proves strict positivity even at the root. Higher multiplicity layers enter the proof of (2) in full. Averaging the lower bounds (3) over more choices of $y$ cannot exceed their maximum. A stronger argument could use more information about the individual layers or the actual two-radius pair errors.

## 9. Comparison, falsification and the next bottleneck

Hu and Jing already proved that a universal positive relative gap exists. Their introduction describes the constants as explicit, and Section 8 gives a formula. Its evaluation uses the unspecified constants $C_Q,K_0$ in their Section 6. The proof here specifies every constant, replaces the small-prime penalty by the product (6), and derives cardinality retention within the same graph optimization. The key arithmetic choice was to include the real size coordinate alongside the primes, then exploit separation on both sides of the resulting graph. The geometric dilation argument follows Hu–Jing. [Hu and Jing, arXiv:2610.23790v1](https://arxiv.org/abs/2610.23790)

There is even a numerical comparison **independent** of the values of their two unspecified constants. In their displayed parameter choice for $C=64,\varepsilon=1/64$, $\eta\le1$ gives $f'\le\varepsilon^{5/2}/(4C^2)=2^{-29}$, hence $C'\ge512/f'\ge2^{38}$. Their Section 5 uses $X=\lceil e^{8C'}\rceil$, $N_0\ge(8C'2^{\pi(X)})^2$ and $\kappa(C')\le1/(C'N_0^2)\le2^{-4\pi(X)}$. In fact $\pi(X)+1\ge H_X\ge\log(X+1)>8C'$, since the Euler product through $X$ dominates $H_X$ while its $j$-th prime factor is at most $(j+1)/j$. Their final choices only decrease this number. In particular their printed universal recipe is smaller than $2^{4-2^{43}}$, already below ours. The optimal universal constant remains unknown. The example $V=\{1,2\}$ forces any strict universal $c<1/3$. On $[0,1/2]$, the maximum of $\min(t,\|2t\|)$ is $1/3$, attained at $t=1/3$, and symmetry handles the other half.

In their sparse branch, the paper gives $g\ge5/96$ and selects $c=5/192$. An additive union bound already allows any strictly smaller loss than the starting uncovered measure. Equation (3) gives a conditional relative gap above $0.14010$ by working at the desired radius itself.

**A rejected shortcut.** Take $V=\{1,\ldots,p\}$ for a prime $p$. At $v=p$, all $p-1$ smaller speeds have the same height $p$, and precisely one center out of $p$ is shared. Thus even a linear number of close neighbors can give $p_v=1/p$. Common scaling of all speeds preserves heights, all common-center fractions and all the circle statistics. The graph argument recovers control of the average across vertices.

**Where the universal magnitude is lost.** The product in (6) costs fewer than 51 binary digits in $F$, and the height selection costs 17. Squaring the density parameter in Section 7 turns these losses into the rectangle density threshold $D=21$ billion. Section 6 then needs $\log Y$ proportional to $D$, which produces the exponent 43.6 billion. The exponential dependence on rectangle density has a real obstruction. For a large integer $X$, take as speeds the primes in $(\sqrt X,X]$. All pairs have height above $\sqrt X$, and the set lies in an integer box of area $X$. Along sufficiently large $X$ it has order at least $X/\log X$. Indeed for even $X=2m$, $\binom{2m}{m}\ge 2^{2m}/(2m+1)$, and the binomial divides $\operatorname{lcm}(1,\ldots,2m)$ because each prime-power floor difference is 0 or 1. Thus $\psi(X)\ge X\log2-\log(X+1)$. Higher prime powers contribute at most $\sqrt X\log X$, and primes through $\sqrt X$ at most another $\sqrt X\log X$. Dividing by $\log X$ gives the claimed count. For $X>P^2$ these primes also satisfy the roughness condition. Hence a packing lemma using only rectangle density and roughness cannot give a polynomial height bound. This example does not show the actual universal gap is tiny.

For round two, replacing the bound 5900 in (6) by $L$ makes the required $D$ proportional to $L^{q/2}$ with the other inputs fixed. Halving that norm bound would reduce the needed $D$ by a factor $2^{q/2}>4$, before reoptimizing the sieve. The more promising structural question is whether the **original edge density and edge heights** exclude these prime-like thin rectangles before applying the packing lemma. They are discarded by the time Section 6 sees the rectangle. The proof establishes no optimality claim for its analytic or arithmetic estimates.

`python3 -B verify_r1.py` checks the numerical proof using integers and outward rational bounds. `python3 -B stress_test_r1.py` independently compares endpoint sweeps with pair and center formulas and searches structured, random and mutated speed sets. The proof above establishes the universal quantifiers.

The default run used seed 161. It checked 8,612 distinct normalized speed sets, including 152 in the sparse branch, and computed the exact maximum loneliness for 4,711. All subsets of $\{1,\ldots,12\}$ with at least two speeds were included up to common scaling, and 200 additional scaling identities were checked by direct integration. Additional checks use 2,000 random interval colorings, packing instances and rank counts, 2,400 probability vectors with actual primes above $2^{32}$, 2,400 restricted graphs on large integer speeds, and 2,400 kernel inputs. The smallest uncovered measure observed in the speed-set run was $1/6$ at $V=\{1,3\}$. The arithmetic tests use symbolic exponents where enumerating the circle would be infeasible. Small-parameter packing instances exercise the injection and factorization steps. The separate numerical certificate checks the full theorem’s constants.
