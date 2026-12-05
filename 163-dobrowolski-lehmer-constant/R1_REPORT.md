# An effective improvement in the Dobrowolski bound

## Result

Let $B(d)=(\log\log d/\log d)^3$. For every nonzero algebraic number of degree $d\ge2$ which is not a root of unity, this calculation gives

$$
\boxed{\log M(\alpha)>\frac{29761769}{50000000}B(d)=0.59523538\,B(d).}
$$

The same coefficient works in $M(\alpha)>1+cB(d)$. Keeping the exponential gain gives the stronger companion

$$
\boxed{M(\alpha)>1+0.59800596\,B(d).}
$$

Both decimals are exact rationals. The first coefficient is 2.38094152 times Voutier’s published all-degree coefficient. Degree **5,568** gives the weakest numerical certificate. This is a minimum of the bounds computed below. The degree and measure of an actual extremal algebraic number remain unknown. The target $c>1$ remains open in this investigation. This is a research proof with a reproducible arithmetic certificate. Publication priority and independent review remain open. [Voutier’s theorem and original proof](https://arxiv.org/abs/1211.3110)

For the asymptotic question, the interpolation estimate analyzed here has sharp variational value **$9/4$**, even for arbitrary composite exponents and multiplicities when the determinant uses exactly the guaranteed prime-power ratio divisors and the individual block volume bounds specified below. The proof derives the necessary scale for any positive candidate coefficient. Additional arithmetic divisibility and cross-block estimates remain open. The optimization database lists $9/4$ as a **lower bound** on Constant 40b and lists infinity as the upper bound. [Constant 40b](https://teorth.github.io/optimizationproblems/constants/40b.html)

## Reduction to distinct powers

Use natural logarithms throughout. A nonmonic primitive minimal polynomial gives $M\ge2$. The same holds for a monic polynomial with constant term of modulus at least two, by the product of the roots. These cases satisfy both conclusions since $B(d)\le e^{-3}<1/20$. Indeed, $x\mapsto\log(x)/x$ has its maximum at $e$, and the verifier bounds $e^3$ from below by its Taylor sum. In degree two $B(2)<0$.

For the descent define $b(d)=1/20$ when $\log d<3$ and $b(d)=B(d)$ otherwise. This positive majorant is nonincreasing. We prove both bounds with $b(d)$ in place of $B(d)$.

Let $P$ be monic irreducible of degree $d$ with unit constant term. Group its roots by the relation that their ratio is a root of unity. Automorphisms of the splitting field permute the classes transitively, so they all have the same size $h$. The product of the roots in each class is an algebraic integer. Relative to a representative $z$, this product has the form $z^h\zeta$ for a root of unity $\zeta$. Products from different classes are distinct, since equality would make the representatives' ratio torsion. The class products are therefore a single conjugacy orbit of degree $d/h$. Their minimal polynomial has the same Mahler measure, because every root in the class has modulus $|z|$. The products remain nontorsion. If $h>1$, descend in degree. Degree one is immediate from the integer absolute value. Monotonicity of $b$ transfers the conclusions back to the original degree.

For the surviving orbit all conjugates of every power are distinct. Nodes from different positive exponents also differ. Indeed if $z^a=\sigma(z)^b$ and $\sigma$ has order $t$, iteration gives $z^{a^t}=z^{b^t}$, which forces $a=b$. A reciprocal surviving orbit has even degree, since inversion acts without fixed points. Section “Nonreciprocal units” proves the stronger bound $\log M>0.28$ for the other case.

## The finite determinant inequality

Write $F_n(X)=\prod_i(X-\alpha_i^n)$. Its coefficients are rational algebraic integers by symmetry, hence integers. Use a finite set of positive exponents with multiplicities $r_n$, and set

$$
 S=\sum r_n,\quad H=\sum n r_n,\quad Q=\sum r_n^2,\quad N=dS,\qquad
 J(r)=\prod_{j=0}^{r-1}(2j+1)\left(\frac{(2j)!}{j!}\right)^2.
$$

The effective certificate uses exponent one and prime exponents. Its basic inequality is

$$
 \log M\ \ge \frac{2r_1\sum_p r_p\log p+\sum_n\log J(r_n)
                  +Q\,[\delta(d)-\log(dS)]}{2SH},                 \tag{1}
$$
where
$$
 \delta(d)=\max\{0,\ 1+\log(3.14)-(2+3\log d)/d\}.
$$

**Arithmetic side.** At node $z=\alpha_i^n$ take the $r_n$ columns with entries $\binom tj z^{t-j}$, $0\le t<N$, $0\le j<r_n$, zero for $t<j$. Their concatenation has determinant $V=\pm\prod_{u<v}(z_v-z_u)^{r_ur_v}$, where the product runs over distinct individual nodes. To see the identity, start with ordinary Vandermonde at $z_u+\epsilon l$, $0\le l<r_u$, in each block. Expand its columns in powers of $\epsilon$. The lowest nonzero degree uses derivative orders $0,\ldots,r_u-1$ exactly once in each block. Its coefficient is the stated confluent determinant times the within-block Vandermondes of the integers $l$. Comparing with the product of ordinary differences cancels precisely these factors. The ordinary Vandermonde identity itself follows by factoring all pair differences from the alternating determinant and comparing its leading coefficient.

Consequently $|V|^2$ is the product of $|\operatorname{disc} F_n|^{r_n^2}$ and $|\operatorname{Res}(F_m,F_n)|^{2r_mr_n}$ over distinct exponent pairs. The discriminants and resultants are nonzero integers by symmetry and distinctness. Reduction in characteristic $p$ gives $F_p\equiv F_1\pmod p$ coefficientwise by the Frobenius identity for elementary symmetric functions. Thus $F_p(\alpha_i)=pG(\alpha_i)$ for one $G\in\mathbb Z[X]$. Multiplying over all $d$ embeddings proves divisibility of the resultant by $p^d$, including at ramified primes.

**Discriminants.** Let $z$ be a degree $d$ algebraic integer, $d$ even. Embed the additive lattice $\mathbb Z[z]$ into Euclidean $d$-space using real embeddings and the real and imaginary parts of each complex embedding multiplied by $\sqrt2$. Its covolume is $\sqrt{|\operatorname{disc}(z)|}$. On the power basis this is the Vandermonde determinant, since replacing a conjugate pair of rows by the two scaled real rows changes its absolute determinant by a factor one. The squared length of every nonzero vector is the sum of the $d$ squared absolute values of its conjugate images. Their product is the squared absolute value of a nonzero integer norm. The arithmetic-geometric mean gives minimum squared length at least $d$.

Put $R^2=d/2$. For any point, let $v_1,\ldots,v_m$ be its displacement vectors to the lattice points inside radius $R$. Since pairwise squared distances are at least $d$,
$$
 m\sum |v_i|^2\ge m\sum|v_i|^2-|\sum v_i|^2
       =\sum_{i<j}|v_i-v_j|^2\ge m(m-1)d/2 .
$$
It follows that the sum of translates of $(1-|v|^2/R^2)_+$ is at most one everywhere, also when the set is empty. Integration over a fundamental parallelepiped gives covolume at least the integral of a single translate, $R^d\pi^{d/2}/[(d/2)!(1+d/2)]$. The even-dimensional unit ball volume follows by integrating the last two coordinates in polar coordinates, giving $V_d=(2\pi/d)V_{d-2}$, $V_0=1$. Radial integration supplies the factor $1/(1+d/2)$. With $m=d/2$, concavity of log and the trapezoidal sum for $\int_1^m\log u\,du$ give $\log(m!)\le(m+1/2)\log m-m+1$. Squaring the covolume bound and using $m\le d, 1+m\le d, \pi>3.14$ proves $d^{-1}\log|\operatorname{disc}(z)|\ge\delta(d)$. The verifier proves the bound on $\pi$ by the alternating arctangent series and $\pi/4=4\arctan(1/5)-\arctan(1/239)$, which follows by the tangent addition formula and the quadrant. Apply this lattice argument separately to each $z=\alpha^n$.

**Archimedean side.** The squared volume of an individual block of $r$ columns at $z$ is its Gram determinant. By expanding the two determinants in the Cauchy–Binet formula this is the sum of squared absolute minors. A minor on rows $t_1<\cdots<t_r$ is its value at one times $z^{\sum t_i-r(r-1)/2}$. The exponent is between zero and $r(N-r)$. Thus the block's squared volume is at most its value at one times $\max(1,|z|)^{2r(N-r)}$.

Here the value at one can be computed exactly. With the counting inner product on $t=0,\ldots,N-1$, let
$$
 D_j(t)=\Delta^j\left[\binom tj\binom{t-N}j\right],\qquad
 \Delta f(t)=f(t+1)-f(t).
$$
Binomials here denote polynomial falling factorials divided by $j!$. The expression in brackets vanishes at $0,\ldots,j-1$ and at $N,\ldots,N+j-1$. Expanding the differences and shifting the index moves $\Delta^j$ onto the test polynomial as $(-1)^j\nabla^j$, with no boundary terms. Thus $D_j$ is orthogonal to lower degrees. Its leading coefficient is $\binom{2j}{j}$ times that of $\binom tj$. Its inner product with $\binom tj$ is
$$
 \sum_{t=j}^{N-1}\binom tj\binom{N+j-1-t}{j}=\binom{N+j}{2j+1}.
$$
The identity counts subsets by their middle element. Orthogonalizing the binomial columns now gives the exact block determinant
$$
 G_r(N)=\prod_{j=0}^{r-1}\frac{\binom{N+j}{2j+1}}{\binom{2j}j}
 \ \le\ \frac{N^{r^2}}{J(r)} .
$$
Indeed, the numerator in each falling factorial contains $N\prod_{l=1}^j(N^2-l^2)\le N^{2j+1}$. The volume of concatenated blocks is at most the product of their volumes, since orthogonal projection away from previous blocks contracts every successive volume. Multiplying over conjugates, and enlarging $N-r$ to $N$, gives
$$
 \log |V|^2\le dQ\log N-d\sum\log J(r_n)+2NH\log M .
$$
Combining the two sides proves (1).

## All finite and infinite degree ranges

The verifier has two arithmetic operations beyond integers. It represents logarithm enclosures on a grid of spacing $10^{-16}$, and it uses exact fractions for the tail proof. For a positive rational argument, remove a power of two to leave $1\le x\le2$. For $v=(x-1)/(x+1)\le1/3$, sum $2\sum_{j=0}^{23}v^{2j+1}/(2j+1)$, rounding each operation outward. The omitted tail is at most $2(1/3)^{49}/[49(1-1/9)]<10^{-16}$. The series follows by integrating the geometric series. The same rule encloses $\log 2$. All profile multiplicities in the source are integers and can be verified without rerunning their design search.

Write $x=\log d$. On a cell $[a,b]$, use $b$ in the negative $-Qx$ term, a lower bound for $\delta(e^a)$, and the upper bound $b(e^a)$ on the normalizing function for the degree majorant. The discriminant floor is nondecreasing for $a\ge1/2$, since $(2+3a)e^{-a}$ decreases there. The code truncates the power series for $e^a$ below and may cap $a$ at 25 for this term. The finite verification is as follows.

| Range | Certificate |
|---|---|
| $1/2\le x\le20$ | 19,100 adjoining rational cells and a bank of 73 feasible integer multiplicity profiles. For the few cells close to either threshold, the verifier proves that their degrees lie between 4,000 and 10,000, then checks every even degree in that entire interval. |
| $20\le x\le8192$ | 1,207 adjoining rational cells, each with a tested witness from (1). All primes come from an ordinary integer sieve. Grouping 64 consecutive prime logarithms by their smallest member after index 512 only rounds the numerator down. The weakest cell gives more than $0.6188$. |
| $x\ge8192$ | The analytic estimate below gives more than $0.6689$ on the first subrange. The remaining three subranges give more than $0.7026, 0.7538, 0.7790$, respectively. |

For a witness certifying $L\le\log M$, use $M-1\ge L+L^2/2+L^3/6+L^4/24$ when $L>0$. This verifies the stronger companion coefficient in the first range. The last two ranges already suffice for both coefficients using $e^L>1+L$.

### Elementary prime estimates for the infinite tail

Write $\theta(X)=\sum_{p\le X}\log p$, $\psi(X)=\sum_{p^j\le X}\log p$ for $j\ge1$, and $p_i$ for the $i$-th prime. We give details because the passage from a large finite computation to all degrees is essential.

First $\theta(X)\le2X\log 2$. For $n=2m$, all primes $m<p\le2m$ divide $\binom{2m}{m}\le2^{2m}$. For $n=2m+1$, the primes $m+1<p\le2m+1$ divide $\binom{2m+1}m\le2^{2m}$ by symmetry of its binomial row. Induction proves the bound for integers, hence for real $X$.

Let $L(X)=\log(\lfloor X\rfloor!)$. Form $T=L(X)-L(X/2)-L(X/3)-L(X/5)+L(X/30)$. In its prime-power expansion the weight is $g(\lfloor X/p^j\rfloor)$, where $g(n)=n-\lfloor n/2\rfloor-\lfloor n/3\rfloor-\lfloor n/5\rfloor+\lfloor n/30\rfloor$. This follows by counting the multiples of each $p^j$ in the factorial. The function is periodic modulo 30 and takes only zero and one there, so $T\le\psi(X)$. Integral comparison with $u\log u-u$ gives $|L(u)-(u\log u-u)|\le1+\log u$ for $u\ge1$, including the rounding from $u$ to its floor. Therefore for $X\ge10^6$,
$$
 \psi(X)\ge A X-5(1+\log X),\qquad
 A=\tfrac12\log2+\tfrac13\log3+\tfrac15\log5-\tfrac1{30}\log30>0.92 .
$$
Also $\psi(X)-\theta(X)\le2\sqrt X+2X^{1/3}\log X/\log2$, by the upper bound on $\theta$. Divided by $X$, all these error bounds decrease from $10^6$ onwards, and together are smaller than $0.02$ there. Thus $\theta(X)>0.9X$ throughout this range.

Partial summation on the interval above $\sqrt X$ through $X$, with $\pi(\sqrt X)\le\sqrt X$, gives
$$
 \pi(X)\le \sqrt X+1.4\frac X{\log X}(1+4/\log X)<2X/\log X\quad(X\ge10^6).
$$
Here $\int_{\sqrt X}^X dt/\log^2t\le4X/\log^2X$. The last comparison is monotone and is checked at the endpoint. Therefore $p_i\ge i\log i/2$ above the cutoff, using $p_i\ge i$. The sieve verifies the same inequality at every smaller prime.

For $i\ge100000$, put $z=\log i$ and $X=1.18i(z+\log z)$. We have $X>10^6$ and $\log X\le z+\log z+1/2$, because $\log(1.18)+\log(1+\log z/z)<1/2$ for $z\ge\log100000>11$. The function $\log z/z$ decreases here and $\log 11<3$. Since $0.9\cdot1.18>1+(1/2)/11$, $\pi(X)\ge\theta(X)/\log X>i$. For $i\le100000$ the sieve verifies $p_i\le16i$. In particular for every $s\ge700000$,
$$
 \sum_{i\le s}p_i\le0.59s(s+1)(\log s+\log\log s).
$$
Indeed $1.18(\log s+\log\log s)>16$.

Write $V=\log s$. For $\sqrt s\le i\le s$, integration of $1/u$ on $[\log i,V]$ gives $\log\log i\ge\log V-2(V-\log i)/V$. For smaller indices use $p_i\ge i$. Since $\log(s!)\ge sV-s$, the total loss compared to $s(V+\log V)$ is at most
$$
 s(1+\log 2+2/V+\log V/\sqrt s)<1.9s .
$$
The last small term decreases from the stated cutoff, and $V>13$. We have proved $\theta(p_s)\ge s(\log s+\log\log s-1.9)$ without a prime table axiom.

### Substitution in the determinant

Let $y=\log x\ge9, t=x/y>800$, take $k=\lceil1.6t\rceil, s=\lceil1.1t^2\rceil$, and use $r_1=k$ with one node for each of the first $s$ primes. This covers $x\ge8192$. Write $A_0=1.602, B_0=1.101$. Then $k/t\le A_0, s/t^2\le B_0, s\ge700000$, and $\log(k+s)\le3y$.

For $y\in[l,h]$ in the four ranges with endpoints $9,10,12,16,\infty$, set $v_0=2-2\log l/l$. Since $v=\log s/y=2-2\log y/y+\log(s/t^2)/y$, one has $v_0\le v\le2$. Set
$$
 D_l=2-\frac{\log l+1.9-\log(1.1v_0)}l,\qquad
 E_h=2-\frac{\log h-\log(1.11)-\log 2}{h},\qquad E_\infty=2 .
$$
Then $(\log s+\log\log s-1.9)/y\ge D_l$ and $(\log s+\log\log s)/y\le E_h$. To see this substitute $\log\log s=\log y+\log v$ and use the monotonic decrease of $(\log y+c)/y$ on each indicated interval for the corresponding constant $c$. Dropping the nonnegative $J,\delta$ terms in (1), and multiplying by $t^3=1/B(d)$, gives the lower bound
$$
 \frac{1.6\cdot1.1 D_l-(A_0^2+B_0)(1+3/800)/2}
 {(B_0+A_0/800)(0.591 B_0^2 E_h+10^{-5})}.
$$
Indeed $S/t^2\le B_0+A_0/800$, the prime sum in $H/(t^4y)$ is bounded by the $0.591$ term using $s\ge700000$, and $k/(t^4y)<10^{-5}$. The verifier checks the four endpoint inequalities with rational enclosures.

## Nonreciprocal units

Here is a separate certificate for the requested $\log M>0.28$. It uses four short integer vectors in each of two cases. It gives $M>331/250=1.324$, close to Smyth’s sharp cubic constant. The following construction supplies the proof of the weaker numerical statement in full. [Smyth’s paper](https://doi.org/10.1112/blms/3.2.169)

A nonreciprocal irreducible real polynomial has no unit-circle root, since the complex conjugate of such a root is its inverse. Set $P^*(z)=z^dP(1/z)$, and start with the ratio $F=P(0)P/P^*$. Its Taylor series at zero has integer coefficients, constant one, and some first nonzero subsequent coefficient $a$ at index $k$. Form a common denominator by replacing each inside factor $z-\rho$ of $P$ by $1-\bar\rho z$, keeping the outside factors. This real polynomial has no zeros on the closed disk, has modulus $|P|=|P^*|$ on the circle, and its value at zero has modulus $M$. Choose its sign to make this value $M$. Dividing the two numerators of $F$ by this polynomial and multiplying both by $M$ gives real analytic functions $f,g$ with $f(0)=g(0)=1$, $F=f/g$, and boundary modulus $M$.

Multiplication by either function on square-summable analytic Taylor series has norm at most $M$. For polynomial inputs this follows by integrating the squared modulus on the circle and using orthogonality of its monomials. Compression to any chosen finite set of row and column indices is a contraction times $M$. In particular, if $u$ is a coefficient at a positive index, the matrix with rows $(1,0),(u,1)$ has norm at most $M$. Nonnegativity of the determinant of $M^2 I-T^*T$ gives $|u|\le M-1/M$. Assume $M\le331/250$ to derive a contradiction. Since $|a|\le2(M-1/M)<2$, swapping $f,g$ if necessary gives $a=1$.

Suppose first there is a second nonzero coefficient $b$ at index $l<2k$. Compress to $0,l-k,k,l$. With $u,v,h,w$ denoting coefficients of $g$ at $k,l,l-k,2k-l$, the matrices are
$$
 T_g=\begin{pmatrix}1&0&0&0\\h&1&0&0\\u&w&1&0\\v&u&h&1\end{pmatrix},\qquad
 T_f=\begin{pmatrix}1&0&0&0\\h&1&0&0\\u+1&w&1&0\\v+h+b&u+1&h&1\end{pmatrix}.
$$
These relations follow by multiplying $F g=f$. If two of the indicated coefficients coincide, allowing them as independent variables only relaxes the necessary conditions. Conjugating both matrices by $\operatorname{diag}(1,-1,1,-1)$ maps feasibility at $b$ to feasibility at $-b$. The bound on their norms defines a convex set in the five real parameters. As $b$ is a nonzero integer, a feasible point would therefore give one at $b=1$.

Otherwise compress to $0,k,2k$, and let $b$ be the possibly zero integer coefficient of $F$ at $2k$. The two matrices are
$$
 T_g=\begin{pmatrix}1&0&0\\u&1&0\\v&u&1\end{pmatrix},\qquad
 T_f=\begin{pmatrix}1&0&0\\u+1&1&0\\v+u+b&u+1&1\end{pmatrix}.
$$
Swapping the matrices and conjugating both by $\operatorname{diag}(1,-1,1)$ changes $b$ into $1-b$. Since $b$ is integral, convexity gives feasibility at zero. This also covers a quotient with just one nonconstant coefficient.

To rule out the two remaining cases let $J$ reverse the coordinates. For the four integer vectors $w_j$ in the verifier’s function “schur_certificate”, form
$$
 E=\sum_{j=1}^4 \epsilon_j w_j^\mathsf{T} T_j J w_j,\qquad
 (\epsilon_1,\epsilon_2,\epsilon_3,\epsilon_4)=(-1,1,-1,1),\qquad
 (T_1,T_2,T_3,T_4)=(T_f,T_f,T_g,T_g).
$$
A missing vector is zero. Then $E\le M\sum_j|w_j|^2$. The form is affine in $u,v,h,w$, all of which have absolute value at most $M<2$ at a feasible point, including after the convex interpolations since they are entries of $T_g$. Exact integer arithmetic gives
$$
 250\left[E(0)-2\sum_i |E(e_i)-E(0)|\right]>331\sum_j|w_j|^2
$$
in both cases. This contradicts feasibility. The log enclosure gives $\log(331/250)>0.28$. No semidefinite solver or spectral approximation enters the certificate.

## Asymptotic optimization

Let $t=\log d/\log\log d$, with $d$ tending to infinity. In the following model the base multiplicity is $at+o(t)$. The multiplicities of primes with index $i$ sample a fixed nonnegative, bounded, compactly supported profile $f(i/t^2)$. First take integer-valued step functions. A bounded piecewise continuous real profile is obtained to arbitrary precision by multiplying *all* multiplicities, including the base multiplicity, by a common large integer and rounding the step heights. The common factor is fixed before $d$ goes to infinity. Put
$$
 A=\int_0^\infty f(u)\,du,\quad K=\int_0^\infty f(u)^2\,du,\quad
 W=\int_0^\infty u f(u)\,du,\qquad A>0 .
$$
For $i/t^2$ bounded away from zero and infinity, $p_i\sim 2(i/t^2)t^2\log t$, uniformly. The elementary analytic justification is below. An interval near zero can be discarded then restored by boundedness, using $p_i=O(i\log(2i))$. Riemann summation yields
$$
 S/t^2\to A,\quad Q/t^2\to a^2+K,\quad H/(2t^4\log t)\to W,\quad
 \sum_p r_p\log p/(2t^2\log t)\to A.
$$
Here $\log d\sim t\log t$. The exact Gram correction $\sum\log J(r_n)=O(t^2\log t)$ is lower order than $t^3\log t$, as is $Q\log S$. This follows from $(2j)!/j!\le(2j)^j$ for the single large base and bounded prime multiplicities. Replacing the radial exponent $N$ by $N-r_n$ also changes the normalized estimate by $o(1)$. Thus the leading coefficient supplied by (1) is
$$
 \frac{4aA-a^2-K}{4AW}.
$$
Maximizing over $a$ gives $a=2A$. Dilating the shape by $f(u/L)$ sends $(A,K,W)$ to $(LA,LK,L^2W)$. The resulting expression is $A/(LW)-K/(4L^2AW)$, maximized at $L=K/(2A^2)$ with value $A^3/(KW)$.

The rectangle $f=\mathbf1_{[0,1]}$ gives 2. For every shape, testing against $(1-u/B)_+$ gives
$$
 A-W/B\le\int f(u)(1-u/B)_+\,du\le\sqrt{KB/3}.
$$
At $B=3W/A$ this implies $A^3/(KW)\le9/4$. The triangular profile $f(u)=(1-u)_+$ gives equality. Consequently $9/4$ is the exact supremum in this regular-profile model. This recovers the constants of Cantor–Straus and Louboutin from one calculation. For each fixed approximation to the triangle the eventual bound transfers through descent, since the finite set of smaller degrees has a uniform positive lower bound by the effective theorem. Let the approximation error tend to zero. Louboutin’s 1983 paper appeared in *Comptes rendus*, volume 296, pp. 707–708. Voutier describes Meyer’s 1988/89 auxiliary-polynomial proof as another derivation of the same lower bound. Matveev’s 1991 estimate in Voutier’s discussion concerns the largest conjugate modulus. A lower bound for that modulus gives a lower bound for $M$, but its degree scale there is too small to improve the coefficient in this variational problem. The optimization here is derived directly from (1). A full equivalence theorem for all Bombieri–Vaaler auxiliary spaces remains unproved. [Cantor–Straus](https://doi.org/10.4064/aa-42-1-97-100) · [Voutier’s account and references](https://arxiv.org/pdf/1211.3110)

### Why the prime-index asymptotic holds

For completeness the following proof supplies the only noneffective prime asymptotic above. The effective coefficient and its verifier use only the explicit elementary estimates in the preceding section.

For $\Re s>1$ the absolutely convergent Euler product for $\zeta(s)=\sum n^{-s}$ follows from unique prime factorization and finite products followed by a limit. Integration of the step function $\lfloor x\rfloor$ gives $\zeta(s)=s/(s-1)-s\int_1^\infty\{x\}x^{-s-1}dx$, hence continuation to $\Re s>0$ with one simple pole of residue one. For real $\sigma>1$ and $v\ne0$, the logarithm of $|\zeta(\sigma)^3\zeta(\sigma+iv)^4\zeta(\sigma+2iv)|$ is nonnegative. Termwise in the log Euler product this is $3+4\cos u+\cos(2u)=2(1+\cos u)^2\ge0$. If $\zeta(1+iv)=0$, this product would tend to zero as $\sigma\downarrow1$, contradicting the lower bound one. Thus $\zeta$ has no zeros on this line. Subtracting the prime-power terms with exponent at least two from $-\zeta'/\zeta$ shows that $P(s)=\sum_p(\log p)p^{-s}$ extends across every point on $\Re s=1$, apart from its pole of residue one at $s=1$. The subtracted series converges locally uniformly for $\Re s>1/2$ by comparison to $\sum_n(\log n)n^{-2\Re s}$.

Let $F(v)=e^{-v}\theta(e^v)-1$. It is bounded by the elementary upper estimate. Its Laplace transform $g(z)=P(1+z)/(1+z)-1/z$ extends analytically across the entire imaginary axis, including zero by cancellation. We record the compact contour argument for convergence of $\int_0^\infty F$. Set $g_T(z)=\int_0^T F(v)e^{-zv}dv$ and $C=\sup|F|$. Use the kernel $e^{Tz}(1+z^2/R^2)/z$. Integrate $g_T$ against it on the circle $|z|=R$ and $g$ on the right semicircle closed by a simple curve just left of the imaginary segment from $iR$ to $-iR$. Compactness gives a sufficiently narrow strip of continuation for the closing curve, chosen inside the circle and enclosing zero. The residue difference is $g_T(0)-g(0)$. On the right semicircle, $|(g-g_T)e^{Tz}|\le C/\Re z$. On the left semicircle, $|g_T e^{Tz}|\le C/|\Re z|$. As $|1+z^2/R^2|=2|\Re z|/R$ on the circle, each semicircle integral divided by $2\pi$ is bounded by $C/R$. The remaining integral of $g$ on the closing curve tends to zero by bounded convergence, since $\Re z<0$ except at the endpoints. Hence $\limsup|g_T(0)-g(0)|\le2C/R$ for every $R$.

If $\theta(X)/X\ge1+\epsilon$ along an unbounded sequence, monotonicity on $[X,(1+\epsilon/2)X]$ gives a positive fixed lower bound for the integral of $F$ on the corresponding log interval, contradicting convergence. A deficit below $1-\epsilon$ gives the same contradiction on $[(1-\epsilon/2)X,X]$ with opposite sign. Thus $\theta(X)\sim X$. Partial summation gives $\pi(X)\sim X/\log X$ because $\int_2^X\theta(u)/(u\log^2u)\,du=O(X/\log^2X+\sqrt X)$ by splitting at $\sqrt X$. Comparing counts at $(1\pm\epsilon)i\log i$ now gives $p_i\sim i\log i$.

### Composite nodes, prime powers and basis changes

For $n\ge1$ and $b>a\ge0$ one has the coefficient congruence
$$
 F_{np^b}\equiv F_{np^a}\pmod{p^{a+1}}.
$$
More precisely an adjacent step ending at $e$ is congruent modulo $p^e$. To see this, represent the roots by the eigenvalues of the integer companion matrix of $P$. The coefficient of order $j$ of $F_{np^e}$ is, up to sign, the trace of the $p^e$-th power of the integer matrix $\bigwedge^j(C^n)$, since its eigenvalues are the $j$-fold products. For any integer matrix, group the terms of this trace by cyclic rotations of index words. A primitive cyclic word of length $p^v$ contributes $p^v w^{p^{e-v}}$, where $w$ is the product of its matrix entries; the new primitive words of length $p^e$ contribute multiples of $p^e$. At the preceding level each older orbit gives $p^v w^{p^{e-v-1}}$. The difference is divisible by $p^e$ since $w^{p^r}\equiv w^{p^{r-1}}\pmod{p^r}$. The latter starts with Fermat’s identity and follows by raising a congruence modulo $p^r$ to the $p$-th power and expanding. Summing adjacent steps proves the assertion. Evaluating at the roots as before raises the guaranteed resultant divisor to $p^{(a+1)d}$. If $p\mid n$ one can first remove that factor from $n$ and increase both level indices.

These are edge-by-edge gains. A direct jump from $1$ to $p^2$ need only give $p^d$. For $P=X^2-X-1$ the absolute resultants for $(1,4),(2,3),(1,6)$ are respectively $44,11,319$. Thus two distinct prime nodes have no automatic divisibility by either prime, and the product node does not automatically give a divisor $6^d$ against the base.

A precise extension of the profile barrier permits finitely many distinct fixed anchors $j$ with multiplicities $a_jt+o(t)$ and satellites $jp_i$ with bounded profiles $f_j(i/t^2)$. Remove finitely many small primes dividing or bounded by the anchors and assume supports compact and initially away from zero. The contributions retained are all prime-power ratio congruences just proved. Between anchors the weight is $O(t^2)$. Between satellites of a common large prime, fixed-anchor ratios can give fixed prime divisors with total weight $O(t^2)$. Satellites at different large primes have no prime-power quotient after this cutoff. An anchor $j'$ can have a prime-power quotient with $jp_i$ for arbitrarily large such $p_i$ only when $j'=j$. These observations identify every leading edge contribution. Sending the lower support cutoff to zero restores bounded profiles.

After optimizing each $a_j$ and a common index dilation as above, the coefficient is
$$
 \frac{(\sum_j A_j^2)^2}{(\sum_j A_j)(\sum_j K_j)(\sum_j j W_j)}\le \frac94 .
$$
Indeed $A_j^2\le(3/2)\sqrt{A_j K_j W_j}$ by the triangular inequality already proved, and two applications of Cauchy–Schwarz bound the squared sum of the square roots by $(\sum A_j)(\sum K_j)(\sum W_j)$. Under the same bounded multiplicity assumption, adding squares $p^2$ of size $O(t^2\log t)$ to the single-anchor family gives $O(t\sqrt{\log t})$ extra nodes even before prime counting. Their direct base-edge weights are $O(t^2(\log t)^{3/2})=o(t^3\log t)$, and their edges to $p$ are smaller. Thus they cannot increase the limiting numerator at this scale. The next argument treats arbitrary sets under explicit scale hypotheses.

For a unit, shifting every row exponent by the same integer contributes a determinant factor of absolute value one. At each node the product rule for derivatives makes the change triangular with diagonal $z^h$ for shift $h$, and the product over conjugates has modulus one. In trace coordinates $Y=z+z^{-1}$ the polynomials $z^j+z^{-j}$ for $j\ge1$ are monic integral polynomials in $Y$ by the recurrence $C_{j+1}=YC_j-C_{j-1}$, with $C_0=2,C_1=Y$. With constant row one this is a unitriangular basis change of a *fixed* trace polynomial space. On a reciprocal full orbit, negative powers duplicate the corresponding positive-power orbit. Passing to the trace field or choosing gapped Laurent row exponents changes the space and requires a new determinant lower bound. For $N$ equally spaced unit roots the ordinary Fourier columns satisfy $A^*A=NI$, so the Hadamard bound is attained exactly. This rules out a distribution-free strict column improvement on arbitrary unit-circle nodes. Power orbits may impose extra simultaneous restrictions. The present analysis leaves that possibility open.

### Arbitrary composite sets at the natural exponent scale

A cutoff argument removes the fixed-anchor and smoothness restrictions on this scale. Here is the precise scope. Let $X=Ct^2\log t$ for a fixed $C$. Allow **any** integer multiplicities on **any** exponents $1\le n\le X$. Suppose there is a positive common scaling $h=h(d)$ such that
$$
 Q=O(h^2t^2),\qquad S\asymp ht^2,\qquad H\asymp ht^4\log t .
$$
Use all guaranteed prime-power ratio factors above, along with the degree-only discriminant floor and the block Gram estimate. Then the limsup of the coefficient *supplied by these estimates* is at most $9/4$. The regular triangular families attain the supremum over this class. This statement includes irregular, degree-dependent supports and multiplicities, products of growing primes, and prime-power chains of every depth allowed by $X$.

To prove it, divide all weights by $h$, writing $u_n=r_n/h$, so $\sum u_n^2=O(t^2)$. In the squared determinant, the arithmetic edge term before its factor two is
$$
 T=\sum_{mp^j\le X,\ j\ge1}u_m u_{mp^j}(1+v_p(m))\log p .
$$
For $p\le t$ each logarithmic factor is at most $\log X$. In Cauchy–Schwarz over these edges the sum of parent squared weights is at most $t\log_2 X\sum u_n^2$. The sum of child squared weights is at most $\log_2 X\sum u_n^2$, because the number of prime-power divisors of $n$ is at most $\log_2 X$. This part is $O(t^{5/2}\log^2 X)=o(t^3\log t)$.

Fix $\epsilon>0$. For $t<p\le\epsilon t^2\log t$, there are at most three levels for each prime when $t$ is large, and an integer $\le X$ has at most three prime-power divisors with prime $>t$, counted as $\sum_{p>t}v_p(n)$. The same bound becomes $O(t^2\log X\sqrt{\pi(\epsilon t^2\log t)})$. By the prime asymptotic its limsup after division by $t^3\log t$ is $O(\sqrt\epsilon)$ with an absolute constant apart from the fixed scale bounds. Thus even the lifted prime-power valuations contribute no missing leading term here.

For larger $p$ there is exactly the possible edge $m\to mp$ with $m\le C/\epsilon$ and valuation factor one. For fixed $\epsilon$ these parents are distinct from the children for large $t$, and a child has only one such large prime factor. For each parent set $a_m=u_m/t$ and place $u_{mp_i}$ on the step interval $[(i-1)/t^2,i/t^2)$ for the retained children, zero elsewhere. Use $A_m,K_m,W_m$ for its three moments as above. These functions may change with $t$. Their combined squared integral and mass are bounded. The prime asymptotic uniformly on this compact range of positive scaled indices gives $T_{\rm large}/(t^3\log t)=2\sum a_m A_m+o(1)$. The normalized quadratic cost is at least $\sum (a_m^2+K_m)$. The total normalized mass $S/(ht^2)$ is at least $\sum A_m$, and $H/(2ht^4\log t)$ is at least $\sum mW_m+o(1)$. The step centering error is at most $O_\epsilon(t^{-2})$ here.

For the archimedean correction simply use $J(r)\le(2r)^{r^2}$, so $\sum\log J(r_n)-Q\log S\le Q\log2$ independently of $h$. Keeping the exact factors $1-i^2/N^2$ in $G_r(N)$ adds at most $O(Q/d^2)$ to the logarithmic gain: $i/N\le1/d$, and the summed squared ratios for a block are $O(r^4/N^2)$. The exact radial exponent reduces the denominator by a relative amount at most $1/d$. Thus none changes the conclusion. After dividing the numerator in (1), with all edge gains, by $h^2t^3\log t$, it is at most
$$
 4\sum a_mA_m-\sum(a_m^2+K_m)+O(\sqrt\epsilon)+o_\epsilon(1).
$$
For *each* finite collection of nonnegative step functions, the dilation optimization proved above implies
$$
 4\sum A_m^2-\sum K_m \ \le\ 9(\sum A_m)(\sum mW_m).
$$
Completing squares in the $a_m$ gives the same upper bound for the main term. The normalized full denominator $2SH/(h^2t^6\log t)$ is bounded away from zero, and dominates $4(\sum A_m)(\sum mW_m)+o_\epsilon(1)$. Take the limsup, then send $\epsilon$ to zero. This proves the claimed barrier without assuming convergence of the profiles. The same argument extends to sparse high exponents as follows.

The maximum-exponent cutoff can also be removed under the same three moment hypotheses on $S,H,Q$. Here is the tail estimate. After dividing weights by $h$, $\max u_n=O(t)$ and $\sum n u_n=O(t^4\log t)$. At a fixed child $n$, the total of all possible incoming valuation multipliers satisfies
$$
 \sum_{p\mid n}\frac{v_p(n)(v_p(n)+1)}2\log p
 \le \frac{(\log n)^2}{\log 2}.
$$
For $n>t^4$ the edge contribution is at most $O(t)\sum n u_n\sup_{n>t^4}(\log n)^2/n=O(t\log^3t)$, uniformly in how large the exponents become. For $n\le t^4$, the previous Cauchy–Schwarz argument for $p\le t$ is still $o(t^3\log t)$, now using $X=t^4$ in that estimate alone. For incoming edges with $p>t$, the right side of the displayed multiplier bound improves to $(\log n)^2/\log t$ since $v_p(n)\le\log n/\log t$. For $n>Rt^2\log t$, these contributions are therefore bounded by
$$
 O(t)\,\sum n u_n\,
 \sup_{n>Rt^2\log t}\frac{(\log n)^2}{n\log t}.
$$
After division by $t^3\log t$ its limsup is $O(1/R)$, with the implied constant independent of fixed $R$. Apply the bounded-cutoff proof to the remaining edges. Keep the full quadratic penalty and denominator, which dominate those of the retained anchors and children exactly as before. First send $\epsilon$ to zero at fixed $R$, then $R$ to infinity. Thus even a sparse tail of very high composites cannot improve $9/4$ under these moment hypotheses. It remains to determine which moment regimes could supply a positive coefficient.

### Removing the moment hypotheses for this determinant estimate

In fact any sequence of profiles supplying a positive limiting coefficient in this model has the above moments after rescaling. This proves a sharp barrier for **every** finite set of positive exponents and integer multiplicities varying arbitrarily with degree, when the lower estimate uses the prime-power ratio divisors proved here and a bounded log-discriminant floor, and the upper estimate uses the product of individual block Gram volumes with the radial bound above.

For this proof only, normalize the weights $w_n=r_n/\sqrt Q$ so that $\sum w_n^2=1$. Write $s=\sum w_n$, $m=\sum n w_n$, and let $T$ denote the same edge sum with weights $w_n$. In particular $0\le w_n\le1$ and $1\le s\le m$. We first show the dimension-independent bound
$$
 T\ll m^{1/3}\log^{2/3}(2m).                                      \tag{2}
$$
For sufficiently large $m$ put $Z=m^{2/3}(\log m)^{1/3}$. Children $n>m^2$ contribute $O((\log m)^2/m)$ by the incoming valuation sum and $\sum n w_n=m$. For the rest $n\le m^2$, split primes at $\sqrt Z$ and $Z$.

* For $p\le\sqrt Z$, apply the edge Cauchy–Schwarz argument with at most $\sqrt Z\log_2(m^2)$ parent repetitions and $\log_2(m^2)$ child repetitions. Each edge multiplier is at most $2\log m$. The contribution is $O(Z^{1/4}(\log m)^2)$, which is $o(m^{1/3}(\log m)^{2/3})$.
* For $\sqrt Z<p\le Z$ the number of powers per prime and of such prime-power divisors per child are both bounded by the fixed ratio bound $\log(m^2)/\log(\sqrt Z)\le 6$ for large $m$. Cauchy–Schwarz gives $O(\log m\sqrt{\pi(Z)})=O(m^{1/3}(\log m)^{2/3})$.
* For $p>Z$ each child is at least $Z$. Its total incoming multiplier for these primes is at most $(\log(m^2))^2/\log Z=O(\log m)$. Dropping the parent weights which are at most one leaves $O((\log m)m/Z)$.

For bounded $m$, the crude incoming bound and $\sup_{n\ge1}(\log n)^2/n<\infty$ give $T=O(m)$, proving (2) also there.

Now take any subsequence whose normalized certificate is bounded below by a fixed positive number. From the determinant estimate, $\sum\log J-Q\log S\le Q\log2$, the bounded discriminant floor, and the negligible exact-Gram correction, we necessarily have
$$
 T\gg t\log t,\qquad sm\ll t^3 T.                                  \tag{3}
$$
Indeed the normalized numerator is at most $2T-\log d+O(1)$ and the radial denominator is at least $2sm(1-1/d)$. From $s\ge1$ and (2) it follows that $m^{2/3}\ll t^3\log^{2/3}(2m)$, hence $m\le t^5$ eventually. For the last implication use that $m/\log(2m)$ increases for large $m$ and compare at $m=t^5$.

Truncate children at $t^{10}$. Those above this cutoff contribute $O(t^{-5}\log^2t)$ by the same incoming bound. On the retained set the small-prime estimate at $p\le t$ is $O(\sqrt t\log^2t)=o(t\log t)$. At $p>t$ each child's incoming multipliers sum to at most $(10\log t)^2/\log t$, so this part is $O(s\log t)$. The first inequality in (3) therefore implies $s\gg t$. Applying (2) again, with $\log(2m)=O(\log t)$, now gives $m\gg t^3\log t$. The second inequality in (3) and $s\gg t$ give $m^{2/3}\ll t^2\log^{2/3}t$, so $m\ll t^3\log t$. Finally (2) and (3) give $s\ll t$. This proves $s\asymp t$ and $m\asymp t^3\log t$. In the preceding theorem take $h=\sqrt Q/t$ to recover its three hypotheses exactly.

Thus arbitrary positive-power choices, high composite tails, and arbitrary nonuniform multiplicities cannot exceed $9/4$ **by this specified chain of inequalities**. The rectangle and triangle calculations prove sharpness. This is a restriction on one proof method. The numerical value of Constant 40b, stronger arithmetic input for coupled blocks, and other kinds of auxiliary spaces are untouched by this upper bound.

### A reciprocal stress family that saturates the leading archimedean cost

There is a stronger obstruction than the single Fourier matrix. Fix finitely many distinct positive exponents $n$ and arbitrary integer multiplicities $r_n$. Choose a prime $m$ larger than all the exponents and put $d=2m$. Let the original roots be all solutions of $z^m=w$ or $z^m=w^{-1}$ for $w=e^{i\theta}$. These roots are reciprocal, stable under complex conjugation, and on the unit circle. All powered nodes come from this one original set. Since $(m,n)=1$, their two powered cosets are precisely the roots of $X^m-w^n$ and $X^m-w^{-n}$.

The discriminant modulus of $X^m-u$ is $m^m$ for $|u|=1$, by multiplying its derivative at its roots. The resultant modulus for two cosets $u,v$ is $|u-v|^m$. Applying the confluent product formula shows that
$$
 \log|V|^2=dQ\log m+\sum_{h\ge1}c_h\log|1-e^{ih\theta}|
$$
with finitely many nonnegative coefficients $c_h$. There is no constant frequency in the sum because the signed exponents $\pm n$ are distinct. Each logarithm has integral zero over a full period, as in the circle-average identity below. Away from the finitely many collisions some angle therefore gives $\log|V|^2\ge dQ\log(d/2)$. The exact Gram upper bound differs in its leading $dQ\log d$ scale by a relative $o(1)$ for the profiles just analyzed. This family rules out a fixed fractional saving in that leading term from the simultaneous power geometry and reciprocity alone. The examples generally have nonintegral coefficients, so they place no upper bound on the number-theoretic Constant 40b. The stress script exhibits a rational circle parameter and independently verifies the two-coset formulas by elimination at $d=14$.

## Degree profile and the next obstruction

The table gives lower certificates for $\log M/b(d)$ at power-separated even degrees. Values are rounded **down**. Odd degree units use the nonreciprocal bound. An original polynomial that drops in degree uses its descended certificate. The uniform conclusions follow in every case by the monotone majorant.

| Degree | Lower coefficient |
|---:|---:|
| 4 | 1.03221 |
| 10 | 0.90247 |
| 16 | 0.80954 |
| 44 | 0.70019 |
| 100 | 0.65548 |
| 1,000 | 0.60378 |
| 3,000 | 0.59707 |
| 5,566 | 0.59523589 |
| **5,568** | **0.5952353855181491** |
| 5,570 | 0.59523686 |
| 10,000 | 0.59590 |
| 1,000,000 | 0.61093 |

At degree 5,568 the best log certificate in the bank has $r_1=295$, $S=1001$, $Q=109469$ and $2SH=65435370$. It certifies $\log M\ge0.0092804189337555$. Coefficient one would require more than $0.01559117$. With this particular witness and all other rounded inputs fixed, replacing the discriminant floor $2.1392166264\ldots$ by $5.91149$ would suffice. Reoptimizing across the existing bank for that different objective lowers the sufficient floor to $4.52055$. These figures quantify the size of the missing estimate. They impose no obstruction on the actual Mahler measures. In particular, evaluating many more small-degree polynomials cannot close the gap at this degree. A different joint estimate on powered discriminants and resultants, or a smaller archimedean volume for related blocks, could affect this calculation.

The analytic tail is a second independent issue for a coefficient above one. The coarse prime estimates there certify only the displayed subrange constants. Sharpening that tail alone cannot improve the finite minimum. In the asymptotic model, a proof exceeding $9/4$ would need arithmetic information or a determinant estimate outside the displayed functional.

## Reproduction and adversarial checks

Run the following from the directory containing the two scripts.

~~~sh
python3 verify_r1.py
python3 stress_test_r1.py
python3 verify_r1.py --degrees 5564 5572
~~~

Both scripts use the Python standard library. The verifier embeds the multiplicities and proves every inequality it uses from their integer entries. Floating-point optimization was used to find candidate multiplicities and the short Schur test vectors. The exact replay checks their feasibility directly. Each stress fixture is also embedded. No download or external polynomial table is necessary. The optional degree report gives the log coefficient and its exponential companion in that order. The low-range summary prints its coarse cell minimum before the exceptional cells are checked degree by degree. The exact weakest lower certificates after refinement are $0.5952353855181491$ and $0.5980059664370871$, both in degree 5,568.

The stress test uses one published polynomial at **every even degree from 10 through 44**, beginning with Lehmer’s polynomial and including examples with multiple roots outside the circle. Their coefficients are inputs for tests only. For each fixture the script independently bounds $M$ between $1.17$ and $1.3$ by 11 exact Graeffe squarings. Indeed $G(X)=\prod(X-\alpha_i^{2048})$ has measure $M^{2048}$. Each coefficient is bounded in absolute value by the corresponding binomial coefficient times $M^{2048}$, by expansion of the elementary symmetric function. In the other direction $M(G)^2\le\sum_j|G_j|^2$. To see this, the circle average of $\log|z-a|$ is $\log^+|a|$ by the power series for $\log(1-w)$ and radial limiting at a unit root (equivalently integrate $\log|2\sin(t/2)|$ at its integrable singularity). Apply concavity of log to the circle average of $|G|^2$, then integrate its finite Fourier series. The script compares the actual powered discriminants and resultants, computed by exact elimination, with both sides of the interpolation inequality. [Mossinghoff’s coefficient database](https://github.com/mossinghoff/Mahler-Measure-Database/blob/main/BestByDegree_200.txt)

Separate fixtures test normalized derivative minors at radii below, on, and above one, equality for equally spaced roots, prime-power congruences, direct-composite counterexamples, and collisions under power maps for cyclotomic polynomials and integer perturbations up to degree 128. The nonreciprocal cubic and its odd-degree substitutions test the margin above $0.28$. Fourier configurations reach size 512. The root-independent finite and infinite proofs supply universal coverage beyond these tests.
