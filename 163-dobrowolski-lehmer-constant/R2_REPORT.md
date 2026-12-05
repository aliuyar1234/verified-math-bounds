# Reciprocal pairs and an effective Dobrowolski bound

For a nonzero algebraic number of degree $d\ge2$ which is not a root of unity, put $B(d)=(\log\log d/\log d)^3$. All logarithms are natural. The two rows are independent all-degree certificates.

| Proof | Strict lower bound for `log M` | Strict lower bound for `M − 1` |
|---|---:|---:|
| Elementary, including spherical packing | $0.66012 B(d)$ | $0.66190 B(d)$ |
| Unconditional, including the Dedekind zeta argument below | $0.77622 B(d)$ | $0.77702 B(d)$ |

The second log coefficient is 3.10488 times Voutier's published $1/4$. It improves the R1 coefficient by about 30.4%. At R1's weakest degree, 5,568, it gives **0.88364930**. The all-degree certificate is weaker near $\log d=20$. Neither those degrees nor the finite profiles identify an extremal algebraic number. The calculations establish no optimality or publication-priority claim. [Voutier's theorem](https://arxiv.org/abs/1211.3110)

The improvement comes from using the *same* fact about reciprocal conjugates twice. If many roots lie off the circle, there are many nearly coincident pairs of columns. If few do, the trace field has many real embeddings. Its discriminant then gives a stronger lower bound for the determinant. The proof charges the exact cost of moving between the two cases.

## 1. Reduction and determinant

Use the positive nonincreasing majorant $b(d)=1/20$ for $\log d<3$ and $b(d)=B(d)$ otherwise. Indeed $\log x/x\le1/e$, $e^3>20$, and this function decreases for $x\ge3$. This handles the negative $B(2)$ too. For a primitive integral minimal polynomial with positive leading coefficient $a$, $M=a\prod_i\max(1,|z_i|)$. A nonmonic polynomial or a monic polynomial with nonunit constant term gives $M\ge2$.

For a unit, partition the conjugates by whether their quotient is a root of unity. Galois transitivity makes every class the same size $h$. Its product is $z^h\zeta$ for a representative $z$ and a root of unity $\zeta$. Products from different classes are distinct, since equality would imply torsion quotient. They comprise one integral, nontorsion conjugacy orbit of degree $d/h$, with exactly the original Mahler measure. Descend until $h=1$ and transfer back by monotonicity of $b$. Degree one is immediate. The surviving powers have degree $d$, and different positive exponents have disjoint orbits: $z^a=\sigma(z)^b$ iterated through the order of $\sigma$ implies $a=b$.

For completeness a short bound suffices for nonreciprocal units. Write $P^*=X^d P(1/X)$. The ratio $P(0)P/P^*$ has constant term one and integer Taylor coefficients, and its first nonconstant coefficient has absolute value at least one. No root lies on the circle, since such a root's conjugate inverse would force reciprocity. Replace each interior factor $z-u$ of $P$ by $1-\bar u z$, retaining exterior factors, to get an outer denominator with constant term of modulus $M$ and boundary modulus $|P|$. Normalize signs and divide both numerators by this denominator, multiplying by $M$, to write the ratio as $f/g$, with $f(0)=g(0)=1$ and boundary moduli $M$. Multiplication by either function on analytic polynomials has circle $L^2$ norm at most $M$. Compressing to the constant and the $j$-th monomials gives a triangular matrix with diagonal one and off-diagonal the Taylor coefficient $u_j$. Positivity of $M^2 I-T^*T$ gives $|u_j|\le M-1/M$. The first differing coefficients of $f,g$ differ by at least one, so $2(M-1/M)\ge1$. This already implies both table entries. The verifier also replays R1's stronger rational check. The remaining even-degree orbit is reciprocal.

Write $F_n=\prod_i(X-z_i^n)$. For positive integer multiplicities $r_n$, write $S=\sum r_n, H=\sum n r_n, Q=\sum r_n^2, T=\sum n r_n^2, N=dS, r=r_1$, and $L=\log M$. In the $N$-row determinant $V$, a block at $z$ has columns $\binom tj z^{t-j}$, $0\le j<r_n, 0\le t<N$. Taylor-expanding the ordinary Vandermonde at groups of coalescing points proves the confluent product formula: the leading coefficient from each group is its internal Vandermonde times its divided-derivative columns, and the same internal factors cancel on the product side. Thus
$$
 |V|^2=\prod_n |\operatorname{disc} F_n|^{r_n^2}
 \prod_{m<n}|\operatorname{Res}(F_m,F_n)|^{2r_m r_n}.
$$
All factors are nonzero integers by symmetry and separation of the roots.

For $n=mp^j, j>0$, the resultant is divisible by $p^{d(1+v_p(m))}$. In fact $F_{up^e}\equiv F_{up^{e-1}}\pmod {p^e}$ for integral $u,e\ge1$. The coefficients are signed traces of powers of the exterior powers of the integer companion matrix of $F_1$ raised to $u$. In the trace of the $p^e$-th power of any integer matrix, group the cyclic index words by primitive length $p^a$. Each orbit contributes $p^a w^{p^{e-a}}$, with integral cycle product $w$. The new primitive orbits are multiples of $p^e$; on older orbits the difference from the preceding level is divisible by $p^e$, from $w^{p^k}\equiv w^{p^{k-1}}\bmod p^k$. The latter follows from Fermat's congruence and the binomial theorem by induction. Sum adjacent levels, evaluate the coefficientwise difference at the roots of $F_m$, and take its norm. Denote the guaranteed logarithmic contribution after division by $d$ by $E=2\sum_{n=mp^j} r_m r_n(1+v_p(m))\log p$.

At the point one the block's squared volume is
$$
 G_a(N)=\prod_{j<a}\frac{\binom{N+j}{2j+1}}{\binom{2j}{j}}
       =\frac{N^{a^2}}{J(a)}\prod_{i=1}^{a-1}(1-i^2/N^2)^{a-i},\qquad
 J(a)=\prod_{j<a}(2j+1)((2j)!/j!)^2.
$$
To see this, orthogonalize the functions $\binom tj$ on the $N$ rows with counting measure. The polynomial $D_j=\Delta^j[\binom tj\binom{t-N}j]$ has leading coefficient $\binom{2j}j/j!$. Summation by parts $j$ times, using the zeros at $0,\ldots,j-1,N,\ldots,N+j-1$, proves orthogonality to degrees below $j$. Its inner product with $\binom tj$ is $\sum_t\binom tj\binom{N+j-1-t}j=\binom{N+j}{2j+1}$ by counting a subset by its middle element. The product of the squared orthogonalized norms gives the formula. A block minor on rows $t_i$ scales by $z^{\sum t_i-a(a-1)/2}$, whose power lies between zero and $a(N-a)$. Cauchy–Binet therefore bounds its squared volume by $G_a(N)\max(1,|z|)^{2a(N-a)}$. Projection onto the orthogonal complement of earlier blocks contracts volumes. The logarithmic radial cost of the product of blocks, divided by $d$, is exactly $2(SH-T/d)L$.

## 2. Coupling two blocks on one ray

The reciprocal and complex-conjugate symmetries pair **each exterior root** $z=e^{u+i\theta}$, $u>0$, with $w=1/\bar z=e^{-u+i\theta}$. The pairs are disjoint. Let $f$ be the fraction of all conjugates off the circle. There are $k=fd/2$ such pairs, with $\sum u=L$. Only the exponent-one blocks need to be merged.

For the $2r$ columns at $z,w$, the squared volume has the upper bound
$$
 |z-w|^{2r^2} G_{2r}(N)e^{2ur(N-2r)}.
$$
Here is the determinant detail. An ordinary alternant on rows $t_1<\cdots<t_h$ divided by the ordinary Vandermonde is a symmetric polynomial $s_\lambda$, where $\lambda_j=t_{h+1-j}-(h-j)$. Its coefficients are nonnegative, and its degree in each variable is at most $\lambda_1\le N-h$. For a direct proof, expansion in the last variable gives the branching identity
$$
 s_\lambda(x_1,\ldots,x_h)=\sum_{\lambda_1\ge\mu_1\ge\lambda_2\ge\cdots\ge\mu_{h-1}\ge\lambda_h}
 x_h^{|\lambda|-|\mu|}s_\mu(x_1,\ldots,x_{h-1}).
$$
Indeed multiply by the Vandermonde on the first $h-1$ variables, use multilinearity to sum each previous alternant column over its interlacing interval, then multiply by $\prod_{i<h}(x_i-x_h)$. Each geometric sum telescopes to the difference of the two successive endpoint monomials; subtracting successive columns of the original alternant gives precisely that determinant, up to the common ordering sign. Induction proves positivity. The new exponent is at most $\lambda_1$ by interlacing, and symmetry gives the bound in every variable. On coalescing $r$ variables at each of $z,w$, internal Vandermondes cancel by divided differentiation. The remaining factor is $(w-z)^{r^2}s_\lambda(z,\ldots,w)$. Its modulus is bounded by $|z-w|^{r^2} e^{ur(N-2r)}s_\lambda(1,\ldots,1)$. The latter specialization is the same row minor for the single $2r$-block at one. Summing squares proves the claim.

Since $2\sinh u\le2ue^u$, using the merged estimate preserves the ordinary radial exponent $2ur(N-r)$. Also
$$
 G_{2r}(N)/G_r(N)^2\le (N/C_r)^{2r^2},\qquad
 \log C_r=[\log J(2r)-2\log J(r)]/(2r^2).
$$
This follows term by term from the finite product since its correction for $2r$ is at most its correction for $r$ squared. By the arithmetic-geometric mean on the $k$ positive values of $u$, the merged estimate improves the logarithmic numerator divided by $d$ by at least
$$
 f r^2 \log\frac{f C_r}{4LS}.
$$
At $f=0$ the expression is its continuous value zero. $L>0$ for the surviving units: if all conjugates have modulus one, the powers have bounded integral minimal polynomial coefficients, so two powers share a conjugate and the unit is torsion.

Suppose the degree-normalized log discriminant of **every** $F_n$ is at least $\delta_0-hf$. Then $x\log(x/a)-tx\ge-ae^{t-1}$, obtained by minimization on $x\ge0$, gives the directly computable bound
$$
 L\ \ge \frac{E+\sum_n\log J(r_n)+Q(\delta_0-\log(dS))+g(N)}
 {2(SH-T/d)+4Sr^2 C_r^{-1}\exp(hQ/r^2-1)},\qquad
 g(N)=-\sum_n\sum_{i<r_n,\ i\ge1}(r_n-i)\log(1-i^2/N^2).                 \tag{1}
$$
An ordinary discriminant bound independent of $f$ can instead use the original blocks and omit the extra denominator term entirely.

## 3. The trace field and the elementary discriminant

Put $m=d/2$. The involution $z\mapsto z^{-1}$ is a field automorphism of $K=\mathbb Q(z)$, since $z^{-1}$ is a conjugate contained in $K$. The field $F=\mathbb Q(z+z^{-1})$ has index two by the quadratic equation and this involution. Since $z^n$ has degree $d$, every $z^n+z^{-n}$ generates the same fixed field. Its minimal polynomial $T_n$ satisfies $F_n(X)=X^mT_n(X+X^{-1})$. The pairs on the circle give real embeddings of $F$, so its real proportion is at least $1-f$. Directly multiplying differences between the reciprocal pairs gives
$$
 |\operatorname{disc}F_n|=|\operatorname{disc}T_n|^2|T_n(2)T_n(-2)|.
$$
For two quadratics $X^2-tX+1,X^2-uX+1$ their resultant is $(t-u)^2$; their individual discriminants are $t^2-4$. This proves the formula and shows that any log root-discriminant floor for the trace order applies to $F_n$.

Embed a degree-$m$ order in Euclidean space by the real embeddings and the real and imaginary parts of each complex embedding scaled by $\sqrt2$. In a power basis the covolume is the absolute Vandermonde, or $\sqrt{|\operatorname{disc}T_n|}$, because passing from conjugate rows to scaled real rows preserves its modulus. The norm squared is $\sum_\sigma |\sigma x|^2$. The integral norm and the arithmetic-geometric mean give at least $m$ for nonzero $x$.

There is a stronger estimate in a mostly real field. Take the integer polynomials $P$ and the weights $a_P$ listed in `AUX` in the verifier (divide the integers by 1,000). For $y\ge0$ the following two one-variable inequalities are certified, with logarithmic zeros interpreted by limits:
$$
 y-\sum a_P\log|P(y)|\ge1.725,\qquad
 y-\sum a_P\log\Big(\sum_j |P_j|y^j\Big)\ge-0.340.
$$
On a closed interval $[l,u]\subset[0,32]$, rational interval Horner evaluation bounds each polynomial. Use the largest absolute endpoint of its enclosure and use $l$ in the positive term. Bisect until both inequalities hold. Beyond 32 use $|P(y)|\le y^{\deg P}\sum|P_j|$; the resulting lower bound increases there by differentiation, and its endpoint is checked separately. For a nonexceptional integer $x$ all $P(x^2)$ have nonzero integer norm. Sum the first estimate at real embeddings, the second at the others, with $y=|\sigma x|^2$. The logarithms of the actual norms sum to a nonnegative quantity. The squared length is at least $m h_f$, with $h_f=\max(1,1.725-2.065 f)$.

There are at most $C-1=\sum_P 2\deg P$ exceptional differences in the field. On the countable lattice, connect two points with an exceptional nonzero difference. The maximum degree is at most $C-1$, since the exceptional set is symmetric. Greedy enumeration colors the graph in $C$ colors. In arbitrarily large cubes at least one color has at least $1/C$ of the points, so any upper packing density for a set separated by $\sqrt{m h_f}$ applies, with at most a factor $C$ loss in covolume. Explicitly one may integrate over a cube enlarged by the fixed packing radius and divide by its original volume, then let its side tend to infinity. Boundary terms vanish.

For minimum separation $D_0$, Blichfeldt's weight $(1-2|x|^2/D_0^2)_+$ has translate sum at most one. For the $q$ displacements inside its support, $q\sum|v_i|^2\ge\sum_{i<j}|v_i-v_j|^2\ge q(q-1)D_0^2/2$. Integration gives the lower covolume $V_m(D_0/\sqrt2)^m/(1+m/2)$, with the color factor when needed. Here $V_m=\pi^{m/2}/\Gamma(1+m/2)$, by the Gaussian integral. With $t=m/2$,
$$
 \log\Gamma(t+1)\le t\log t-t+1+\tfrac12\log(m+1).
$$
For integer $t$ use the trapezoid inequality for the concave logarithm on $[1,t]$. For $t=k+1/2,k\ge1$, Cauchy–Schwarz in the gamma integral gives $\Gamma(t+1)\le k!\sqrt{k+1}$, and $t\log t-t-(k\log k-k)\ge\tfrac12\log k$. The case $m=1$ follows directly from $\Gamma(3/2)=\sqrt\pi/2$. The original full-degree uncolored packing also gives the slightly weaker convenient floor $\max(0,1+\log(3.14)-(2+3\log d)/d)$.

### Finite-dimensional spherical improvement

For $m$-dimensional separated points inside a ball of radius $R=D_0/\sqrt{2(1-s)}$, lift each displacement $v$ to $(v,\sqrt{R^2-|v|^2})/R$. On the unit sphere in dimension $D=m+1$ their scalar products are at most $s$. If at most $A$ such points fit, integration gives covolume at least $V_m R^m/(CA)$.

Here are details of the spherical-code estimate used to compute $A$. With uniform probability on the sphere, the scalar product with a fixed pole has density proportional to $(1-t^2)^{(D-3)/2}$, by slicing surface area. Denote the associated orthonormal degree-$j$ polynomial with positive leading term by $p_j$. Its kernel $p_j(u\cdot v)$ is positive semidefinite. Indeed take any orthonormal basis of the restrictions of polynomials of degree at most $j$ orthogonal to the preceding space. Its projection kernel is a sum of basis products, is rotation invariant, and for fixed pole is a polynomial in the scalar product alone. This last assertion follows by averaging monomials in the perpendicular coordinates over rotations: odd moments vanish, and even moments are constants times powers of $1-t^2$. Orthogonality identifies the kernel as $p_j(1)p_j(t)$, using the reproducing property and unit norm. The sign $p_j(1)>0$ also follows from the Rodrigues formula below. Its diagonal is the dimension of that orthogonal layer (integrate the constant diagonal). Consequently $\sum_{j\le k}p_j(1)^2\le\binom{D+k}k$, by counting monomials.

The Jacobi matrix of multiplication by $t$ has zero diagonal by symmetry and positive off-diagonal
$$
 a_j^2=\frac{j(j+D-3)}{(2j+D-2)(2j+D-4)}\quad(j\ge1).
$$
For verification put $b=(D-3)/2$. The polynomial $R_j=(-1)^j(1-t^2)^{-b}(d/dt)^j(1-t^2)^{b+j}$ is orthogonal to lower degrees by parts. Its leading coefficient is $(2b+2j)_{\underline j}$, by differentiating each term or the leading power, and its value at one is $2^j(b+j)_{\underline j}>0$. Its squared norm divided by that leading coefficient is $j!\int_{-1}^1(1-t^2)^{b+j}dt$ up to the common density constant. Taking ratios of consecutive monic squared norms, using $I_c/I_{c-1}=2c/(2c+1)$ by integration by parts, gives the displayed $a_j^2$.

Truncate at degrees $0,\ldots,k$ and let $\eta$ be the largest eigenvalue. Its eigenvector can be chosen strictly positive: taking absolute values increases its Rayleigh quotient and a zero component at the maximum would force its positive-neighbor components to vanish. Write $g=\sum c_jp_j$ for this vector of norm one. Then $(t-\eta)g$ is a positive multiple of $p_{k+1}$. The polynomial $(t-s)g^2$ is the sum of two positive semidefinite kernels for $s<\eta$, since pointwise products of Gram kernels are Gram kernels of tensor products. Its constant component is $\eta-s$, by orthogonality. After subtracting its constant component it is still positive semidefinite: expand any rotationally invariant positive kernel on the finite polynomial space in the orthogonal projection kernels above. Its coefficients are nonnegative because the associated integral operator has nonnegative quadratic form on each layer (approximate the integrals by finite sums). Thus summing over a code of size $A$ gives $(\eta-s)A^2\le A(1-s)g(1)^2$, the off-diagonal terms being nonpositive. Cauchy–Schwarz yields
$$
 A\le \frac{1-s}{\eta-s}\binom{D+k}{k}.
$$

The verifier tries $k=\lceil D/v\rceil$, $v=12,16,20,24$. On the last $w$ coordinates the sine vector with components $\sin(\pi j/(w+1))$ has quotient at least $2\cos(\pi/(w+1))\min a_j$, by the sine addition formula. For all actual $D'\ge D$, write $j_0=1/v-w/D>0$. On the selected band, $a_j^2\ge j_0(1+j_0-3/D)/(1+2/v+2/D)^2$. Use $2\cos u\ge2-u^2$, an integer square-root lower bound, and then subtract a positive rational gap to obtain $s$. With $z=1/v+1/D$, the binomial entropy bound is $\log\binom{D'+k}k\le D'[(1+z)\log(1+z)-z\log z]$. This follows by keeping a single term in the binomial probability expansion at its mean, and the entropy expression increases in $z$. Dividing by the actual dimension $m'=D'-1\ge m$ uses $D'/m'\le D/m$. These operations and the two volume estimates give `packing$m$`, a uniform lower log-discriminant bound above the input dimension for unit squared-length factor one. The error $(2+\log(m+1))/m$ and the color loss $2\log C/m$ decrease there. Insert $log h_f$. Concavity on the line segment $1\le h_f\le1.725$, then the floor at one, gives
$$
 \log h_f\ge \log1.725-\frac{2.065\log1.725}{0.725}f.
$$
This supplies $\delta_0,h$ for the elementary version of (1). All numerical upper bounds on slopes are rounded up.

## 4. An unconditional analytic discriminant with signature

For a field of degree $n$ and $r_1$ real embeddings, we use, for each real $b>0$,
$$
 \frac{\log D}{n}\ \ge\ \gamma+\log(4\pi)+\frac{r_1}{n}
                    -\frac9{b^2}-\frac{3.55b}{n}.                     \tag{2}
$$
Here $D$ is the absolute field discriminant. The proof below derives the required Dedekind zeta facts and the smoothed explicit formula. The numerical estimates use neither prescribed zeros nor a discriminant table. Odlyzko gives the historical development and the distinction between the single-point and test-function bounds. [Odlyzko's survey](https://jtnb.centre-mersenne.org/item/JTNB_1990__2_1_119_0.pdf)

### Lattices, ideals and the functional equation

Here are the algebraic details needed for the analytic argument. The ring of integers $O$ is a full lattice: it contains an integral power basis of the field and lies in its trace-dual lattice, since traces of integral elements are integers. The trace matrix of that basis is nonsingular by separability. The covolume of $O$ in the scaled embedding above is $\sqrt D$. Any nonzero integral ideal contains a nonzero principal ideal and has finite index, denoted by its norm. The ring is Noetherian as an additive subgroup of a finite-rank lattice, is integrally closed by transitivity of integrality, and every nonzero prime is maximal because its quotient is a finite domain.

For clarity, these properties give the ideal arithmetic used here. Every nonzero ideal contains a product of nonzero prime ideals: a maximal counterexample could not be prime, and the two strictly larger ideals obtained by adjoining factors of a product in it would yield such a product. For a maximal ideal $\mathfrak p$, choose $0\ne a\in\mathfrak p$ and a product of maximal ideals in $(a)$ of minimal length. One factor equals $\mathfrak p$, and the product of the other factors contains some $b\notin(a)$. Hence $b/a\in\mathfrak p^{-1}\setminus O$, where inverse means elements taking $\mathfrak p$ into $O$. If $\mathfrak p\mathfrak p^{-1}=\mathfrak p$, multiplication by $b/a$ would preserve a full integral lattice, giving a monic characteristic equation and thus $b/a\in O$. Therefore $\mathfrak p\mathfrak p^{-1}=O$. Dividing an ideal contained in $\mathfrak p$ by $\mathfrak p$ enlarges it strictly, by the same lattice argument, and repeated division terminates. Primality and cancellation prove uniqueness of factorization. Norms multiply: for an invertible ideal $I$, multiplication identifies $I/\mathfrak p I$ as a one-dimensional vector space over $O/\mathfrak p$. Indeed localize at $\mathfrak p$; in an expression $1=\sum a_j b_j$ with $a_j\in I,b_j\in I^{-1}$ some summand is a local unit, so $a_j$ generates $I$ locally. Localization does not change a module killed by $\mathfrak p$. Factoring the second ideal proves multiplicativity, hence it extends to fractional ideals. The principal norm is $|N_{K/\mathbb Q}a|$ by the determinant of multiplication.

For a real place put $n_v=1$, and at a complex pair put $n_v=2$. An ideal $\mathfrak a$ has covolume $\sqrt D\,N\mathfrak a$. A centered rectangular box of sufficiently large constant times this covolume contains a nonzero lattice vector: apply integration modulo the lattice to the half-sized box and subtract two points with the same image. Circumscribed boxes at complex pairs change just a dimension-dependent constant. It follows that $\mathfrak a$ contains $x\ne0$ with $|Nx|\le c_K N\mathfrak a$. Thus $(x)\mathfrak a^{-1}$ represents the inverse class by an integral ideal of bounded index. There are finitely many such ideals, since each subgroup of index $j$ contains $jO$. This proves finiteness of the class group. 

For any positive $T_v$ with $\prod T_v^{n_v}=1$, apply the same box argument to $O$ with side bounds $c_K T_v$. One finds a nonzero $x$ with $|\sigma_v x|\le c_K T_v$, while $|Nx|\ge1$ forces lower bounds $c'_K T_v$ at each place. Only finitely many principal ideals $(x)$ occur by the bounded norms. Fixing generators for them shows that every point of the hyperplane $\sum n_v\log T_v=0$ is within bounded distance of the logarithms of units. These logs form a discrete subgroup, since bounded embeddings contain finitely many lattice points. The subgroup spans the hyperplane by relative density, and a parallelepiped on independent vectors contains only finitely many cosets, giving a bounded fundamental region. The kernel consists of finitely many roots of unity, since all powers of any element in it have bounded embeddings. Denote the kernel size by $w$.

The absolutely convergent ideal sum $\zeta_K(s)$ for $\Re s>1$ has Euler product $\prod_{\mathfrak p}(1-(N\mathfrak p)^{-s})^{-1}$. Indeed factor rational primes in $O$. Norm multiplicativity and $N(p)=p^n$ show that there are at most $n$ primes above $p$, with norms positive powers of $p$. Comparison with $\zeta(\Re s)^n$ gives absolute convergence there, a zero-free half-plane, and the absolutely convergent expansion of $-\zeta'_K/\zeta_K$ with nonnegative prime-power coefficients $\log N\mathfrak p$.

We derive the continuation to avoid taking the explicit formula as an input. For one fractional ideal per class use the covolume-one lattice
$$
 L_{\mathfrak a}=(\sqrt D\, N\mathfrak a)^{-1/n}\sigma(\mathfrak a)
$$
in the real and scaled complex coordinates. Its dual is the coordinatewise complex conjugate of the corresponding normalized lattice for $\mathfrak a^\vee=\mathfrak a^{-1}O^\vee$, where $O^\vee=\{y:\operatorname{Tr}(yO)\subset\mathbb Z\}$. This follows from the trace pairing, invertibility of $\mathfrak a$, and the reciprocal covolumes of dual bases. Duality permutes the ideal classes. Changing a class representative changes the normalized lattice by placewise rotations/reflections and a positive diagonal dilation of determinant one.

Let $\Theta_{\mathfrak a}(t)=\sum_{v\in L_{\mathfrak a}}\exp(-\pi |t v|^2)$, where the matrix $t$ multiplies each local coordinate by its positive $t_v$. Put $T=\prod t_v^{n_v}$ and $t_v=T^{1/n}u_v$. The Gaussian Fourier transform and periodization on the lattice give
$$
 \Theta_{\mathfrak a}(t)=T^{-1}\Theta_{\mathfrak a^\vee}(t^{-1}).
$$
Explicitly, the periodized Gaussian has Fourier coefficients equal to its whole-space Gaussian Fourier transform at each dual vector, by translating fundamental domains. Both Fourier sums converge absolutely. The one-variable transform follows by differentiating its integral and solving the resulting first-order equation, with its mass fixed by the Gaussian integral. Complex conjugation preserves the local norms.

Integrate $\sum_{\mathfrak a}(\Theta_{\mathfrak a}(t)-1)T^s$ against $\prod dt_v/t_v$, modulo unit logarithms. For $\Re s>1$, unfold each nonzero lattice orbit under units. Modulo rotations from units there are $w$ elements per logarithmic orbit position. The $T$-weight is unit invariant. Each $x\in\mathfrak a\setminus\{0\}$ modulo units gives the integral ideal $(x)\mathfrak a^{-1}$ of its inverse class exactly once. The local integral is $\frac12(\pi n_v)^{-n_v s/2}\Gamma(n_v s/2)$ times the inverse $n_v s$ power of the normalized local absolute value. The product of the latter powers is $D^{s/2}(N\mathfrak a)^s/|Nx|^s$. Thus the integral equals a fixed positive multiple of
$$
 \Lambda(s)=D^{s/2}
 [\pi^{-s/2}\Gamma(s/2)]^{r_1}
 [(2\pi)^{-s}\Gamma(s)]^{r_2}\zeta_K(s),\qquad r_1+2r_2=n .
$$
Positive integrands at real $s>1$ justify the unfolding and absolute convergence gives the complex result. No normalization of the unit regulator enters.

Split at $T=1$ and use the displayed theta identity below one. The bounded unit region lets one change $u$ to $u^{-1}$ and the dual ideal to its chosen representative by a translation on the quotient. Up to the same constant the result is
$$
 H(s)+H(1-s)+c\{1/(s-1)-1/s\},
$$
where $H$ is the $T\ge1$ integral and $c>0$ comes from the constant terms. Uniformly on the compact $u$ region, $\Theta-1=O(\exp(-c' T^{2/n}))$ there: a lattice has a positive shortest length, and the number of vectors of length at most $R$ is $O((1+R)^n)$ by disjoint small balls. This proves that $H$ is entire and, on $|s|\le R$, is at most $\exp(O_K((R+2)\log(R+2)))$ by substituting $T^{2/n}$ in the integral. The resulting gamma-size estimate follows, for example, by splitting off half of the exponential and taking the maximum of $v^{nR/2}e^{-c'v/2}$. Consequently $\Lambda(1-s)=\Lambda(s)$, its only poles are the simple poles at zero and one, and $\xi(s)=s(s-1)\Lambda(s)$ is entire with the same growth. The gamma function has no zeros in $\Re s>0$ by Euler's product, derived below. The Euler product and symmetry confine all zeros of $\xi$ to the closed critical strip.

### From the zeros to a positive test

Here is a short factorization justification, including the summation convention. The even entire function $\xi(1/2+z)$ is $z^{2k}h(z^2)$, $h(0)\ne0$. For large $R$, $\log\max_{|v|\le R}|h(v)|=O(R^{0.6})$. The circle mean of $\log|h|$ counts zeros with weights $\log(R/|v_j|)$ plus $\log|h(0)|$: divide out the finite zero factors in the disk and apply the harmonic mean-value theorem to the remaining logarithm. The mean of a single factor follows by integrating the power series for $\log(1-z)$. Comparing $R$ to $2R$ bounds the count by $O(R^{0.6})$. Hence $\sum |v_j|^{-1}<\infty$ and $P(v)=\prod(1-v/v_j)$ converges locally. There are circles of radii $R'\in[R,2R]$ at distance at least one from the moduli of all zeros up to $4R$, by the same count. On each circle the near factors give $\log|P|\ge-O(R^{0.6}\log R)$, while the factors above $4R$ cost $O(R\sum_{|v_j|>4R}1/|v_j|)=O(R^{0.6})$ by dyadic summation. The entire nonvanishing quotient $h/P=e^g$ therefore satisfies $\max\Re g=o(R)$ there. Its nonconstant Taylor coefficients are zero: the positive Fourier integrand $\max\Re g-\Re g$ has mean $\max\Re g-\Re g(0)$ and bounds the coefficient at index $j$ by twice that mean divided by $(R')^j$. This proves the centered Hadamard product. In particular its logarithmic derivative is the locally convergent sum of $1/(s-\rho)$ paired at $\rho,1-\rho$, with the center counted with multiplicity. On the real line $\sigma>1$ each individual real part is positive.

The single-point argument would discard both that positive sum and $-\zeta'_K/\zeta_K(\sigma)$. Substituting $\sigma\downarrow1$ in the *complex-place gamma term* gives only $\log(2\pi)+\gamma$, about 2.415. Recovering the extra $\log2$ uses smoothing; it is important to keep the two arguments distinct.

Take $f_b(x)=e^{-x^2/b^2}$, $F(x)=f_b(x)/\cosh(x/2)$ and $\Phi(s)=\int_{\mathbb R}F(x)e^{(s-1/2)x}dx$. It is entire, satisfies $\Phi(1-s)=\Phi(s)$ and decreases faster than any power of $|\Im s|$ on a fixed vertical strip by repeated integration by parts. On both boundary lines of the critical strip, $\Re\Phi$ is the Fourier transform of the Gaussian $f_b$, which is nonnegative. By the harmonic minimum principle on growing rectangles, $\Re\Phi\ge0$ throughout the strip. This treats unrestricted zero locations.

Write $J(g)=\int_{(2)}\Phi(s)g(s)\,ds/(2\pi i)$. Fourier inversion gives $J(1)=1$ and $J(e^{-su})=e^{-u/2}F(u)$. These inversion identities also follow by inserting a Gaussian convergence factor in the frequency integral and letting its approximate identity converge. The residue theorem and the functional equation yield
$$
 2J(\Lambda'/\Lambda)=\sum_\rho\Phi(\rho)-\Phi(0)-\Phi(1).
$$
For details choose top and bottom edges between heights $T$ and $2T$ at distance at least $T^{-2}$ from the ordinates of all zeros up to height $4T$. Their number is $O(T^{1.2})$ by the centered count. The logarithmic derivative on these edges has polynomial size: the near individual terms are $O(T^2)$ each and the far paired tail is bounded by $O(T\sum_{|v_j|\gg T^2}|v_j|^{-1})$. The horizontal integrals thus vanish. Reflection changes the left vertical line into a second copy of the right integral. The zero sum converges absolutely with this test. The pole sum is $4\int_0^\infty f_b(x)\,dx=2\sqrt\pi\,b$.

To compute the gamma terms one can start from the beta integral $\int_0^1 x^{s-1}(1-x)^k dx=k!/[s(s+1)\cdots(s+k)]$, by parts. After rescaling $x$ it gives $\Gamma(s)=\lim k^s k!/[s(s+1)\cdots(s+k)]$ locally uniformly for $\Re s>0$ by dominated convergence. The corresponding logarithmic product after subtracting the harmonic terms converges normally, proving nonvanishing there. Differentiating gives
$$
 \psi(s)=-\gamma+\int_0^\infty\frac{e^{-x}-e^{-sx}}{1-e^{-x}}\,dx .
$$
Indeed expand the denominator geometrically and integrate each exponential difference, using $\gamma=\lim(H_k-\log k)$. Splitting the same series into even and odd indices gives $\psi(s)=\frac12[\psi(s/2)+\psi((s+1)/2)]+\log2$, since $H_{2k}-H_k\to\log2$. All gamma integrals with $J$ may be interchanged: on the contour the numerator near $x=0$ is bounded by $O((1+|s|)x)$, and $\Phi$ decays rapidly.

After moving the gamma derivatives to the discriminant side, the term per complex embedding is
$$
 \log(2\pi)-J(\psi(s))
 =\gamma+\log(4\pi)-\int_0^\infty\frac{1-f_b(x)}{\sinh x}\,dx .
$$
For $f_b=1$ in the gamma integral the integrand added to $\log(2\pi)+\gamma$ is $1/(e^x+1)$, with integral $\log2$. Subtracting the actual test gives exactly the displayed error. By the duplication identity the *additional* term per real place is
$$
 \tfrac12 J(\psi((s+1)/2)-\psi(s/2))
 =\int_0^\infty \frac{f_b(x)}{2\cosh^2(x/2)}\,dx .
$$
Finally the Euler term $-2J(\zeta'_K/\zeta_K)$ is nonnegative from its absolutely convergent prime-power expansion and $F\ge0$. This proves the explicit lower inequality by discarding it and the nonnegative real parts of the zero terms. Since $1-e^{-x^2/b^2}\le x^2/b^2$, the complex loss is at most $4\sum_{j\ {\rm odd}}j^{-3}/b^2<5/b^2$ (bound the tail from 3 by the integral of $t^{-3}$ from 2). The real integral at $f_b=1$ equals one; its loss is at most $\int_0^\infty2e^{-x}x^2 dx/b^2=4/b^2$. The pole cost is less than $3.55b$. This proves (2).

The field discriminant divides the trace-order discriminant with square index, by a change of integral basis. Apply (2) to $F$ at $n=m$; its real proportion is at least $1-f$. The verifier bounds $\gamma\ge H_{10000}-\log(10001)$ by integral comparison and checks $\gamma+\log(4\pi)>3.108$. It tries the two adjacent integer Gaussian scales at $(5m_0)^{1/3}$ for a lower bound $m_0\le m$. Consequently (1) can use $h=1$ and $\delta_0=4.108-9/b^2-3.55b/m_0$. This is an unconditional analytic result and the elementary row is independent of this section.

## 5. All degrees, including the infinite tail

The verifier uses integers on the grid $U=10^{16}$ and exact rational numbers. To enclose $\log(a/b)$ remove a power of two, reducing to $1\le u\le2$. Put $v=(u-1)/(u+1)$. Integrating the geometric series gives $\log u=2\sum_{j\ge0}v^{2j+1}/(2j+1)$. Round outwards in the first 24 terms; the omitted sum is at most $2(1/3)^{49}/(49(1-1/9))<1/U$. The same procedure encloses $\log2$. A positive exponential lower bound is a downward-rounded Taylor sum; the positive upper bound adds one copy of the last term after term 99, since subsequent term ratios are at most $24/100$. Negative arguments use the reciprocal of a lower bound. Machin's identity follows from the tangent addition law and the quadrant. Alternating arctangent sums give $3.14159<\pi<22/7$.

At any finite log-degree cell $[a,b]$ take $b$ in the negative $-Q\log d$ term and a lower degree from the exponential at $a$ for the discriminant. For decreasing corrections $1/d$ and $g(dS)$ take an upper integer degree, available from powers of two. For $g$ use its entire convergent series with moments $\sum_n\sum_{i<r_n}(r_n-i)i^{2j}$. Its $j$-th term is that moment divided by $j(dS)^{2j}$. Successive term ratios are at most $1/d^2$, so the remaining unrounded sum is less than one grid unit once the stopping test passes. Each retained term is separately rounded down. The exact degree, rather than a cell endpoint, is used for the degree-5,568 ablation. For a lower height $l$, divide by the upper majorant at $a$; to bound $M-1$ use $e^l-1\ge l+l^2/2+l^3/6+l^4/24$ when $l>0$. Strict comparison with the target leaves a rational margin.

The profile constructor tries every prime-power quotient up to its stated exponent cap, then performs five deterministic integer updates. The integer quadruples specify shape parameters rather than measure values. Any multiplicities would be valid: after constructing them, the verifier recomputes the determinant quantities from the integer entries. Finite cells start at $1/2<\log2$, share endpoints, and bisect when the best tested witness misses either threshold. Above $x=\log d=80$, nested prime prefixes of lengths $s_1\le s_2$ with base multiplicity $k$ give $S=k+s_1+s_2$, $Q=k^2+3s_1+s_2$, and $H=k+P_{s_1}+P_{s_2}$ with $P_s=\sum_{i\le s}p_i$. Their guaranteed contribution is $2k(\Theta_{s_1}+\Theta_{s_2})$, $\Theta_s=\sum_{i\le s}\log p_i$. Computing partial sums from an ordinary sieve to 90,000,000 suffices to $x=23000$. Grouping 64 consecutive logarithms by their smallest member rounds down. The elementary uncolored discriminant is already sufficient in this range.

| Range | Verified lower certificate |
|---|---:|
| $1/2\le x\le80$, elementary | 3,125 cells, minimum over accepted cell witnesses 0.6601200543547456 |
| $1/2\le x\le80$, analytic | 3,389 cells, minimum 0.7762200590030439 |
| $80\le x\le23000$ | 0.7771053805824129 |
| Portion from $8192$ to $23000$ | 1.2304350213414941 |
| $y=\log x\ge10$ | 1.0296981200488371 |

The last two rows overlap since $\log(23000)>10$. The table evaluates the reduced degree. For an original degree with $\log d\ge8192$, a descent with log-degree at least 4096 is covered by the additional bridge check from 4096 up to the analytic tail, which also exceeds 1.02969812. A smaller descent has height at least $0.66012\,b(e^{4096})>1.02969812\,b(e^{8192})$, checked with rational log enclosures. Thus the tail coefficient transfers to arbitrary original degrees. Likewise a proper descent from degree 5,568 has degree at most 2,784; the uniform analytic bound there gives $0.77622\,b(2784)>0.88365\,b(5568)$. The finite statistics refer to the first passing witness or the best witness tested when refinement was needed. They do not purport to locate an exact integer-degree minimum.

### Explicit estimates for the primes

Write $\theta(X)=\sum_{p\le X}\log p$, $\psi(X)=\sum_{p^j\le X}\log p$ and $L_0(X)=\log(\lfloor X\rfloor!)$. First $\theta(X)\le2X\log2$. For even $n=2m$, the primes between $m$ and $2m$ divide $\binom{2m}m\le2^{2m}$. For odd $n=2m+1$ use primes above $m+1$ and $\binom{2m+1}m\le2^{2m}$ by symmetry of the row. Induction at integers gives the assertion for real $X$.

Set $T(X)=L_0(X)-L_0(X/2)-L_0(X/3)-L_0(X/5)+L_0(X/30)$. Its weight at a prime power is $g(\lfloor X/p^j\rfloor)$, where $g(n)=n-\lfloor n/2\rfloor-\lfloor n/3\rfloor-\lfloor n/5\rfloor+\lfloor n/30\rfloor$. Check the 30 residues. The weights are zero or one and are one at $1,\ldots,5$, so
$$
 \psi(X)-\psi(X/6)\le T(X)\le\psi(X).
$$
For real $v\ge1$, integral comparison gives $|L_0(v)-v\log v+v|\le1+\log v$: the discrepancy at an integer is between 1 and $1+\log\lfloor v\rfloor$, and the integral over the remaining fraction has size at most $\log v$. Hence $|T(X)-AX|\le5(1+\log X)$ for $X\ge30$, with $A=\log2/2+\log3/3+\log5/5-\log30/30$. For the upper estimate iterate on $X/6$, leaving at most $30\log30$. Thus
$$
 \psi(X)\le(6/5)AX+5(1+\log X)(1+\log X/\log6)+30\log30.
$$
For the lower estimate subtract $\psi(X)-\theta(X)\le2\sqrt X+2X^{1/3}\log X/\log2$. Dividing the errors by $X$ gives decreasing functions for $X\ge10^7$. At that endpoint rational log bounds suffice. Below the endpoint the sieve checks both bounds on blocks of consecutive primes, allowing an entire block's uncertainty at either end. Together these prove
$$
 .918X\le\theta(X)\le1.109X\qquad (X\ge100000).
$$

Partial summation gives $\pi(X)=\theta(X)/\log X+I(X)$, $I(X)=\int_2^X\theta(t)/(t\log^2t)\,dt$. At $X=100000$ the sieve checks $.918X/\log^2X\le I(X)\le .138X/\log X$. The derivatives of these barriers enclose $I'$ thereafter since $.138(\log X-1)\ge1.109$. Thus $\pi(X)\ge .918X(1+1/\log X)/\log X$ and $\pi(X)\le1.247 X/\log X$. With the small-prime integer checks this proves $p_i\ge i\log i/1.247$ for every $i$.

For $i\ge100000$ put $z=\log i$, $X=1.10i(z+\log z-.65)$. Here $X>10^5$, $z>11$ and $\log X\le z+\log z+.32$, since $\log z/z$ decreases and $\log(1.10)+\log11/11<.32$. The denominator $\log X/(1+1/\log X)$ is at most $\log X-1+1/12$. The verifier compares this with $.918(1.10)(z+\log z-.65)$ at the lower endpoint using its positive excess slope. Hence $\pi(X)\ge i$. The same upper bound on $p_i$ is checked at $100\le i<100000$; the first 99 primes sum to less than 55,000.

For $s\ge2,000,000$, $V=\log s$, the following convenient consequences hold:
$$
 \Theta_s\ge s(V+\log V-1.37),\qquad
 P_s\le .551s^2(V+\log V-1.10).
$$
Indeed use $p_i\ge i$ for $i<\sqrt s$. Above that point $\log\log i\ge\log V-2(V-\log i)/V$ by integrating $1/t$ over $[\log i,V]$. Since $\log(s!)\ge sV-s$, the total average loss in the lower bound is at most $1+\log1.247+2/V+\log V/\sqrt s<1.37$. For the upper bound sum the index estimate with $\log\log i\le\log V$, using $\sum_{i\le s}i\log i\le\int_1^s u\log u\,du+s\log s=(s^2/2)V-s^2/4+1/4+sV$. Adding 55,000 bounds the small indices. The combined result is at most
$$
 .55s^2(V+\log V-1.15)+1.1s(V+\tfrac12\log V)+55,001 .
$$
The linear and constant errors divided by $s^2$ decrease above the cutoff, and there are more than $.027s^2$ of slack already from the difference $1.15-1.10$.

### Substitution on the infinite range

Set $t=x/y=e^y/y\ge2200$, $y\ge10$. On each interval $[l,h]$ of width $1/20$ from 10 to 50, and on $[50,\infty)$, choose one of the tested pairs $(b_1,b_2)=(.53,.91),(.44,.82),(.33,.68)$ and take $s_j=\lceil b_j t^2\rceil$. At $y<11$ only the first pair is used; beyond 11 use $t>5000$. Both prefixes meet the two-million cutoff. With $\epsilon=2200^{-2}$ put
$$
 v_j=2-(2\log l-\log b_j)/l,\quad
 D_j=2-(\log l+1.37-\log b_j-\log v_j)/l,\quad
 E_j=2-(\log h-\log(2(b_j+\epsilon))+1.10)/h .
$$
At $h=\infty$ set $E_j=2$. In fact $v_j\le(\log s_j)/y\le2$. Substituting $\log\log s_j=\log y+\log((\log s_j)/y)$ in the two prefix estimates gives $\Theta_{s_j}/(t^2 y)\ge b_jD_j$ and $P_{s_j}/(t^4 y)\le .551(b_j+\epsilon)^2 E_j$. The endpoint choices use the derivative $(1-\log y-c)/y^2$ of $(\log y+c)/y$; the lower- and upper-side correction constants in these intervals make it negative. The same differentiation applies to $(2\log y-\log b_j)/y$.

Put $g=b_1D_1+b_2D_2$, $k=\lceil gt\rceil$, $a=g+1/2200$, $s=b_1+b_2+2\epsilon$, $q=a^2+3b_1+b_2+4\epsilon$. These give $S/t^2\le s+a/2200$, $Q/t^2\le q$, $\log S\le3y$ (here $g<4$, $S<3t^2$), and $k/(t^4 y)<10^{-7}$. Drop the nonnegative discriminant and $J$ terms and enlarge the radial exponent. The normalized determinant bound is at least
$$
 \frac{g^2-\tfrac12 q(1+3/2200)}
 {(s+a/2200)\{\sum_j .551(b_j+\epsilon)^2 E_j+10^{-7}\}} .
$$
Every endpoint is evaluated with outward log bounds. This proves the claimed infinite row. It uses two multiplicities and a finite sieve transition; it does not require the prime number theorem.

### Testing the proposed change of factorial modulus

Replacing 30 by 210 or 2310 does not yield a $.96$ lower coefficient within the following precise program. Allow arbitrary real coefficients $c_q$ on all divisors of $2310$, $c_1=1$, $\sum c_q/q=0$, with $0\le \sum c_q\lfloor n/q\rfloor\le1$ at every residue. Write $w(n)$ for that periodic sum. Its factorial slope is $-\sum c_q\log q/q$. Möbius inversion of $w(n)-w(n-1)=\sum_{q\mid n}c_q$ for $n\mid2310$ gives $|c_q|\le32$, since 2310 is squarefree with five prime factors. Inversion here is just inclusion-exclusion. The verifier supplies signed integer weights $b_n$, and constants $e,F$, scaled by $10^{12}$. For each divisor it approximates $-\log q/q$ by $v_q=\sum b_n\lfloor n/q\rfloor+e/q+F\,1_{q=1}$ (using the rescaled weights). Therefore the slope is at most
$$
 F+\sum_n\max(b_n,0)+32\sum_{q\mid2310}|-\log q/q-v_q|<.922 .
$$
This is an exact rationally enclosed dual certificate and includes modulus 210 by taking zero coefficients. It leaves other factorial identities and wider weight ranges open.

## 6. Ablations at degree 5,568

Each number below is a computed lower certificate. The signature-free analytic figure uses the trace degree and drops the real-place gain. Rows saying “best” use the finite bank. The analytic slope-zero discriminant and the elementary and analytic signature-aware discriminants are quantified separately.

| Estimate | Coefficient, rounded down |
|---|---:|
| R1 witness bank | 0.59523538 |
| R2 bank, ordinary uncolored packing | 0.59558552 |
| Spherical packing on the full-degree order, without signature | 0.60724045 |
| Gaussian analytic discriminant, signature omitted, best | 0.71568805 |
| Trace signature and merged pairs, elementary | **0.66174051** |
| Trace signature and merged pairs, analytic | **0.88364930** |

At this degree the elementary trace floor used is $2.75769016-1.55295705 f$ (intercept rounded down, slope rounded up). The analytic trace floor is $4.06176055-f$. In particular the signature-free Gaussian log root-discriminant floor already exceeds $3.06$. The one-point Stark formula alone cannot deliver that value for arbitrary signatures.

On the best analytic profile $r_1=1024$. All its other positive exponents are primes. Removing all composite nodes therefore gives the same 0.8836493045641059. We also forced each of $4,6,8,9,10,12,14,15,16,25,27,35,49,121$ into that fixed profile, recomputing every prime-power edge. The best single added column gave 0.88352904 at exponent 9. Adding 32 columns instead gave at best 0.87835413, also at 9. This experiment and the finite bank search place no upper bound on arbitrary composite profiles. Starting from the best profile with coarse radial and Gram estimates gives 0.8836425501862317; the exact radial exponent gives 0.8836493045097098, and enclosing the entire Gram product gives 0.8836493045641059.

**Symmetric Laurent comparison.** The trace determinant uses the $D=dS/2$ basis elements $1,C_t(Y)=z^t+z^{-t}$, $1\le t<D$, with $Y=z+z^{-1}$. They are unitriangular against monomials by $C_{t+1}=YC_t-C_{t-1}$. For a representative $|z|=\rho\ge1$, the normalized logarithmic derivative of order $j$ has entry $t^j(z^t+(-1)^j z^{-t})/j!$ for $t\ge1$. Its squared column norm is at most $4\rho^{2(D-1)}D^{2j+1}/[(j!)^2(2j+1)]$, by $\sum_{t<D}t^{2j}\le\int_0^D x^{2j}dx$ (with the constant row included at $j=0$). The derivative change from $Y$ has triangular diagonal $(z-z^{-1})^j$. The product of its absolute values over each orbit is at least one because its square before the $j$-th power is $|T_n(2)T_n(-2)|$. Frobenius congruences descend to $T_n$ by the integral triangular change of coefficients, giving the same arithmetic edge gain per trace degree. On the *same* best analytic multiplicities and with the *same signature-free discriminant*, this direct Laurent column estimate gives 0.53238632 versus 0.67860170 for full blocks. Tests on Lehmer's polynomial and the other 17 fixtures verify the trace discriminants and the square relation for the resultants. A different joint estimate on the Laurent columns could change this comparison.

**Rectangular interpolation and Siegel's lemma.** Let $P_*=\prod F_n^{r_n}$, monic of degree $N$. With $N+e$ coefficient columns, let $R$ be the integer matrix sending a polynomial to its remainder modulo $P_*$, in the monomial bases. The first $N$ columns form the identity, and the jet matrix is $A_{N+e}=A_N R$. Thus
$$
 \det(A_{N+e}A_{N+e}^*)=|\det A_N|^2\det(RR^\mathsf T).
$$
The integral kernel is exactly the span of $P_*,XP_*,\ldots,X^{e-1}P_*$ by monic long division. Its squared covolume is $\det(RR^\mathsf T)$. Indeed write $R=[I,B]$. The kernel has integral basis with matrix $[-B^\mathsf T,I]$, squared Gram determinant $\det(I+B^\mathsf TB)=\det(I+BB^\mathsf T)$ by block elimination. The shifts give another integral basis. Thus square-resultant divisibility cancels in the normalized row lattice used by a short-vector argument. Simply allowing more coefficients and using the unconditional covolume lower bound one gives, with the same coarse Gram comparison, 0.87280579, 0.78489663 and 0.36814364 for row-count factors $1.01,1.10,2$. These factors can be rounded up to integral row counts, which only worsens this comparison. The cube or Euclidean short-vector constant alone supplies no independent nonvanishing evaluation of a multiple of $P_*$. A separately designed Meyer-type extrapolation or a stronger kernel covolume bound remains open. Bombieri also describes an asymptotic refinement using successive minima. [Bombieri’s account](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.656.pdf)

## Reproduction and scope

From the track directory run

~~~sh
python3 -B verify_r2.py
python3 -B stress_test_r2.py
~~~

Both commands use the Python standard library. The three R1 files are preserved. The verifier imports integer-log, sieve, and basic determinant helpers from the local R1 verifier. Profile and dual candidates were designed numerically; their feasibility and every reported target are replayed with integers or fractions. The stress script additionally runs the R1 tests, does exact elimination for all 18 embedded published polynomials of even degrees 10 through 44 including Lehmer's polynomial, and checks reciprocal trace identities, lifted composite resultants, near-pair volume bounds at rational radii, full Gram corrections, the spectral bound, and rectangular kernel covolumes. The polynomial examples play no part in either all-degree proof. [Mossinghoff's original coefficient collection](https://github.com/mossinghoff/Mahler-Measure-Database/blob/main/BestByDegree_200.txt)

The analytic all-degree result clears 0.75. The elementary result clears 0.65. This computation does not establish 0.85 or 1 uniformly; 0.85 is exceeded at the old bottleneck and 1 is exceeded throughout the far tail. Independent mathematical review and any broader priority claim remain open.
