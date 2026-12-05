# Crossing lemmas for independent odd crossings and graphs without short cycles

Round 1 research report · 4 December 2026

**Theorem.** In each entry below, a finite simple graph on $n\ge1$ vertices with $m\ge dn$ edges satisfies
$$
                 X(G)\ \ge\ \frac{m^3}{D n^2}.
$$
Every terminating decimal used as a certificate parameter, threshold or denominator denotes its **exact rational value**. The cubic bounds have no subtractive term. For the weakest odd-crossing variant, even the short argument in §2 gives $D=54$ at $d=6$. The stronger certificate gives $D=39.065$ at $d=100$. It applies to all nine crossing numbers in the table of Almási and Tóth, and improves the benchmark for the five weak variants in their Problem 3.2. The other four versions are $\mathrm{ocr}_*,\mathrm{ocr}_+,\mathrm{pcr}_+$ and $\mathrm{cr}=\mathrm{cr}_+$. The first three have stronger certificates below. [Almási–Tóth, Table 1 and Problem 3.2](https://arxiv.org/html/2610.25465v1)

| Crossing number or class | Reference $D$ at $d$ | Low-density $D$ at $d$ | $D$ at $d=10$ | $D$ at $d=100$ | Coefficient gain at 100 |
|---|---:|---:|---:|---:|---:|
| $\mathrm{ocr}_-,\mathrm{ocr},\mathrm{pcr}_-,\mathrm{pcr},\mathrm{cr}_-$ | $243/4$ at $9/2$ | $60.74999$ at 5, **54 at 6** | **45.54** | **39.065** | 55.510% |
| $\mathrm{ocr}_*,\mathrm{ocr}_+$ | $1323/32$ at $21/4$ | 40.11 at 7 | 38.26 | **36.196** | 14.222% |
| $\mathrm{pcr}_+$ | $2187/64$ at $27/4$ | 33.983 at 9 | 33.811 | **32.693** | 4.524% |
| Bipartite $\mathrm{cr}$ | $16875/1024$ at $75/16$ | 16.4784 at $75/16$ | 16.036 | **15.723** | 4.811% |
| Bipartite, Angelini et al. only | $289/16$ at $17/4$ | 18.060 at $17/4$ | 17.168 | **16.749** | 7.842% over that input |
| Triangle-free $\mathrm{cr}$ | $81/4$ at $9/2$ | **19.879 at $9/2$** | 18.928 | **18.369** | 10.240% |
| $C_4$-free $\mathrm{cr}$ | $114075/6272$ at $195/56$ | 18.181 at $195/56$ | 16.277 | **15.797** | 15.136% |
| Girth at least five, $\mathrm{cr}$ | $11163/800$ at $61/20$ | 13.95321 at $61/20$ | 12.401 | **12.085** | 15.463% |

For the five weak variants the $d=6$ result increases the reference coefficient by exactly $12.5\%$. The gain in the last column is $100(D_{\rm ref}/D-1)$, rounded to three decimal places. The reference coefficient continues to apply on its full original range. Comparing the column at 100 uses the common range $m\ge100n$. The Angelini row isolates the contribution of the older paper. The unrestricted ordinary crossing number already has a published denominator below 27.3. It inherits the weak-variant inequality without setting a new ordinary crossing record. The table uses published geometric inputs only. The separate path construction in §7 strengthens both $C_4$-free rows at $d=100$ to the exact coefficient $3286747/7840000$ (denominator below 2.386). The literature comparison is to the cited primary works, current through the search date. The verifier checks rational certificates. The literature search cannot establish external priority, and Lean formalization is pending. [GD 2026 ordinary crossing lemma](https://doi.org/10.4230/LIPIcs.GD.2026.33)

**The bipartite coefficient already exceeds $1/16$ for $m\ge11n$**, with $D=15.99$ from base I and $(p,k,l)=(.44126,15,21)$.

**Midrange.** The bipartite midrange crossing constant satisfies **$c_b\ge1000/15723>1/16$**. In the definition, take the minimum over bipartite graphs with at least $e$ edges. Along $n\ll e\ll n^2$ the hypothesis $e\ge100n$ holds eventually, so the finite theorem passes directly to the limit. The limit's existence is a consequence of Theorems 5–6 in the work of Czabarka, Reiswig, Székely and Wang (also recorded in Tóth's survey). The supplied file numbered 1906.03893 is a lattice-QCD paper. [Correct midrange paper](https://arxiv.org/abs/1811.08071) · [supplied identifier](https://arxiv.org/abs/1906.03893)

## 1. Drawing assumptions and external inputs

Use a finite simple host $G=(V,E)$ and a symmetric irreflexive relation on $E$. Each related pair has four distinct endpoints. Write $X$ for the number of unordered related pairs. Restriction means literally keeping those pairs whose edges remain. We use closure under **both** edge deletions and vertex deletions. A graph class defined only by closure under induced subgraphs need not have the former property. Each class used here has both.

* For $\mathrm{ocr}_-$, relate independent edges crossing oddly. Deletions preserve their parity in the inherited drawing. Strong Hanani–Tutte says that if the relation is empty the abstract graph is planar, even if adjacent edges cross oddly. Removing one edge from each remaining conflict therefore proves $X\ge m-3n$, or $X\ge m-2n$ for a bipartite host. Euler gives the sharper caps $3(n-2),2(n-2)$ for $n\ge3$. The relation need not record actual crossings at adjacent edges. In any individual drawing its count is bounded by the count of all odd pairs, all independent crossing pairs, or all independent crossing points. Minimizing gives the weak-variant implications in the table. [Tóth, §5.1 and Strong Hanani–Tutte](https://arxiv.org/html/2509.14074v1) · [Pelsmajer–Schaefer–Štefankovič](https://doi.org/10.1137/090765729)
* For $\mathrm{ocr}_*$, use drawings in which each adjacent pair crosses evenly. Every odd pair is independent, and deleting vertices or edges preserves admissibility. A residual drawing of maximum conflict degree one is 1-odd-plane. Almási–Tóth Theorem 1.4 gives $4n-8$ edges for $n\ge3$, with equality for $n\ge12$. The zero-conflict cap is $3n-6$. Thus $X\ge2m-7(n-2)$ at $n\ge3$, and $2m-7n$ at every order. Their proof of Theorem 1.3 gives $32/1323$ at $m\ge21n/4$, although the statement rounds the denominator to 41.4. Drawings admitted by $\mathrm{ocr}_+$ form a subclass. [Almási–Tóth, Theorems 1.3–1.4 and §3](https://arxiv.org/html/2610.25465v1)
* For $\mathrm{pcr}_+$, adjacent crossings are forbidden. A pair that meets many times counts once. Tóth's displayed (10) and (11) give $\mathrm{pcr}\ge4m-18n$ and $\mathrm{pcr}_+\ge4m-18n$. Only the latter is sampled with that seed. The cited partner caps are $3,4,5,6$ in units of $n-2$ at the relevant orders. Ordinary sampling of the printed line gives the exact denominator $2187/64=34.171875$, a stronger comparison than the stated 34.2. [Tóth, equations (10)–(11)](https://arxiv.org/html/2509.14074v1)
* For ordinary $\mathrm{cr}$, start with a crossing-minimal drawing in general position. The usual exchange of initial segments at an adjacent crossing, or of subarcs between repeated crossings, and deletion of closed detours produce a good drawing with neither defect. This is Observation 1 in Tóth's survey. Thus each crossing is one independent pair. Every sampled or edge-deleted drawing is good and has at least as many crossings as its abstract graph's minimum. The drawing used to establish $k$-planarity may be a different drawing. [Tóth, §2](https://arxiv.org/html/2509.14074v1)
* For bipartite graphs, Angelini et al. Lemma 12 states $X\ge3m-17n/2+19$ for simple graphs on $n\ge3$. Their Theorem 10 bounds the bipartite 2-plane density by $7n/2-7$ in its drawing model. Büngener–Pfister Theorem 6 gives $4n-8$ for bipartite 3-planar graphs on $n\ge3$. Their Theorem 15 states $X\ge4m-25n/2+27$ for $n\ge3$, and Theorem 16 gives $1024/16875$ at $m\ge75n/16$. The extra $+2$ over the expressions with $n-2$ comes from the sharper bipartite 1-plane term in those derivations. We use the all-order lines with $n$, including samples with 0, 1 or 2 vertices, for which they hold by simplicity. [Angelini et al., §9](https://arxiv.org/html/1712.09855v1) · [Büngener–Pfister, Theorems 6 and 15–17](https://doi.org/10.4230/LIPIcs.GD.2024.28)

The short-cycle inputs are as follows. In the second column, caps are for successive local crossing numbers starting at zero. $N=n-2$.

| Class | Geometric edge caps used | All-order line printed in the crossing proof | Exact old consequence |
|---|---|---|---|
| Triangle-free | $2N$ for $n\ge3$, $3N$ for $n\ge4$ (Thm 5), $4N$ (Thm 10) | $3m-9n$, proof of Thm 18 | $4/81$, $d=9/2$ |
| $C_4$-free | $15N/7$ for $n\ge4$ (Dowden), $5N/2$ for $n\ge4$ (Thm 6) | $2m-65n/14$, proof of Thm 11 | $6272/114075$, $d=195/56$ |
| Girth at least 5, including forests | planar $5n/3$, 1-planar $12n/5$ (Thm 8) | $2m-61n/15$, proof of Thm 15 | $800/11163$, $d=61/20$ |

Bekos et al. state Theorem 10 without an order cutoff. Its $4(n-2)$ bound includes $n\ge3$; a single edge at $n=2$ needs its elementary exception. Their cap-lifting Theorem 2 is stated for $n\ge4$. The weakened caps with $n$ cover orders 0–3 directly. In the girth-five case Thm 8 actually states $12n/5$, with no $n-2$ offset. Euler's usual face bound $5N/3$ applies to a connected planar graph of girth at least five that contains a cycle (delete hanging trees and then restore them); the path on three vertices illustrates the small forest exception. The all-order $5n/3$ follows componentwise. The triangle-free cap inputs come from Theorems 5 and 10; the proof of Theorem 18 in v1 contains an incorrect theorem cross-reference. [Bekos et al., Theorems 2–18](https://arxiv.org/html/2408.16085v1) · [journal version](https://doi.org/10.7155/jgaa.v29i3.3003) · [Dowden, $n\ge4$](https://arxiv.org/abs/1512.04385)

For completeness, caps $c_i n$ for maximum conflict degrees $i=0,\ldots,r-1$ yield $X\ge r m-(\sum_i c_i)n$: repeatedly delete an edge of maximum current degree. At least $m-c_i n$ deletions have cost at least $i+1$, since the degree maximum decreases and the remaining graph at the first lower degree has at most $c_i n$ edges. Sum these lower bounds, allowing a negative lower bound on a nonnegative count.

## 2. A short proof for the five weak variants

Color the vertices independently with two fair colors and keep bichromatic edges on the original vertex set. Each edge survives with probability $1/2$. Both edges of a counted pair survive with probability $1/4$, since the endpoints are distinct. A global line $X\ge A m-Bn$ for bipartite hosts with the same relation therefore gives **$X\ge 2A m-4Bn$** on general hosts. This transfers an affine line before any density threshold is imposed on the sampled graph.

For independent odd crossings the bipartite line $m-2n$ gives $X\ge2m-8n$. Now retain vertices independently with probability $p=6n/m\le1$. Taking expectations gives $p^4X\ge2p^2m-8pn$, hence $X\ge m^3/(54n^2)$. The full proof of this strict improvement needs only Euler, Strong Hanani–Tutte and these two independent color/sampling calculations. At $d=10,20,50,100$, the refined cut proof below yields respective denominators **45.54, 40.64, 39.29, 39.065**.

## 3. Ordering, shared endpoints and vertex degrees

Suppose $X\ge a m-bn$ on every allowed subdrawing at all orders, with $a,b>0$. For any graph of conflict degree sequence $j_e$ define
$$
 f_a(j)=\frac1{j+1}\sum_{i=0}^j(a-i)_+.
$$
Order edges uniformly, keeping an edge if its number $i_e$ of earlier partners is below $a$. Charge each conflict of the kept drawing $K$ to its later edge. This gives
$$
 a|K|-X_K\ \ge\sum_e(a-i_e)_+ .
$$
Here $|K|$ counts edges. In fact there is an additional vertex term. From $K$ delete all vertices with $a\deg_K(v)<b$. The number of removed edges is at most the sum of their degrees and removing them loses a nonnegative number of conflicts. Applying the affine seed to the remainder gives
$$
 a|K|-X_K+\sum_v(b-a\deg_K(v))_+\le bn.
$$
The degree of a vertex in the input drawing is at least its degree in $K$. Taking expectations over the ordering, the uniform rank of $e$ amongst itself and its partners gives
$$
 \sum_e f_a(j_e)+\sum_v(b-a\deg(v))_+\le bn. \tag{1}
$$
This bound also holds when some vertices are isolated. At $a=1$ the first term is the classical Caro–Wei sum on the conflict graph. Its drawing interpretation is the harmonic crossing lemma. [Ágoston–Pálvölgyi, Lemma 10](https://arxiv.org/html/2006.06285v3)

Retain vertices independently with probability $p>0$. Given that an edge survives, its partners are edges of a simple graph on foreign vertices. Their survival indicators may be dependent. The function $f_a$ is decreasing and discretely convex. Indeed, condition a uniform edge priority on its value $u$; its earlier-neighbor count is binomial. For any convex sequence $g$, the second difference in $j$ of $\mathbb E g(\mathrm{Bin}(j,u))$ is $u^2\mathbb E\Delta^2 g(\mathrm{Bin}(j,u))\ge0$, by coupling two extra trials. Integrate with $g(i)=(a-i)_+$. The same coupling proves monotonicity.

Split every occurrence of a shared foreign vertex into independent Bernoulli copies. At a single split, condition on all other statuses. If $s$ incident edges have their other endpoint present, their original contribution to the count is either 0 or $s$. The new contribution is in $[0,s]$ with the same mean. The secant between the extreme values dominates the convex function at every intermediate integer. Thus splitting only decreases the expectation; $s=0$ gives equality. Repetition produces independent partner-survival trials of probability $p^2$. This splitting acts entirely on random variables.

Define
$$
 F(j)=\mathbb E f_a(\mathrm{Bin}(j,p^2)),\qquad H(l)=\mathbb E (b-a\,\mathrm{Bin}(l,p))_+ .
$$
For the vertex term, conditional on survival of a host vertex, its degree really is binomial because the host is simple. Apply (1) on every sampled subdrawing. Linearity of expectation suffices for the two terms. We obtain
$$
 p^2\sum_e F(j_e)+p\sum_v H(\deg(v))\le bpn. \tag{2}
$$
Both sequences are decreasing and discretely convex by the coupling. Choose integers $k,l\ge0$, $s=F(k)-F(k+1)>0$, $u=H(l)-H(l+1)\ge0$. The extension of a secant through consecutive integers is a lower bound at **all integers**. Use $\sum_ej_e=2X$ and $\sum_v\deg(v)=2m$ in (2). The resulting global line has
$$
 A=\tfrac{k}{2}+\frac{F(k)}{2s}-\frac{u}{ps},\qquad
 B=\frac{b-H(l)-lu}{2ps}. \tag{3}
$$
Dropping the host-degree correction recovers the single-secant ordering argument. Its inclusion gives $D=44.182$ at $d=100$ for the independent odd relation even without taking the bipartite cut. The corresponding uncut result at $d=10$ is $48.03$.

### Closed form from Caro–Wei

Write $b=3$ on general hosts and $b=2$ on bipartite hosts. With $a=1$, dropping $H$ gives $F(j)=[1-(1-p^2)^{j+1}]/[(j+1)p^2]$. As a function of real $j\ge0$, this is convex: integrate $(1-p^2t)^j$ for $0\le t\le1$. Put $R=1+2X/m$ for $m>0$. Jensen gives $bn\ge pm[1-(1-p^2)^R]/(Rp^2)$. For any $\lambda>0$, choose $p^2=\lambda/R$ when $R\ge\lambda$, and use $1-p^2\le e^{-p^2}$. For $R<\lambda$, the $p=1$ bound gives $m/n\le bR$, which also implies the following conclusion:
$$
 X\ \ge\ \frac{(1-e^{-\lambda})^2}{2b^2\lambda}\frac{m^3}{n^2}-\frac m2. \tag{4}
$$
It also holds for $m=0$. At $b=3,\lambda=5/4$ the cubic coefficient exceeds $1/44.198$, as certified by a rational lower partial sum for $e^{5/4}$. Applying (4) with $b=2$ on a fair cut and using $\mathbb E[m_{\rm cut}^3]\ge(m/2)^3$ gives a coefficient above $1/39.288$ with subtraction $m$. The table uses (3) and has no subtractive term.

One can retain Euler's exact offset independently of the host-degree bonus. In the uncut $a=1,b=3$ ordering inequality without $H$, the right side for a sample of order $N$ is $3N-\delta(N)$. Here $\delta(0),\delta(1),\delta(2)=0,3,5$ and $\delta(N)=6$ thereafter. This adds $\mathbb E\delta(\mathrm{Bin}(n,p))/(2p^2s)$ to the lower line obtained by using only the conflict-degree secant. For fixed parameters its numerator is bounded by 6; the stronger **uniform** coefficient in (3) comes from the host-degree term. These two offsets have not been added together.


## 4. Marked replay and the lattice correction

Let $X\ge am-bn$ be an all-order seed and let every allowed drawing of maximum conflict degree at most $r-1$ have at most $cn$ edges. Assume the integer $r\ge a$. Delete an edge with at least $r$ current partners until none remains, marking exactly $r$ partners at each deletion. There are at least $m-cn$ deletions. The marked pairs are distinct: a deleted edge never appears as the partner of an edge deleted later.

Sample vertices with probability $w$. Process centers in the original deletion order, deleting each center if it and all its marked partners survived sampling. Every such partner is still present when needed: it occurs later in the original order or belongs to the final remainder. One triggered center costs one sampled edge and removes at least $r$ conflicts. If $S$ centers trigger, apply the seed to the residual drawing to get $X_{\rm sample}\ge am_{\rm sample}-bn_{\rm sample}+(r-a)S$. The trigger uses at most $2+2r$ vertices, even if partners share endpoints with each other. Thus $\mathbb ES\ge w^{2+2r}(m-cn)$. Each individual conflict survives with probability $w^4$. Dividing the expectation by $w^4$ gives the global line
$$
 A=a/w^2+(r-a)w^{2r-2},\qquad B=b/w^3+c(r-a)w^{2r-2}. \tag{5}
$$
In particular, linearity gives an expected $rw^4$ surviving marks per center before replay, but it does not give $w^4$ for the event that *all* survive. With three disjoint host edges the two-mark event has probability exactly $w^6$. Also, an $r$-mark step needs a cap at local degree $r-1$. A 1-odd-plane cap supports two marks. It supplies no three-mark cap.

For the lattice improvement take an integer $q>0$ with $qa$ integral. At each vertex write $d_v$ for its degree and $x_v$ for the number of counted conflicts having an endpoint there. Set $g_v=x_v-ad_v+b$, $\theta=\{qb\}$. On the lattice $q^{-1}(\mathbb Z+\theta)$ the two points bracketing zero give
$$
 (g_v)_+\ge\theta g_v+q^{-1}\theta(1-\theta).
$$
Independently delete each vertex with $g_v>0$ with probability $t$. If $j$ of a conflict's four endpoints qualify, its hit probability is $1-(1-t)^j\ge jt-L$, where $L=4t-1+(1-t)^4$ bounds the overcount for $0\le j\le4$. The expected number of removed edges is at most $t\sum_{g_v>0}d_v$. Apply the seed to the remainder, add back removed conflicts, and take expectations:
$$
 X\ge am-bn+t\sum_v(g_v)_+-LX .
$$
Since $\sum_v g_v=4X-2am+bn$, we obtain
$$
 J=1-4\theta t+L,\qquad
 A=\frac{a(1-2\theta t)}{J},\qquad
 B=\frac{b-\theta t[b+(1-\theta)/q]}{J}. \tag{6}
$$
The certificates check $J>0$. They use $q=1$ on the unrounded rational intercepts. The gain at the *original* density threshold is strict for bipartite, $C_4$-free, and girth-five graphs, including the Angelini-only route.

Finally, any global $X\ge A m-Bn$ yields, for every $m\ge dn$, the cubic coefficient
$$
 K=\frac{Az-B}{z^3},\qquad z=\min\{d,3B/(2A)\}. \tag{7}
$$
Take one more vertex sample of probability $zn/m$. The formula follows from the one-, two- and four-vertex survival probabilities. The minimum simply chooses the maximizer of the coefficient on $0<z\le d$ for positive $A,B$. This last sampling is what extends each certificate to the entire stated half-line of densities.

## 5. Finite rational witnesses

Here $L(a,b;t)$ denotes (6), and $R(a,b;r,c,w)$ denotes (5). Use the following base lines.

| Base | Global affine line, or construction yielding it |
|---|---|
| O, B | $(1,3)$, $(1,2)$ respectively for all hosts and bipartite hosts with the independent odd relation |
| S | $R(1,3;2,4,1)=(2,7)$ |
| P | $(4,18)$ for positive pair crossings |
| A | $L(3,17/2;1/200)$ |
| I | $L(4,25/2;1/300)$, with $(4,25/2)=R(3,17/2;4,4,1)$ |
| T($w$) | $R(2,5;3,4,w)$ for triangle-free hosts |
| Q | $L(2,65/14;1/120)$ |
| G | $L(2,61/15;1/400)$ |
| Q3 | $R(Q;3,3.929,0.78)$, using $3.929^3>190125/3136$ |

Each triple below gives $(p,k,l)$ for (3), followed by (7). “Direct” applies (7) to the base. For B apply the fair-cut transfer after (3) and before (7). The additional certificates and their full rational parameters are in the verifier.

| Base | Low-density witness in the master table | At $d=10$ | At $d=100$ |
|---|---|---|---|
| O or B | O $(.9,0,9)$ at 5; B direct at 6 | B $(.647,2,9)$ | B $(.06881,255,99)$ |
| S | $(.767,2,13)$ | $(.5564,5,19)$ | $(.05767,552,199)$ |
| P | $(.756,4,18)$ | $(.685,5,19)$ | $(.07083,611,199)$ |
| A | Direct | $(.4463,11,20)$ | $(.04513,1194,199)$ |
| I | Direct | $(.4842,12,20)$ | $(.048974,1272,199)$ |
| T(.87) | Direct | $(.4823,10,20)$ | $(.040693,1088,199)$ on $(2,5)$ |
| Q | Direct | $(.376,12,20)$ | $(.03780,1266,199)$ |
| G | Direct | $(.32762,16,20)$ | $(.032752,1655,199)$ |

Nontrivial three-mark replay yields the triangle-free same-threshold improvement. It also strengthens the $C_4$-free line near $d=4.6$. For the strongest bipartite and starred-odd certificates in the table the last peeling step uses $w=1$. The numerical gain there comes from ordering, vertex-degree pruning and, for bipartite graphs, the lattice correction. As sensitivity checks the verifier also applies fractional replay to the two-mark odd, four-mark bipartite and three-mark girth-five cases. A valid replay need not improve every input at every density.

For a short exact evaluation of (3), set $h=\lfloor a\rfloor$ and $T=(h+1)(a-h/2)$. Up to $h$, $f_a(i)=a-i/2$; from $h$ onward, $f_a(i)=T/(i+1)$. For $Y\sim{\rm Bin}(k,q_0)$,
$$
 \mathbb E[(Y+1)^{-1}]=\frac{1-(1-q_0)^{k+1}}{(k+1)q_0}.
$$
Integrate the binomial polynomial on $[0,1]$ to verify the identity. Substituting it and correcting the first $h$ terms computes $F(k)$ exactly. The largest certificate here uses $k=1655$. The verifier uses exact powers of fractions throughout.

## 6. Consequences for local crossing number

Every $k$-planar graph satisfies $\mathrm{cr}(G)\le km/2$ by counting the two incidences of each crossing in a witnessing drawing. Thus any cubic row $(d,D)$ gives
$$
 m\le n\max\{d,\sqrt{Dk/2}\}.
$$
If $d^2\le2D$, the square-root term suffices for **every integer $k\ge4$**, including graphs below the cubic threshold. The following constants $s$ give $m\le\sqrt{s\,k}\,n$. All coefficients under the radical are exact. The last column uses the $d=100$ certificates.

| Class | Published $s$ | $s$ for every $k\ge4$ | Certificate $(d,D)$ | Stronger $s$ and threshold |
|---|---:|---:|---|---|
| Bipartite | $16875/2048$ | **8.2391** | $(5.7,16.4782)$ | $7.8615$ for $k\ge1273$ |
| Triangle-free | $81/8$ | **9.797** | $(6,19.594)$ | $9.1845$ for $k\ge1089$ |
| $C_4$-free | $114075/12544$ | **8.5885** | $(5.5,17.177)$ | $7.8985$ for $k\ge1267$ |
| Girth at least 5 | $11163/1600$ | **6.569** | $(5,13.138)$ | $6.0425$ for $k\ge1655$ |

The bipartite reference states its density result for $k\ge2$. The Bekos et al. density corollaries 19, 12 and 16 state $n\ge2$ and density thresholds $9/2$, $3.483$ and $3.05$, respectively. The table above holds without an edge threshold. Intermediate improvements follow by substituting the $d=10$ rows into the same maximum. For $C_4$-free graphs and their subclasses there is also a published quartic bound $\mathrm{cr}(G)\ge10^{-8}m^4/n^3$ for $m\ge1000n$. In particular no finite cubic coefficient is a global record if the density threshold may be raised arbitrarily, and $O(k^{1/3})n$ eventually improves the square-root-density exponent. The table compares explicit finite constants and thresholds. [Pach–Spencer–Tóth, Theorem 3.1](https://cims.nyu.edu/~pach/publications/simonovits.pdf)

### Two and three crossings per edge

Bekos et al. Theorems 3 and 4 give the graph crossing-number upper bounds $10(n-2)/3$ and $33(n-2)/5$ respectively for $n\ge2$. Goetze et al. Theorems 1–2 subsequently sharpened the 3-planar comparison to $11(n-2)/2$ for the applicable drawings and explicitly improved all three short-cycle density bounds. The table below includes their actual benchmarks. An entry $h$ means the universal upper bound $m\le hn$. [Bekos et al.](https://arxiv.org/html/2408.16085v1) · [Goetze et al., Theorems 1–2](https://doi.org/10.7155/jgaa.v30i2.3117)

| Class and $k$ | Bekos et al., exact cap divided by $n$ | New using their crossing upper bound | Goetze et al., exact cap divided by $n$ | New using $11n/2$ |
|---|---|---:|---|---:|
| Triangle-free, 3 | $(2673/20)^{1/3}$ | **5.0774** | $(891/8)^{1/3}$ | **4.778** |
| $C_4$-free, 2 | $(190125/3136)^{1/3}$ | **3.92781** | — | — |
| $C_4$-free, 3 | $(3764475/31360)^{1/3}$ | **4.8624** | $(1254825/12544)^{1/3}$ | **4.577** |
| Girth at least 5, 2 | $(11163/240)^{1/3}$ | **3.59614** | — | — |
| Girth at least 5, 3 | $(368379/4000)^{1/3}$ | **4.48** | $(122793/1600)^{1/3}$ | **4.2** |

For a crossing upper bound $Un$, the two inversions used here are as follows.

1. A cubic certificate $(d,D)$ gives $m/n\le\max\{d,(UD)^{1/3}\}$. For the two 2-planar entries use $(3.926,18.179)$ and $(3.596,13.95182)$. For the two girth-five 3-planar entries use $(4.48,13.421)$ and $(4.2,13.465)$. Cubing verifies each cap and its strict improvement over the corresponding reference.
2. Any global affine line $(A,B)$ sampled at $z$ gives $m/n\le(Uz^2+B/z)/A$ without a density threshold. For triangle-free 3-planar graphs use T(.849) at $z=.9191,.9767$ for the older and newer crossing upper bound, respectively. For $C_4$-free 3-planar graphs use Q3 at $z=.9512,1$.

## 7. A separate geometric bound for graphs without a 4-cycle

**Theorem.** For a finite simple $C_4$-free graph, including every graph of girth at least five, put $d=m/n$. For $d\ge4$,
$$
 \mathrm{cr}(G)\ \ge\ L(d)\frac{m^4}{n^3},\qquad
 L(d)=\frac{18}{17689}\left(\frac{13}{8}-\frac1d\right)^3
       -\frac{5}{16d^2}\left(3+\frac1d\right). \tag{8}
$$
In particular, at **$m\ge100n$**, one has
$$
 \mathrm{cr}(G)\ \ge\ \frac{3286747}{784000000}\frac{m^4}{n^3}
 \ \ge\ \frac{3286747}{7840000}\frac{m^3}{n^2}.
$$
The cubic denominator is less than **2.386**. Here the gain over the two old cubic coefficients at the same density is over 662% for $C_4$-free graphs and over 484% for girth at least five. This stronger result uses a geometric construction beyond the finite-relation arguments of §§2–5. The quartic exponent and the length-two path method are classical. The calculation below supplies an explicit range and coefficient by controlling the degrees of split vertices and the number of paths in the same calculation. [Pach–Spencer–Tóth, Theorem 3.1](https://cims.nyu.edu/~pach/publications/simonovits.pdf) · [Székely, path construction and its two sources of crossings](https://people.math.sc.edu/laszlo/geombimi.pdf)

**Path counting.** Take a good minimum-crossing drawing and put $\Delta=\lceil3d\rceil$. At every original vertex of degree $h$, divide its cyclic incidence list into $\lfloor h/\Delta\rfloor$ full consecutive blocks of size $\Delta$ and one residual block of size $h\bmod\Delta$. Keep a vertex for the residual block even when it is empty. Replace the old star, inside a small disk, by separate stars for its blocks. Place each new center near the boundary interval of its own block and draw its spokes inside a disjoint neighborhood of that interval. A sole block can use the entire disk. An empty residual vertex can be placed in free space. This introduces no crossing. The resulting graph $G'$ is simple. A 4-cycle in it would map to a closed trail of four **distinct** original edges in $G$. In a loopless simple graph such a trail must be a 4-cycle.

Write $cn$ for the number of full blocks, so $G'$ has $n'=(1+c)n$ vertices and still $m$ edges. Form $H$ on these $n'$ vertices with one edge for each unordered two-edge path in $G'$, joining its ends. There are no loops. Two paths with the same ends and different middle vertices would give a 4-cycle. Thus $H$ is simple, including when a path's ends are adjacent in $G'$; the original single edge is not a two-edge path. Write $h_H=|E(H)|$. The $n$ residual degrees have sum $2m-cn\Delta$. Cauchy–Schwarz on their squares gives
$$
 \frac{2(h_H+m)}{n}\ge c\Delta^2+(2d-c\Delta)^2
 \ge d^2(4-3c+9c^2).
$$
For the second inequality put $r=\Delta/d\ge3$. The expansion is $4+c(r^2-4r)+c^2r^2$, increasing in $r\ge3$. Now
$$
 4-3c+9c^2-\frac{13}{4}(1+2c/3)
   =9c^2-\frac{31}{6}c+\frac34>0 .
$$
The discriminant is $-11/36$. Therefore $h_H\ge n(13d^2/8-d)(1+2c/3)$. Since $(1+2c/3)^3\ge(1+c)^2$,
$$
 \frac{h_H^3}{(n')^2}\ge n(13d^2/8-d)^3 .
$$
Also $h_H/n'\ge(2/3)(13d^2/8-d)\ge7.39$ for $d\ge4$. The exact ordinary crossing coefficient $648/17689$ therefore applies to $H$. [Büngener–Franz–Kaufmann–Pfister, Theorem 17 and its proof](https://doi.org/10.4230/LIPIcs.GD.2026.33)

**Drawing the paths.** Use disjoint vertex disks, crossing disks, and narrow connecting strips along the original edges of $G'$. In each edge strip run a parallel strand for each two-edge path using that edge, with the same strand order transported along the strip. The load on $uv$ is $\deg(u)+\deg(v)-2\le2(\Delta-1)$. At each original crossing run the two bundles across one another. The crossing disks therefore contribute at most $4(\Delta-1)^2\mathrm{cr}(G)$ crossings in total.

In a vertex disk at $v$ give every strand a distinct port. A middle occurrence of $v$ connects its two ports by a straight chord. An endpoint occurrence joins its port to a single generic interior point representing $v$ by a straight segment. These segments have pairwise disjoint interiors. Let $s=\deg_{G'}(v)$. There are $M=\binom{s}{2}\le s(\Delta-1)/2$ middle chords and $P=\sum_{u\sim v}(\deg(u)-1)\le s(\Delta-1)$ endpoint segments. At most $\binom{M}{2}+MP\le(5/8)s^2(\Delta-1)^2$ crossings occur there. Ports can be perturbed preserving cyclic order to ensure general position, and the interior point avoids all chords. Each chord or endpoint segment intersects any other relevant segment at most once. Since $\sum s^2\le2m\Delta$, this construction gives
$$
 \mathrm{cr}(H)\le 4(\Delta-1)^2\mathrm{cr}(G)
                   +\tfrac54m\Delta(\Delta-1)^2 .
$$
Combining the last two bounds, dividing by $4(\Delta-1)^2$, and using $\Delta-1<3d$ and $\Delta\le3d+1$ proves (8).

For $d\ge4$ the positive term of $L(d)$ increases and the quantity subtracted decreases. The following exact rational roundings work on **every** indicated half-line.

| Minimum $m/n$ | Quartic coefficient at least | Corresponding pure cubic coefficient at least |
|---:|---:|---:|
| 25 | $1/395$ | $5/79$ |
| 30 | $1/328$ | $15/164$ |
| 40 | $1/280$ | $1/7$ |
| 50 | $1/262$ | $25/131$ |
| 100 | $3286747/784000000$ | $3286747/7840000$ |

In particular the new geometric estimate gives $m\le(395k/2)^{1/3}n$ for every $k\ge80$, and $m\le(164k)^{1/3}n$ for every $k\ge165$, in both classes. Combine $\mathrm{cr}(G)\le km/2$ with the quartic row above the threshold, and compare the threshold to the cube root below it. All the $\sqrt{k}$ bounds in §6 remain independently available. The quartic exponent is a published result; these are finite numerical certificates for the stated ranges.

## 8. Scope and verification

Sections 1–6 use existing geometric inputs exclusively. Section 7 proves its additional geometric estimate separately. The strongest starred-odd result depends on the public October 2026 preprint; the weak-odd theorem uses the classical Strong Hanani–Tutte theorem alone as its topological input, together with Euler's planar caps. The random cut, ordering, pruning, lattice adjustment and replay are finite probabilistic arguments. Their natural formalization interface consists of finite vertex/edge sets, four-endpoint conflicts, restriction, and the asserted caps or global lines. This round contains no Lean proof or new discharging theorem.

The calculations establish $1/36.196$ for the stronger odd variants, $1/15.723$ for bipartite graphs and $1/18.369$ for triangle-free graphs. The proposed denominators 35, 15.5, and 18, respectively, require further work. The bipartite 4-planar consequence here is $m\le\sqrt{32.9564}\,n$. A cap below $5(n-2)$ remains unproved here. Euler and degree totals alone admit the following formal data at $m=5(n-2)$. With $N=n-2$, put $X=10N$ and four crossings per edge. The planarization totals are $11N+2$ vertices, $25N$ segments, $14N$ faces, and $50N$ face-side incidences. The face counts can be $6N$ triangular and $8N$ quadrangular faces. They accommodate $10N$ original corner occurrences with no all-original triangle, by giving zero original corners to triangles, one to $6N$ squares and two opposite corners to $2N$ squares. This is a feasibility check of the counting equations. Geometric realizability of those data is a separate question. A stronger cap requires additional restrictions on which faces can occur together. [Büngener–Pfister, §6](https://doi.org/10.4230/LIPIcs.GD.2024.28)

Run **python3 -B verify_r1.py**. Besides the rational certificates, the script enumerates all 1,024 possible partner graphs on five foreign vertices, all 1,536 combinations of an edge order and a four-vertex conflict graph at each of two slopes, and 40 structured or seeded-random hosts. On each host it derives admissible seeds and caps by exhaustive edge restriction, then checks every vertex mask, replay order, color cut and lattice deletion expectation. For the path construction it also checks the split degrees, simplicity, strand loads and disk-count inequalities on every labelled $C_4$-free graph on five vertices and on larger examples. The dense drawing checks include convex complete graphs, complete bipartite graphs and the square-free bipartite incidence graph of points and nonvertical lines over the field of order 211, at density $105.5$. The universal claims follow from the proofs in §§1–7.

**Local source locations.** The exact definitions, thresholds and displayed lines can be checked in the downloaded texts. The GD 2024 bipartite paper and the corrected midrange reference were checked in the linked primary sources because their full papers are absent from the reference folder.

- [Odd variants and prior thresholds](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2610.25465v1.txt:370), [1-odd cap](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2610.25465v1.txt:434), [exact cubic coefficient](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2610.25465v1.txt:1015).
- [Strong Hanani–Tutte](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2509.14074v1.txt:1776), [pair-crossing lines](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2509.14074v1.txt:1865).
- [Bipartite Lemma 12 and Theorem 11](/Users/user/Developer/math/155-crossing-lemma-variants/refs/1712.09855v1.txt:1676).
- [Triangle-free 1-plane cap](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2408.16085v1.txt:550), [girth-five cap](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2408.16085v1.txt:734), [triangle-free 2-plane cap](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2408.16085v1.txt:800), [square-free seed](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2408.16085v1.txt:916), [girth-five seed](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2408.16085v1.txt:1034), [triangle-free seed](/Users/user/Developer/math/155-crossing-lemma-variants/refs/2408.16085v1.txt:1156).
