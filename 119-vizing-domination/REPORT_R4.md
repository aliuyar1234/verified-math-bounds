# Round 4. Domination in Cartesian products

## Scope

For all finite simple graphs \(G,H\), the exact certificate proves
\[
\gamma(G\square H)\ \ge\ \frac{1397}{2000}\,\gamma(G)\gamma(H)
   =0.6985\,\gamma(G)\gamma(H).
\]
The gain over Round 3 is \(1/200=0.005\), and the gain over \(2/3\) is \(191/6000\). The proof removes both Round 3 obstructions. A row now carries the same incidence and token counts into every inequality for its bin, including the lowest bin. Disjoint copies combine exact rectangle exclusions at four different token ratios.

The milestone does hold on a large part of the domain. Write \(p_F=\rho(F)/\gamma(F)\), where \(\rho(F)\) is the maximum number of vertices having pairwise disjoint closed neighborhoods. The same certificate proves
\[
\gamma(G\square H)\ge\tfrac{7}{10}\gamma(G)\gamma(H)
\quad\text{if}\quad
\min(p_G,p_H)\ge\tfrac{3}{20}\quad\text{or}\quad
\max(p_G,p_H)\ge\tfrac{1}{6}.
\]
This includes the entire old bottleneck at packing ratios \(11/50\). A pair falling below \(7/10\) would have to have both packing ratios below \(1/6\) and at least one below \(3/20\).

At \(x=y=7/50\), the five-layer scalar system with all eight additional covering ranks, both residual covers, actual missed-set bounds, local second moments, products of row slacks and the capacity-three and capacity-four bin constraints admits an exact rational assignment at \(6999/10000=0.6999\). The gap above the certified coefficient is \(7/5000=0.0014\). A second rational assignment at the same packing ratios attains the requested slice \(t=7/10\) in the same system. Thus a direct fixed-slice contradiction at the milestone would require additional graph information. Whether a graph realizes it, and whether the graph coefficient reaches \(7/10\), remain separate questions.

## Counts from a product dominating set

All graphs are finite, undirected and simple. An empty factor is immediate. Write \(k=\gamma(G),\ l=\gamma(H),\ M=kl\), and let \(t=|D|/M\) for a dominating set \(D\) in the Cartesian product. A packing has disjoint closed neighborhoods. Write \(x=\rho(G)/k, y=\rho(H)/l\). We use both orientations. In the following, normalized row coordinates are divided by \(l\). For a function on rows put \([v]=\sum_g v_g/k\). Thus \([uv]\) is a second moment of row coordinates, while \([d]=t\) for \(d_g=|D_g|/l\).

Choose a maximum packing \(P\) of \(H\). Its three column classes are \(P,N[P]\setminus P,W=V(H)\setminus N[P]\). The normalized token counts in one row are \(a,b,w\) in this order. Use \(a_*,b_*,w_*\) for their global totals when ambiguity is possible. Cover \(W\) by a minimum set of \(fl\) centers, assigning one part to each center. A part is touched by the rows \(T_i\) having a token in that part. Its residual is \(R_i=V(G)\setminus N[T_i]\). Put \(z=y+f-1\). This lies in \([0,y]\) since adding \(P\) to the minimum residual cover dominates \(H\).

In one row let \(v=\#\{i:g\in T_i\}/l\), \(m=\#\{i:g\in R_i\}/l\), \(o=w-v\), and \(C=b+w-m\). Each residual part at that row is completely dominated by its own noncenter tokens. Those tokens together with the original centers of the other parts cover \(W\), proving \(C\ge0\). Put \(d'=a+b-\#\{h\in P:D_g\cap N[h]\ne\varnothing\}/l\). In particular \(u=b-d'\) counts the distinct occupied blocks without a center token, divided by \(l\). We have \(a+u\le y\), \(m+v\le f\), and \(2w+b\le f+C+o\).

For each packed column \(h\) let \(Z_h=D^h\) and \(S_h=V(G)\setminus N[Z_h]\). Every member of \(S_h\) has an own-row token in the open part of the block. Among the isolated vertices of \(G[S_h]\), repeatedly pair vertices with a common dominator. The survivors \(X_h\) form a packing. Each nontrivial component of \(G[S_h]\) is dominated by the smaller color class of a spanning tree. Consequently \(2k\le2|Z_h|+|S_h|+|X_h|\). Define \(j=\#\{h:g\in X_h\}/l\), \(s_0=\#\{h:g\in S_h\}/l\), \(I=[j]\), and \(J=[jd]\). Always \(0\le j\le s_0\le u\). We apply the same isolated-vertex construction inside \(R_i\), calling the packing \(Y_i^0\) and its normalized row frequency \(\eta\).

The inherited core construction on each \(R_i\) removes whole neighborhood intersections of size at least five, then of size four. The respective remaining indicators give capacities four and three. On the latter remainder maximize a vertex weight bounded by one with neighborhood capacity two. The resulting nested aggregate row weights, divided by \(l\), are \(p_2\le p_3\le p_4\le m\). Write \(\delta_q=m-p_q\). Removing a maximum collection of disjoint triples from the rank-three remainder and pairing until there is no pair with a common dominator gives another packing \(Y_i\), with frequency \(Y\le p_3\). Applying the capacity-two construction inside the packed-column residuals \(S_h\) gives the block weight \(v_b\le s_0\). The optimum half-capped weight \(\mu\) on a factor has values in \([0,1/2]\) and neighborhood capacity one. Its normalized mass is \(\psi\). For a specified demand use \(\Phi\) for the corresponding unnormalized optimum. All inherited slope estimates below use
\[
 \gamma_F(U)\le |U|/K+\rho_F(U)/2+c_K\Phi_F(U).
\]
The proof and the eight rational pairs \((K,c_K)\) are proved in Section 2 of the mathematical appendix below. A missed cell in a row must have a token in its own column in an open neighboring row. In particular the normalized number of full misses in row \(g\) is at least \(K(1-y/2-c_K\psi_H-d_g)\). For misses in \(W\) the corresponding bound is \(K(f-\rho_H(W)/(2l)-c_K\Phi_H(W)/l-b_g-w_g)\). This follows by adding the row's own useful tokens to a minimum cover of its missed demand. The local optimum on the missed subset may replace the displayed full or residual optimum.

## Five incidence inequalities on any set of rows

Call an occurrence \(g\in X_h\) good if its row dominates the entire block \(N[h]\). Let \(e_g\) be the number of other occurrences in the row divided by \(l\). The noncenter tokens of that row cover its residual parts and every good block. The other packed centers and the cover centers of all other parts complete a dominating set of \(H\). No other packed center has a neighbor in the block under consideration. It follows that \(j\le z+C+e_g\).

For any row set \(S\), write \([v]_S\) for its partial sum and put \(L=(1+y+z)/2\). The five pointwise bounds below can therefore be used on *every* bin, including bins with no finite bound on their normalized number of rows. In this display the symbols are row coordinates.
\[
\begin{aligned}
 jw&\le fj+yo,\\
 ja&\le za+y(C+e_g),\\
 jb&\le zb+y(C+e_g)+(y-z)d',\\
 jw&\le zw+f(C+e_g)+(y-z)o,\\
 jd&\le zd+L(C+e_g)+y(o+d')/2.
\end{aligned}
\]
For the first line use \(w=v+o\), \(v\le f\), \(j\le y\). For the second multiply the exchange bound by \(a\le y\). For the third multiply it by \(u=b-d'\le y\) and use \(j d'\le y d'\). For the fourth use \(v=w-o\le f\). For the final line set \(d_0=\max(0,d-(o+d')/2)\). The inequalities above give \(2d\le1+z+a+C+o+d'\). Since \(a+j\le y\), this implies \(d_0\le L+(C-j)/2\). When \(C\ge j\), \(d_0j\le Lj+(C-j)j/2\le LC\). When \(C<j\), \(d_0\le L\) and \(j-z\le C+e_g\). Adding back the two repetition terms proves the last line. All upper endpoints used in a box belong to nonnegative coefficients or nonnegative row masses.

There is an additional distinction between packed centers and the open part of each block. Let \(U\) be the columns missed by a row. Exactly \((y-a-u)l\) packed centers are in \(U\). Among the \(ul\) occupied blocks without center tokens, at most \((z+C)l\) are completely dominated by the row. This is the same cover exchange, now applied to *all* completely covered blocks without a center token. Each of the remaining blocks misses an open vertex. Consequently \(|U\setminus W|/l\) is at least both \(y-a-u\) and \(y-z-a-C\). This is compatible with every leftover-only row estimate.

## Isolation and shared token moments

For one residual \(S_h\), no open neighbor of an isolated survivor can belong to \(S_h\). Its open neighbors also avoid \(Z_h\). Any vertex sees at most one survivor for that column. The very same reasoning applies to \(Y_i^0\), with \(R_i,T_i\) in place of \(S_h,Z_h\). Hence
\[
 \sum_{a\in N(g)}j_a\le y-a_g-(s_0)_g,\qquad
 \sum_{a\in N(g)}\eta_a\le f-v_g-m_g.
\]
Here subscripts on \(j,\eta\) denote vertex indices. Multiplication by any token type followed by interchanging two finite sums gives the open-neighbor budgets. Since \(v_b\le s_0\) and \(p_q\le m\), these accessible quantities may replace the residual weights being subtracted. For the residual core the closed load is at most \(q(f-v_g)-(q-1)\eta_g\). The block core has closed load at most \(2(y-a_g)-j_g\). Both follow by bounding each part separately and using load at most one when the vertex itself is an isolated survivor. For \(Y\) the closed load is at most \(f-v_g\). The standard integer residual cover consists of \(w_g+u_g^*\) with \(0\le u_g^*\le b_g\), \([u^*]\le A\), and closed load at least \(1-y\) at every row. Multiplying by \(j\) or \(\eta\) and using the strengthened *closed* loads yields the residual-cover versions in the code. The terms subtracted on \(u^*\) may be dropped because \(a+s_0-j\ge0\) and \(v+m-\eta\ge0\).

The same open-block tokens occur in two core calculations. For example, on any row set
\[
 [p_q b]\le [v_b(b+w)]+f[b-v_b],\qquad
 [p_q b]\le [j(b+w)]+f[b-j].
\]
Indeed \(p_q\le b+w\), and the rest of the nonnegative weight \(b-v_b\) or \(b-j\) sees \(p_q\le f\). A useful second estimate is \(2[p_q b]\le(f+y)[b]-y[j]+[jb]+2f[d']+y[o]\). To prove it multiply \(2p_q\le f+u+d'+o\) by \(u\le y\), and bound the contribution of the remaining \(d'\) to \(2p_qb\) by \(2fd'\). Use \(u^2\le yu-yj+uj\), which is \((u-j)(y-u)\ge0\), and cancel the available \((f+y)d'\) when replacing \(u\) by \(b\). The stated bound is weaker than this calculation. Also \(2p_q\le1+z+o+d'\). For a token type \(c=c_0+e_c\) with \(c_0\le c_{\max}\), truncating at \((1+z)/2\) gives the three code bounds with error \(c_{\max}(o+d')/2+(f-(1+z)/2)_+ e_c\). Use \((c_{\max},e_c)=(y,0),(y,d'),(f,o)\).

The moment variables in `r4_moments.py` have the literal values \([uv]\) for the row coordinates in its `mass` dictionary and the error coordinates \(C,d',o,e_g,\delta_2,\delta_3,\delta_4\). Thus \([p_q u]+[p_qd']=[p_qb]\), and similarly for the other types. All the equality rows follow by multiplying \(p_q+C+\delta_q=u+v+d'+o\) by the displayed nonnegative weights. The inequalities multiply the coordinate bounds above by such weights or use the nonnegativity of a product of two slacks. Every square inequality is \([(a-kb)^2]\ge0\) at its stated rational \(k\). The earlier bad-incidence budgets apply since a bad isolated occurrence requires a distinct open token outside the residual (one witness per survivor per block). In particular \([e_g]\le\min(2A,B-F_0-[d'])\), with \(F_0=xy-I\). The per-bin Cauchy rows use \([j^2]\le[jb]\), \([v^2]\le[vw]\), \([a^2]\le y[a]\) and \([jw]-y[o]\le[jv]\). On a bin with row mass \(N\), \(N[jb]\ge[j]^2\). The program uses rational tangents, so it never divides by a zero mass.

## Open-neighbor requirements in separate bins

Partition each of the packed-center, open-block, and leftover row classes by the value of \(p_2\). For a nonnegative row weight \(u\) in one bin and a column demand \(E\) (the full factor or its leftover), let \(M_E(u)=[u\,|E\setminus N[D_g]|/l]\). Write \(P_{E^+}(u)\) for the corresponding weighted tokens in the row at columns that can dominate \(E\). For the full factor all columns are usable, and for the leftover the packed centers are excluded. Before summation, the local covering estimate in Section 2 gives
\[
 M_E(u)+K P_{E^+}(u)\ \ge\ K\{\gamma_H(E)/l-\rho_H(E)/(2l)\}[u]-Kc_K V_E(u).
\]
For full demand one may take \(V_E(u)=\psi_H[u]\). For leftover demand take the weighted sum of the half-capped optimum of the actually missed subset, divided by \(l\) inside the bracket. Its sum over bins is at most \((\Phi_H(W)/l)[u]\), and is exactly the inherited conditional moment for \(u=\mu,p_2\) when that moment is used. Each bin satisfies every slope independently and its actual missed count is nonnegative. It is also bounded by its weighted open-neighbor token supply of the appropriate type. Thus the sum of the nonnegative requirements can be tested against a common supply and, for the full half-capped weight, against the demand variable in the two-direction inequality. Using an upper endpoint for a subtracted packing term or a lower endpoint for the required cover weakens the lower bound. No maximization of a nonlinear expression is required.

For \(u=j,\eta,Y,v_b,p_2,\mu\), the partial moments of each token type sum to the corresponding global moments. If the bin is \([a_0,a_1]\), use \(a_0[u]\le[(b+w)u]\le a_1[u]+\|u\|_\infty[C+\delta_2]\). For \(u=\eta,Y\), we have \(u\le p_2+\delta_2\); for \(v_b\) use \(v_b\le b-d'\). Multiplication by a token type and truncation of its repetitions yield the bin comparisons in the code. Each open requirement has an upper bound \(2t\) on the tested slice because its row weight has open-neighborhood capacity at most two.

Write \(P_G,B_G,W_G\) for the three row classes. The open neighborhood of a vertex in \(P_G\) lies entirely in \(B_G\). No row in \(P_G\) can supply an open neighbor in \(P_G\cup W_G\). A token in a boundary row sees just one packed center. These observations justify the separate supply bounds on demands in \(P_G\) and in \(P_G\cup W_G\), for each token type. More explicitly, on token rows in a class \(L\) the available weighted open supply is bounded by the token sum times the neighborhood capacity less its own moment. For \(p_2\) one may also subtract twice the token's \(v\) moment, and for the full demand ignore all but the part on leftover tokens. For \(j\) the subtracted \(s_0\) dominates \(j\). All the stated bounds therefore hold for the same actual missed sets.

## What the packed row neighborhoods prohibit

Denote the table of token masses in the three row and column classes by \(d_{ij}\), writing \(a,b,w\) for the class names. Put \(M_a=[m]_{P_G}=d_{ab}+d_{aw}-[C]_{P_G}\) and \(Z_a=[v]_{P_G}=d_{aw}-[o]_{P_G}\). Disjointness of the packed neighborhoods and the isolation inequalities above give
\[
 [j]_{B_G}\le xy-d_{aa}-[s_0]_{P_G},\qquad
 [\eta]_{B_G}\le xf-Z_a-M_a .
\]
Also \([j]_{B_G}\le d_{ba}\). Indeed, if \(g\in X_h\cap B_G\) has packed neighbor \(p\), then \(p\notin S_h\cup Z_h\). There is a token in column \(h\) at an open neighbor of \(p\). For a fixed \(h\), different such \(g\)'s have distinct \(p\)'s because \(X_h\) is a packing. Their witness tokens are distinct because the packed neighborhoods are disjoint. The same proof with a part \(i\) in place of \(h\) gives \([\eta]_{B_G}\le d_{bw}\). The column cover of \(S_h\) proves \(b_*-[s_0]\le B-F_0\), so \([s_0]_{P_G}\ge d_{ab}-B+F_0\). Here \(B=2a_*+b_*-y(2-x)\).

Summing the core capacity over the disjoint neighborhoods of the packed row centers gives
\[
 [p_q]_{P_G\cup B_G}\le q(xf-Z_a)-(q-1)[\eta]_{P_G}.
\]
Its left side is at least the noncenter tokens in those rows less their credit and the *total* core loss. The analogous packed-block inequality is \([v_b]_{P_G\cup B_G}\le2(xy-d_{aa})-[j]_{P_G}\). Also \([\mu]_{P_G\cup B_G}\le x\) and \([\mu]_{W_G}\le\Phi_G(W_G)/k\). Each isolated packing restricted to \(W_G\) has size at most \(\rho_G(W_G)\), yielding the bounds on the partial \(j,\eta\) masses. Each argument is independent of the order of the factors.

## A price bound for every packing

For this section choose *any* packing \(Q\subseteq V(G)\), and keep the original column packing of \(H\). Write \(p=|Q|/k\), \(a_Q=d(Q,V(H))\), \(b_Q=d(N[Q]\setminus Q,V(H))\), and \(w_Q=t-a_Q-b_Q\). The normalized open load of the rows of \(Q\) is exactly \(b_Q\), since their neighborhoods are disjoint. Write \(e=3t-2\), and form the residual partition of \(G\) by \(Q\). Pairing residual vertices with a common dominator, as in the definitions above, gives nonnegative budgets
\[
 A_Q=a_Q+b_Q-p,\qquad B_Q=2a_Q+b_Q-(2-y)p,
\]
\[
 A_Q+B_Q+C_Q+E_Q+(2-y)z_Q=e+y-p,\qquad
 E_Q\ge2O_Q,\quad A_Q,B_Q\ge d'_Q.
\]
For the identity let \(f_Q=1-p+z_Q\) and let \(m_Q\) count the parts missed by the projected rows as in the first section. Then \(C_Q=b_Q+w_Q-[m_Q]\) and \(E_Q=2w_Q+[m_Q]-(2-y)f_Q\); substitution proves it. A packed-column block must project to a dominating set of the opposite graph, giving \(A_Q\ge d'_Q\). The pair cover of each packed-column residual gives \(B_Q\ge F_{0,Q}+d'_Q\). The same pair cover on the leftover parts gives \(E_Q\ge2O_Q\). In particular
\[
 2B_Q+C_Q+E_Q+(2-y)z_Q=e+y-(2-y)p+a_Q. \tag{1}
\]

Put \(H_K=K(1-y/2-c_K\psi_H)\). The row cover bound summed over \(Q\) gives \(b_Q+K a_Q\ge H_K p\). Using (1) and \(B_Q=b_Q+2a_Q-(2-y)p\), we obtain
\[
 (2K-3)a_Q+(e+y)\ \ge\ \{2H_K-(2-y)\}p. \tag{2}
\]
This is useful for packings whose centers lie in rows with very few tokens. Both sides are additive in the size and center mass apart from the one constant charged for the entire packing. Thus (2) also applies to every specified family of packings, multiplying the constant by the normalized number of family members. Averaging does not require independence or a symmetric factor pair.

More precisely, for one family with total index mass \(\lambda\), denote its summed size by \(R\), its summed center token mass by \(J\), and the center contributions from the original three column classes by \(j_a,j_b,j_w\). For the packed-column family these are exactly the incidence moments. For the other families use the moments of \(Y\) or \(\eta\). Use tildes for the similarly summed budgets of their own packing partitions. Summation of (1) gives
\[
 2\widetilde B+\widetilde C+\widetilde E+(2-y)\widetilde z
 =\lambda(e+y)-(2-y)R+J.
\]
Their total open mass is \((2-y)R-2J+\widetilde B\), their total leftover mass \(\widetilde w=\lambda t-R-\widetilde A\), and their total residual cover size \(\lambda-R+\widetilde z\). With \(o_a\) the family's open mass on original packed columns, \(j_a+o_a\le yR+\widetilde d'\). Applying the single-row degree bound \(2d\le1+z+a+C+o+d'\) in each of these partitions to the original packed columns gives
\[
 2\lambda a_*\le \lambda y+y\widetilde z+j_a+\widetilde C+\widetilde O+\widetilde d'.
\]
The isolation inequalities bound \(o_a\) and the total open mass by multiplication by original center or total token counts. A horizontally missed original packed center and a missed leftover vertex require open tokens in different column classes. Their supplies may be charged separately.

Let \(m_H\) minimize \(a_{Q'}+2(y-|Q'|/l)\) over packings in \(H\). Apply this score to the packed-column survivors extracted from *each* new partition. For one packing of size \(p\), \(p m_H\le J_2+2F_0\). Apply the incidence upper bound to \(J_2\), use the bad budget \(B_Q-F_0-d'_Q\), \(F_0\le B_Q-d'_Q\), and \(p\le x\). The result, after adding over the family, is
\[
 R m_H\le t\widetilde z+L_{\max}\widetilde C+2(\widetilde B-\widetilde d')+x(\widetilde d'+\widetilde O)/2.
\]
One may use \(L_{\max}=(1+2x)/2\). On the tested slices one may additionally use \(L_{\max}\le1\). Indeed \(z_Q\le(e+y-p)/(2-y)\), and with \(p\le x\), \(|x-y|\le e\), \(x,y\le t\), this gives \(p+z_Q\le t+2e/(2-t)<1\) for \(t\le71/100\), since at that endpoint the upper bound is \(11759/12900<1\).

Finally let \(H_{K,W}=K(f-\rho_H(W)/(2l)-c_K\Phi_H(W)/l)\). For each part of the new leftover partition, the token columns in that part outside \(P_H\) and a cover of its missed demand suffice to dominate \(W\). Summed over the family, the projection cost is at most \(\widetilde w-\lambda a_*+j_a+o_a\). The missed rows in \(W\) number at most \(\lambda w_*-j_w\), because they require own-column tokens outside the new packed centers. Applying the local covering inequality gives
\[
 H_{K,W}(\lambda-R+\widetilde z)
 \le K(\widetilde w-\lambda a_*+j_a+o_a)+\lambda w_*-j_w .
\]
All family arguments are ordinary sums of inequalities for integral packings.

## The covering cost of the new packing

The same construction that produces a packing also supplies a cover of its leftover region. Let \(T\) be a set of vertices in a graph of domination number \(k\), and write \(R=V\setminus N[T]\). Suppose that a pairing or group-removal construction leaves a packing \(Q\subseteq R\), and the rest of \(R\) can be covered with at most \((|R|-|Q|-h)/2\) centers. Here \(h=0\) for the isolated-vertex construction and \(h\) is the recorded saving for the construction that first removes larger groups. Write \(z_Q=|Q|/k+\gamma(V\setminus N[Q])/k-1\). The initial centers and the new centers cover every vertex outside \(Q\), including \(V\setminus N[Q]\). Thus
\[
 2kz_Q\le 2|T|+|R|+|Q|-2k-h .
\]
For a family of packed-column survivors write \(\widetilde z=M^{-1}k\sum_h z_{X_h}\). Sum the displayed inequality over the packed columns. In a block, the open tokens beyond the required distinct rows in \(S_h\) include both repeated rows and a distinct outside witness for each bad incidence. This gives
\[
 2\widetilde z+F_0+d'+[e_g]\le B .
\]
For leftover-part families the corresponding right sides for \(2\widetilde z\) are \(E-2O-(fx-I_0)\) for the isolated survivors and \(E-2O-(fx-Y)-[h]\) for the triple construction. For the next-generation partition produced by component copies, multiply its actual scalar \(z_{\rm next}\) by the parent packing ratio \(p\) to recover the summed surplus. In particular \(2p z_{\rm next}\le B-(px-I)-d'\). These statements hold for every chosen packing. The graph verifier checks the individual covers before taking these sums.

## Overlap of two counts with a shared cap

For two nonnegative row counts \(u,v\) with \(u+v\le c\), every \(0\le h\le1\) satisfies
\[
 uv\le c\{h^2u+(1-h)^2v\}.
\]
Indeed, if \(u+v>0\), subtracting \(uv/(u+v)\) from the expression in braces gives \((hu-(1-h)v)^2/(u+v)\). The zero case is immediate. If instead \(u+v\le c+d\), with \(d\ge0\), add \(D d\) on the right, where \(D\) is any upper bound on \(uv/(u+v)\). With individual caps \(U,V\) one may take \(D=UV/(U+V)\), or simply \(D=U\). Adding the inequalities on a bin gives an upper bound using only the two first moments. Optimizing over \(h\) in the zero-error case gives \(c[u][v]/([u]+[v])\). The verifier uses the rational linear inequalities at seven values of \(h\), including \(1/2\). None involves the number of rows in a bin.

In the notation of the first section write \(v=w-o\). Apply the lemma to \((a,j)\) and \((a,v_b)\) with cap \(p\), and to \((v,p_q),(v,\eta),(v,Y)\) with cap \(f\). In the latter application \(p_q,\eta,Y\le m\) and \(m+v\le f\). For \((2v,j)\) and \((2v,v_b)\) the cap is \(f+C\), and \(D\le2fp/(2f+p)\). For \((a,2p_2)\) use \(a+2p_2\le1+z+d'+o\) and \(D\le p\). The exact repetition terms when replacing \(v\) by \(w\) are at most the cap of the other statistic times \(o\). These are the per-bin and global overlap rows.

## Separating the two kinds of packed incidence

Set \(j_0=\min(j,z)\), \(j_1=j-j_0\). Then \(j_0\le z\), \(0\le j_1\le p-z\) and \(j_1\le C+e_g\), by the row exchange. For \(j_1>0\), the inequality \(a+j\le p\) gives \(a+j_1\le p-z\). Applying the previous lemma on that support and then using \([j_1]\le[C+e_g]\) gives
\[
 [ja]\le z[a]+(p-z)\{h^2[a]+(1-h)^2[C+e_g]\}.
\]
Here and below the brackets may be restricted to any bin. In particular the center and open-block tokens share one credit budget. Since \(a+b-d'\le p\) and \(2(w-o)+b-d'\le f+C\), multiplying by \(j_1\), bounding its coefficient on \(C\) by \(p-z\), and adding back the repetition terms gives
\[
 [j(a+b)]\le z[a+b]+p[C+e_g]+(p-z)[d'],\qquad
 [j(2w+b)]\le z[2w+b]+f[C+e_g]+(p-z)[C+2o+d'] .
\]
The bin verification also splits the three token moments themselves. For either \(v_i=j_0,j_1\) with its cap \(b_i=z,p-z\), multiplication of the row degree constraints yields
\[
 [v_i(a+b)]\le p[v_i]+b_i[d'],\quad
 [v_i(2w+b)]\le f[v_i]+b_i[C+o],\quad
 [v_i d]\le L[v_i]+b_i[C+o+d']/2 .
\]
Their actual missed-token requirements add to the original missed-token requirement. Each piece satisfies every local covering slope separately on both full demand and leftover demand.

These pieces also correspond to ordinary integral packings. The quantity \(lz\) is an integer. In each row assign at most its first \(lz\) occurrences to the first group, and assign the others to the second group. For every original packed column, each group is a subset of its original surviving packing. For a group of normalized size \(p'\), own token mass \(a'\) and opened neighborhood mass \(b'\), equation (1) of the packing-price section gives \(2b'+3a'\le e+y+(2-y)p'\). Its full missed count is at most \(b'\). Sum over the columns. Both groups share the original supply, while their own masses and their useful token moments add exactly. This proves the global versions also for a scored or next-generation column packing. The graph test constructs the subsets and checks their actual requirements.

The same budget splits over a partition of one packing. If \(Q=\bigsqcup_i Q_i\), then the center masses add, and the open-neighborhood masses add because the neighborhoods of different centers in \(Q\) are disjoint. Consequently \(A_Q=\sum A_{Q_i}\) and \(B_Q=\sum B_{Q_i}\). For every subpacking of size \(r_i\) and center mass \(a_i\), the open mass is at least its full missed count \(u_i\), and \(A_{Q_i}\ge0\). Therefore \(B_{Q_i}\ge u_i+2a_i-(2-y)r_i\) and \(B_{Q_i}\ge a_i-(1-y)r_i\). These bounds apply to the subdivisions by carrier bin and by incidence frequency. For each such piece in a core bin \([u,v]\), multiplying \(p_2+C+\delta_2=b+w\) by its weight gives the corresponding interval for its noncenter moment. Also \(w-o+p_2\le f\), so its leftover moment is at most \((f-u)\) times its mass plus its cap times the repetitions.

The lifted model preserves these same definitions when another statistic multiplies them. For example, for any row mass \(v\), the identities \(f v=(1-p+z)v\), \(2Lv=(1+p+z)v\), and \(v S=v(t-a-C-\Delta_2)\) hold by substitution. The code applies substitution to both arguments of a product when both have an affine definition. It also checks \(s\sum_i I_{i,0}=\sum_i sI_{i,0}\) for the actual bin incidences and each specified scalar \(s\), and the corresponding identity for the excess. Summing the separate own moments or actual full misses gives the corresponding global group total. These equalities prevent independent approximations to different occurrences of the same product. Their use requires neither independence of statistics nor a probabilistic model.

## Sharing the same row moments across bins

For each carrier bin \(S\), store \([uv]_S\) for \(u,v\in\{a,b-d',w-o,p_2,j,Y\}\), and also \([u e]_S\) for each error \(e\in\{C,d',o,\mathrm{bad},\delta_2\}\). The sum over all bins is the original global moment. In particular \([jw]_S=[j(w-o)]_S+[jo]_S\), with the corresponding decompositions for open tokens, the capacity-two core, and the survivor weight \(Y\). The former \([(w-o)w]_S\) is the sum of \([(w-o)^2]_S\) and \([(w-o)o]_S\).

Multiplication of each pointwise packing cap and each row identity from the first two sections by any one of these six nonnegative weights gives its bin row. This applies to \(j\le z+C+\mathrm{bad}\) and \(p_2+C+\delta_2=(b-d')+(w-o)+d'+o\), including all five error terms simultaneously. On a bin with endpoints \(L,H\), the mass \([p_2u]_S\) lies between \(L[u]_S\) and \(H[u]_S\). Every other moment cap is its individual pointwise cap times the mass of the other weight. Finally \([(u-kv)^2]_S\), \([(u\pm v\pm w)^2]_S\), and, if the bin has a row-count variable, \([(u-k)^2]_S\), are all nonnegative. Expanding these squares proves the implemented rational linear constraints.

The entire residual has a stronger capacity than any truncated core alone: \((w-o)+m\le f\) for \(m=b+w-C\). For each nonnegative multiplier \(u\) this gives
\[
  [u(2(w-o)+(b-d')+o+d')]_S\le f[u]_S+[uC]_S .
\]
A bad incidence is a selected incidence, hence \([u\,\mathrm{bad}]_S\le[uj]_S\). These rows keep the full residual and the bad subset in the same moment calculation.

Within a carrier bin one can also multiply two different nonnegative *slacks*. Write \(b_0=b-d'\), \(w_0=w-o\), \(p=p_2\), and let \(h_0,h_1\) be the bin endpoints. The six quantities
\[
p-h_0,\quad h_1-p,\quad y-a-b_0,\quad b_0-j,\quad
f-w_0-p,\quad f-w_0-Y
\]
are nonnegative. They express bin membership, disjoint packed blocks, selected incidence, and residual capacity. The five further nonnegative quantities are
\[
z+C+\mathrm{bad}-j,\quad f+C-2w_0-b_0-o-d',\quad
p+\delta_2-Y,\quad 1+z+d'+o-a-2p,\quad j-\mathrm{bad}.
\]
The fourth follows by adding \(a+b_0\le y\) and \(2p\le f+b_0+d'+o\), using \(y+f=1+z\). The other four are the incidence, full residual, nesting, and selection bounds already proved. Thus a product of distinct slacks from the first line, or one slack from each line, is pointwise nonnegative. Expanding it and summing within the bin uses exactly the local moments already defined. A nonzero constant term requires the bin's row count, so that row is omitted in a bin without this count. Replacing \(f,y,z\) by individual upper endpoints in the slack definitions preserves nonnegativity. The graph suite checks the physical factors on each product and separately evaluates the expanded linear rows in both orientations.

## The higher-capacity cores in each carrier bin

For \(q=3,4\), store in each bin the mass, three own token moments, and actual full and leftover missed counts weighted by \(p_q\). They add to the existing global masses and moments. The weights \(p_3-p_2\), \(p_3-Y\), and \(p_4-p_3\) are pointwise nonnegative and at most \(f\). By linearity their own and missed counts are exactly the differences of the corresponding counts. Thus the local covering slopes, the elementary own-plus-missed lower bound, and the degree bounds can be applied separately to each difference and each original weight in each bin.

The open load of \(p_q\) at a token row is at most \(q(f-v)-(q-1)\eta-p_q\) by the per-part closed capacity and the isolation argument above. Multiply by ordinary or leftover token counts and sum to obtain the two global supplies. The moment of \(v d\) uses \([va]+[v(b-d')]+[vd']+[vw]\). For a class-restricted supply, retaining just \([vw]\) among the nonnegative touch deductions still gives an upper bound. Only boundary rows can supply an open neighbor in the packed-center class, and packed-center rows cannot supply any open neighbor in the center or leftover class. This proves both restricted supplies.

## The size and packing of an actually missed set

Fix a row and a demand \(E\) of cover cost \(q\). Let \(C\) be the number of usable own-row tokens, \(U\) the missed vertices in \(E\), and \(R=|U|\), all in the same normalization. The usable tokens together with any cover of \(U\) cover \(E\). Thus \(q-C\le\gamma(U)\le R\). A maximum packing in \(U\), weighted by one half at each of its vertices, is a feasible half-capped packing. Individual weights give the opposite cardinality bound. Hence
\[
  \rho(U)\le 2\Phi(U)\le R.
\]
Write \(b\) for any upper bound on \(\rho(U)\), such as the packing number of the target demand, and \(V\) for any upper bound on \(\Phi(U)\). Combining these bounds separately with \(K\gamma(U)\le R+K\rho(U)/2+Kc\Phi(U)\) gives
\[
 R+C\ge q,\qquad
 (1+Kc/2)R+KC\ge K(q-b/2),\qquad
 (1+K/2)R+KC+KcV\ge Kq,
\]
and \(R+KC+K(1+c)V\ge Kq\). If the credit equals the actual optimum, then \(2V\le R\) as well. Multiply these pointwise inequalities by each nonnegative row weight and sum on its bin, including either frequency group. The program uses actual optimum credits only when they were defined on the missed subset itself.

## Higher-rank local covering inequalities

Let \(\Phi(T)\) be the largest packing weight supported on \(T\) with vertex weights at most \(1/2\) and closed-neighborhood weights at most one. Set \((a_4,b_4)=(22/91,51/91)\). For every integer \(r\ge 5\), set
\[
 g_r=\frac{r a_{r-1}-1}{r-1+1/r},\qquad
 a_r=a_{r-1}-g_r,\qquad b_r=b_{r-1}+(r-1)g_r.
\]
Then for every graph and demand \(T\),
\[
 \gamma(T)\le a_r|T|+b_r\Phi(T)+\rho(T)/2.
\]
Here \(\rho(T)\) means the maximum number of vertices of \(T\) with pairwise disjoint closed neighborhoods. The initial result is proved in Section 2 below. Inductively \(1/(r+1)<a_r<1/r\). Indeed \(a_r=(1-(1-1/r)a_{r-1})/(r-1+1/r)\), a decreasing function of its argument, and \(1/r<a_{r-1}<1/(r-1)\). Substitution of those endpoints gives the asserted bounds. In particular \(g_r>0\).

First remove entire intersections of current demand with a closed neighborhood whenever their size is at least \(r+1\). Each costs one center and is paid for by \(a_r\) times its size. On the remainder \(U\), form the \(r\)-uniform hypergraph of the intersections of size exactly \(r\). Let \(\nu\) be its matching number. After deleting a maximum matching, the old coefficient for rank \(r-1\) applies to what remains, at the cost of one center for each edge in the matching. Monotonicity of both \(\Phi\) and \(\rho\) gives
\[
 \gamma(U)\le a_{r-1}|U|+b_{r-1}\Phi(U)+\rho(U)/2-(r a_{r-1}-1)\nu.
\]
The fractional transversal number of the hypergraph is at most \((r-1+1/r)\nu\) by Füredi's uniform fractional matching bound and linear programming duality. Cap optimal transversal entries at one. Subtract them from the all-ones vector on \(U\) and divide by \(r-1\). This produces a feasible half-capped packing in the graph since each rank-\(r\) intersection loses at least one unit, and every smaller intersection already has size at most \(r-1\). Consequently \(|U|-(r-1)\Phi(U)\le (r-1+1/r)\nu\). Substitute this lower bound on \(\nu\) in the preceding inequality, then restore the removed intersections using monotonicity. This proves the induction. [Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*](https://doi.org/10.1007/BF02579271)

For completeness, the fractional matching estimate used here has a short proof. Take an optimal extreme fractional matching \(w\) with positive edge set \(F\), in a nonempty uniform hypergraph. The tight vertex constraints restricted to \(F\) span \(\mathbb R^F\), since otherwise a sufficiently small perturbation in a null direction is feasible in both directions. Thus there are at least \(|F|\) tight vertices. If all positive weights were smaller than \(1/r\), each tight vertex would meet at least \(r+1\) positive edges. This contradicts the total of \(r|F|\) vertex-edge incidences. Select an edge \(e\) of weight at least \(1/r\). The total weight of edges meeting it is at most \(r-(r-1)w_e\le r-1+1/r\), by adding its \(r\) vertex constraints and correcting the repeated count of \(e\). All other weights form a feasible matching after removing the vertices in \(e\). Every integral matching there can be extended by \(e\). Induction on the number of edges proves the estimate, with the empty hypergraph as base case.

For example \(r=5\) gives the slope pair \((K,c)=(1911/367,1451/1911)\), meaning that the coefficient of demand size is \(1/K\) and the coefficient of \(\Phi\) is \(c\). The graph checks use ranks 5, 6, 7, 8, 10, 12, 16 and 20.

## Residual rectangles and layer packings

Successively select a maximum packing \(P_i\) from the current demand \(R_i\), starting with the entire vertex set, and remove its closed neighborhoods. Write \(B_i\) for the removed vertices other than the centers. The resulting pieces, followed by the last residual, form a partition. Let \(R_i^+\) exclude the earlier center layers only, so \(N[R_i]\subset R_i^+\). Use \(f_i,p_i,\psi_i\) for the normalized covering number, packing number and half-capped optimum of \(R_i\). The simulation uses five successive center layers when checking these inequalities.

Here is the directional rectangle bound in the notation of `r4_layers.py`. Put \(A=R_i,B=R_j'\). Choose half-capped capacity-one optima \(\alpha,\beta\) on these demands. Let \(s,s'\) be their normalized masses. Let \(U\) count columns in \(B\) missed by each row with weight \(\alpha_g\), summing and dividing by \(M\). Define \(V\) in reverse. Write \(t_v=d(A^+,B)\), \(t_h=d(A,B^+)\), and let \(m,n\) be the \(\alpha\) token moments on \(B^+,B\), respectively. Use \(m',n'\) for the reverse quantities. For \(c_D=M^{-1}\sum_D\alpha_g\beta_h\), one has
\[
 \frac{U+V}{2}\le ss'+\frac{t_v+t_h}{2}-m-m'-\frac{n+n'}2+c_D,
 \qquad 0\le2c_D\le\min(n,n').
\]
To see the first inequality start with the pointwise product weight \(\alpha_g\beta_h\) on the rectangle. The two sets of missed cells are disjoint, and the token cells belong to neither. On a horizontally missed cell the difference between \(\alpha_g/2\) and its product weight is \(\alpha_g(1/2-\beta_h)\). Charge this to an open neighboring token in column \(h\). The sum of \(\alpha\) over its open neighbors is at most \(1-\alpha\) at the token row. Do the reverse for vertical misses. Expanding these two contributions and subtracting the product weight of the token cells gives the displayed expression. Bounding weights by a half gives both correlation bounds. Each of \(U,V\) also has its own open-neighbor budget, \(U\le t_v-n\), \(V\le t_h-n'\), and its own eight local covering lower bounds. Token moments of the *same* optimum are split by column layer, so subsets and their allowed neighborhoods use consistent moments. All computations are in the original normalization \(kl\), including on proper rectangles.

An additional projection inequality charges center-layer misses against the part left over in the entire row graph. Let \(Q=P_i\) be a packing in the row graph, with normalized size \(p\). Its global leftover \(W_Q=V(G)\setminus N[Q]\) has normalized covering number \(u\ge1-p\), with the actual \(f_1\) available for \(i=0\). For a column residual \(E\) and \(E^+\supseteq N[E]\), write \(O_Q(E^+)\) for the number of row misses on \(Q\times E^+\), divided by \(M\). The witnesses in open neighboring rows are distinct because \(Q\) is a packing. Thus \(d(W_Q,E^+)\le d(V,E^+)-d(Q,E^+)-O_Q(E^+)\). Partition \(W_Q\) by a minimum cover. Project the tokens in each part onto columns in \(E^+\). Their closed neighborhoods and their missed residual cover \(E\). For each column in \(E\), the parts that its neighborhood misses must be dominated by its own token rows outside \(Q\). Their number is bounded by the number of those tokens, since the other original part centers complete a cover of \(W_Q\). Summing the local covering estimate proves
\[
 K\{\gamma_H(E)/l-\rho_H(E)/(2l)-c_K\Phi_H(E)/l\}u
 \le K\{d(V,E^+)-d(Q,E^+)-O_Q(E^+)\}+d(V,E)-d(Q,E).
\]
If the coefficient on \(u\) is negative, the implemented weakened inequality using \(1-p\) also holds since its right side is nonnegative. This handles the endpoint without an assumption about the sign of a local slope.

## Allocating the residual-cover tokens to their actual layers

Use the integers \(u_g\) constructed in (37) below. In row units let \(h_g=w_g+u_g\), so \(\sum_{a\in N[g]}h_a\ge1-p\) and \([u]\le A\). For a row class \(J\) the added tokens have mass \(U_J=[u]_J\le[b]_J\). Use one common allocation over all the center and boundary layers, including the tail. The supply on \(J\) is \([w]_J+U_J\).

The optimum half-capped packing supported on \(R_i\) has zero closed load on earlier center layers. Multiplying the residual-cover inequality by this packing and interchanging the sums shows that the supply outside those centers is at least \((1-p)\Phi_G(R_i)/k\). The indicator of \(P_i\) has closed load at most one, supported on \(P_i\cup B_0\cup\cdots\cup B_i\). Supply there is at least \((1-p)|P_i|/k\). Different inequalities use the same \(u_g\).

For any one of the six row weights \(v=\mu,j,\eta,Y,v_b,p_2\), let \(b_v\) be its closed-neighborhood cap and \(d_v\) its individual cap. In this order the pairs \((b_v,d_v)\) are \((1,1/2),(p,p),(f,f),(f,f),(2p,p),(2f,f)\). For \(J=P_G,B_G,W_G\) put \(D_J=[v h]_J\); its auxiliary portion \([vu]_J\) is at most both \([vb]_J\) and \(d_v U_J\). Define \(S_J\) to be \(b_v[h]_J\), with the following deductions on the known \(w\)-tokens. For \(\eta,Y\) deduct \([(w-o)w]_J\). For \(p_2\) deduct twice this amount and \([\eta w]_J\). For \(v_b\) deduct \([jw]_J\). The neighborhood capacities proved above ensure that \(S_J\) bounds the full closed load supplied by \(J\).

A center-row donor can reach only its own center and boundary rows; a boundary-row donor reaches at most one center. Write \(a,b,w\) for the three source classes. Restriction of the residual-cover inequality to the indicated receivers gives
\[
 (1-p)[v]_a\le D_a+d_v[h]_b,\quad
 (1-p)[v]_w\le S_b-D_b+S_w,\quad
 (1-p)[v]_{a\cup w}\le D_a+S_b-D_b+S_w.
\]
The deduction \(D_b\) removes the donor's own boundary-row weight because it cannot be one of the indicated receivers. This proves all layer and class restrictions for the common integral residual cover.

The same auxiliary allocation also gives a second cover. The proof of (37) leaves a dominating projection in each packed block after deleting its share of the \(u_g\) open tokens. Therefore \(h^-_g=a_g+b_g-u_g\) has closed-neighborhood weight at least \(p\) in every row. The layer restrictions apply simultaneously to \(h\) with target \(1-p\) and \(h^-\) with target \(p\). For each row weight and source class one has the exact identity \([v h^-]_J=[v a]_J+[v b]_J-[vu]_J\) with the very same \([vu]_J\) used for \(h\). The three receiver inequalities apply to the second cover with \(p\) in place of \(1-p\), \(h^-\) in place of \(h\), and the elementary neighborhood upper bound \(b_v[h^-]_J\). This charges each auxiliary token only once across the two covers.

## Universal reduction and the rational calculation

For any rational \(T=u/v<1\), suppose a graph pair has a product dominating set of ratio at most \(T\). Replace the first factor by \(v\) disjoint copies and repeat the dominating set. The new denominator is \(vM\). Add unused vertices until there are exactly \(uM\) tokens. There are enough product vertices since the product order is at least \(vM\). Both packing ratios stay fixed because packing and domination numbers add over components. Hence excluding the slice \(t=T\) for the full range of packing ratios proves the universal bound. The same argument applies separately to any region of packing ratios.

The partition identities in the two orientations give \(0\le x\le y\le T\) after swapping factors, and \(y-x\le3T-2\). The search began with 48 closed strips in \(x\) and intersected each box with this band. Bisection uses two closed children containing their entire parent. On each box the inherited counting system is the Round 2 and Round 3 system together with the additions above. Its lifted scalar products use the four rational McCormick inequalities on their coordinate rectangles. Expanding affine products or eliminating fixed variables preserves every graph assignment. All tools implementing this calculation retain the earlier rounds' source files as read-only dependencies.

The preliminary interval tightenings use the same normalized partition identities. In either orientation, with \(e=3T-2\), they read
\[
 A+B+C+E+(2-x)z=e+x-y,\qquad
 a=y(1-x)+B-A,\quad b=xy+2A-B,\quad w=T-y-A.
\]
The four budget terms are nonnegative, \(O\le E/2\), and the duplicate mass is at most \(\min(A,B)\). For example, on \(x\in[x_0,x_1],y\in[y_0,y_1]\), subtracting the four known lower bounds gives
\[
 z\le\frac{e+x_1-y_0-\sum_{J\in\{A,B,C,E\}}\inf J}{2-x_1}.
\]
The denominator is positive. Substituting the resulting lower bound for \(z\) isolates each budget in turn. Endpoint arithmetic in the three token identities and in \(f=1-y+z\), \(L=(1+y+z)/2\) gives the other tightenings. The same residual-cover identity holds for any selected packing. Every endpoint in these calculations is rational.

For rows \(r_j(u)\ge0\), variable bounds \(l_i\le u_i\le h_i\), and nonnegative rational multipliers \(v_j\), set \(q=c-\sum_j v_j r_j\). The minimum of the affine form \(q\) over the coordinate box is its constant term plus \(\sum_i q_i l_i\) for \(q_i\ge0\), or \(q_i h_i\) for \(q_i<0\). This is a lower bound for \(c\) on the feasible set. A positive result with \(c=0\) excludes the box. Applying the same formula with \(c=u_i,-u_i\) gives coordinate bounds that are rounded outwards. Inconsistent bounds or a constant negative row are also exact contradictions. A numerical infeasibility status is insufficient. The stored-dual format uses nonnegative integer numerators over the shared denominator \(2^{40}\). A coordinate lower bound is rounded down and an upper bound is rounded up to the nearest multiple of \(10^{-6}\). Replay checks the original rational inequality before using the rounded value, including any explicitly recorded weaker endpoint. It uses `fractions.Fraction` and integer arithmetic.

In the scaled stages the fixed token count is substituted as a rational constant. Each remaining nonconstant inequality is divided by the largest absolute value of a variable coefficient in that row. This is a positive rational rescaling. It gives the same solution set, and avoids the cancellation that otherwise made some numerical multiplier proposals useless. The checker reconstructs these rational rows and checks their multipliers directly.

A certificate can combine different fixed slices without transferring their auxiliary coordinates. Each rejected rectangle carries its own rational slice \(T_i\ge c\). A hypothetical graph pair of ratio at most \(c\) in that rectangle would give, by the disjoint-copy argument, a graph pair at exactly \(T_i\) with the same two packing ratios. Hence the rectangle is excluded for the universal claim at \(c\). Within a fixed slice, a proved bound on a physical coordinate can be inherited by a child rectangle contained in its parent. Roots of different proof chains start with no inherited bounds.

To verify coverage, sort all rectangle endpoints in the first coordinate, together with \(0,c\). On each consecutive slab \([a,b]\), keep rectangles whose first-coordinate projection contains the entire closed slab. Take the union of their closed second-coordinate intervals and intersect every gap with \(x\le y\le\min(c,x+3c-2)\). Exact empty intersections show that the full slab is covered. Closed endpoints shared by adjacent slabs are included. These finite rectangle tests and every bound or rejection in the proof forest use integer and rational arithmetic.

The final catalogue uses fixed slices \(1397/2000,559/800,699/1000,7/10\). Its 472 proof nodes verify 13,694 rational coordinate bounds and 359 strict Farkas contradictions. The four slices contribute 81, 2, 15 and 261 rejected rectangles, respectively. Their projections cover the packing-ratio band in 136 closed vertical slabs. Hence the theorem holds with \(c=1397/2000\). Earlier single-slice runs reached \(87/125=0.696\) and \(697/1000=0.697\).

| Comparison | Coefficient | Increase to Round 4 |
|---|---:|---:|
| Aliabadi–Krop | \(2/3\) | \(191/6000\) |
| Round 1 | \(66719/100000=0.66719\) | \(0.03131\) |
| Round 2 | \(13777/20000=0.68885\) | \(0.00965\) |
| Round 3 | \(1387/2000=0.6935\) | \(1/200=0.005\) |

For the conditional statement, retain only the 261 rectangles rejected at \(T=7/10\) and apply the same interval sweep. For \(x\ge3/20\) start the first-coordinate sweep at \(3/20\). For \(y\ge1/6\), the necessary interval in a slab \([a,b]\) starts at \(\max(a,1/6)\) and ends at \(\min(7/10,b+1/10)\), with empty intervals ignored. These checks cover the union of the two conditions. The disjoint-copy reduction preserves both.

The comparison uses version 3 of the authors’ preprint. [Aliabadi and Krop, *A 2/3 Bound for Vizing's Conjecture*](https://arxiv.org/abs/2607.01109v3)

The attempted universal cover at \(559/800=0.69875\) retained uncovered rectangles. The optimum of the relaxation between the universal certificate and the applicable rational obstruction remains undetermined.

## Reproduction and graph evidence

Use Python with assertions enabled. The default certificate command reads saved integer multipliers and checks all parameter boxes.

```sh
python3 -B r4_certificates.py --workers 7
```

The inherited model module imports NumPy and SciPy. A clean environment can run the same certificate with `uv run --python 3.13.13 --with numpy==2.5.5 --with scipy==1.18.1 python -B r4_certificates.py --workers 6`. No optimization solver is called during replay.

The graph-test script declares its pinned Python dependencies inline. Run it from this directory with

```sh
./r4_stress.py
```

The graph suite uses all 1,252 nonempty atlas factors with a product partner and checks 144,922 factor demands. It also checks 171 exact optimal products, 2,530 exhaustively enumerated product dominating sets, 210 seeded dominating sets from 14 named families, and 36 additional seeded random products. The split-product factors have respectively 30, 246 and 933 vertices, with residual sizes 1, 3 and 5. The Fano tests use one and two joined blocks, including one-block products with a path and with itself. For every product the tests reconstruct the counts in both orientations.

The executable graph suite additionally passes actual normalized graph coordinates to the bin-overlap, frequency-split, higher-rank, residual-cover and moment builders in both orientations of twelve products. It evaluates 439,916 generated inequalities. The graph checks include two, six and twelve subdivisions below one half. Ten bin quantities in these cases distinguish a leftover-token moment from the corresponding missed-column count. This check covers the earlier orientation-label collision: the three moments now have separate names from their missed counts, and each physical field must have exactly two oriented entries.

The exact scalar assignment above the proved coefficient is checked with

```sh
python3 -B r4_obstruction.py
```

The replay with all Round 4 inequality families and twelve subdivisions below one half at \(x=y=7/50\), \(t=6999/10000\) checks 56,659 coordinates, 376,032 affine inequalities, all lifted products at their actual rational values, and 430 continuous square bounds. The carrier partition has 39 bins per orientation. The same vector projects to the 21-bin and nine-bin versions. For example its exchange surplus is \(1591/7116862\), its normalized residual cover has size \(76526154/88960775\), and its full half-capped optimum is \(2468703/6087671\). The script checks the complete rational vector as well as projections onto coarser bins and three or four layers.

The milestone itself has a second five-layer assignment at \(x=y=7/50,\ t=7/10\). It survives the finer partition obtained by dividing \([0,1/2]\) into twelve equal intervals and retaining the last interval above one half. This gives 39 carrier bins per orientation. Its finest model has 56,659 coordinates, 376,032 affine inequalities and 430 continuous square bounds. It also satisfies the symmetric packing-exchange equilibrium exactly, with \(\beta=51/2150\). For the \(0.6999\) point the equilibrium is \(207/8600\). Run the target check separately.

```sh
python3 -B r4_obstruction.py r4_target_obstruction_data
```

The five-layer system with local second moments, both residual covers, all additional rank slopes and both directions of the missed-set inequalities already has an obstruction at \(t=3497/5000=0.6994\), \(x=y=27/200=0.135\). Its finest model has 29,429 coordinates and 191,896 affine rows, and its 286 continuous square bounds pass. Its distance above the universal coefficient is \(9/10000\). This particular vector violates 134 of the 1,818 additional product-of-slacks rows; its largest violation lies in the rational interval \([0.01642,0.01643)\). The two further refinements are those products and the bin constraints for higher-capacity cores. The \(0.6999\) and \(0.7000\) assignments satisfy both refinements.

```sh
python3 -B r4_obstruction.py r4_local_obstruction_data
```

The obstruction has moved away from the earlier concentration of the exchange cost in open-block rows. At the \(0.6999\) point, in the first orientation, \(0.04209\le A<0.04210\), \(0.03897\le E<0.03898\), \(0.01608\le C<0.01609\), and the open-block row class contributes less than \(0.00001\) to \(C\). The leftover rows contribute between \(0.01122\) and \(0.01123\) to \(C\). The terms \(A\) and \(E\) together account for more than four fifths of \(3t-2\). These decimal brackets are rational outward bounds on entries of the submitted vector. The older intermediate point at \(t=3499/5000\), \(x=y=7/25\), violates the corrected joint incidence and overlap inequalities. The diagnostic command below checks those violations too.

The two earlier rational points can be checked directly.

```sh
python3 -B r4_diagnostics.py
```

The five incidence rows have 39 strict violations at the Round 3 point of ratio 0.6939 and 15 at the point of ratio 0.695, counting both orientations. These exact violations are stronger evidence than a numerical report of infeasibility.

The universal and conditional certificate, the graph suite, all three submitted obstruction replays, and the earlier-point diagnostic each exited with status 0.

## Mathematical appendix

The inherited arguments below use unnormalized integer counts inside individual rows. Dividing those counts by the domination number of the column factor gives the row coordinates used above. Numbered references inside this appendix are local.

## 1. Notation and how to read the proof

All graphs are finite, undirected and simple. An empty factor is immediate. Let \(k=\gamma(G),\ l=\gamma(H),\ M=kl\), and let \(D\) dominate the Cartesian product. Set \(t=|D|/M\). A token is a member of \(D\). Write \(D_g\) for its columns in row \(g\), \(D^h\) for its rows in column \(h\), and \(d_g=|D_g|\). A packing consists of vertices with disjoint closed neighborhoods. Write \(x=\rho(G)/k, y=\rho(H)/l\). Write \(\gamma_F(T)\) and \(\rho_F(T)\) for the minimum number of centers covering \(T\) and the maximum size of a packing contained in \(T\). Centers may lie anywhere in the graph.

For \(q\ge1\), let \(L_q(T)\) be the largest sum of weights supported on \(T\), individually in \([0,1]\), with sum at most \(q\) in each closed neighborhood. Put \(\Phi(T)=L_2(T)/2\). The ordinary fractional packing optimum is \(L_1(T)\). The capped parameter \(\psi_G=\Phi(V(G))/k\) has an optimal weight \(\mu\le1/2\) of neighborhood capacity one. Write \(\rho^{\{q\}}_F(T)\) for the integer packing-function optimum with neighborhood capacity \(q\) and individual values in \(\{0,\ldots,q\}\).

Appendix A gives the underlying partition proof, including all inequalities retained from Round 2. In its notation \(P\) is the selected packing in \(H\), of size \(pl\). Partition \(H\) into its centers, their open-neighborhood region, and \(W=V(H)\setminus N[P]\). The corresponding normalized token totals are \(a,b,w\). Cover \(W\) with \(fl=\gamma_H(W)\) centers and assign a part \(\pi_i\) to each. In \(G\), \(T_i\) is the set of rows with a token in that part, and \(R_i=V(G)\setminus N[T_i]\). Subscripts \(g\) on counts denote *integers* in row \(g\). In particular \(z_g=\#\{i:g\in T_i\}\), \(m_g=\#\{i:g\in R_i\}\), \(o_g=w_g-z_g\), and \(C_g=b_g+w_g-m_g\). Uppercase \(C,O\) are sums divided by \(M\). The scalar \(z=p+f-1\) differs from the row counts \(z_g\). Write \(e=3t-2\), \(L=(1+p+z)/2\), and \(D_0=C+O+d'\), where \(d'\) counts repeated rows within packed blocks, divided by \(M\). A prime exchanges the factors. Unless indicated otherwise, \(p=y\) for the initial partition.

For a row weight \(v_g\), abbreviate \([v]=\sum_g v_g/k\) and \(P_j(v)=\sum_gj_gv_g/M\) for token type \(j\in\{a,b,w,d\}\). Write \(P(v)=P_d(v)\). Write \(\langle v_g u_h\rangle_D=M^{-1}\sum_{(g,h)\in D}v_gu_h\). These conventions also fix the units in the executable inequalities.

## 2. Simultaneous cores and the local covering bound

On one demand \(R\), remove whole intersections of size \(j\ge5\) with closed neighborhoods, charging \(j-2\) to \(h_5\). Call the remainder \(R_4\). Remove whole four-point intersections, charging two each to \(h_4\), to obtain \(R_3\). Define \(c^4=1_{R_4}\), \(c^3=1_{R_3}\), and take \(c^2\) to maximize the capacity-two objective *on* \(R_3\), extending it by zero. This explicit choice ensures \(c^2\le c^3\le c^4\). Independently maximizing three LPs would require a compatibility proof.

Let \(h_3\) be the maximum matching size of the three-point intersections on \(R_3\). Remove those triples, then pair remaining vertices with a common dominator until no pair remains. The survivors \(Y\) form a packing and belong to both \(R_3\) and \(R_4\). One center covers each removed group. Consequently
\[
 2\gamma_G(R)\le |R|-h_3-h_4-h_5+|Y|.
\]
For \(q=2,3,4\), put \(\delta_q=|R|-\sum c^q\). Then
\[
 \delta_2\le 5h_5/3+2h_4+7h_3/3,\qquad
 \delta_3\le5h_5/3+2h_4,\qquad \delta_4\le5h_5/3. \tag{28}
\]
Indeed \(j/(j-2)\le5/3\) for \(j\ge5\). The fractional-transversal argument in Appendix A gives the remaining \(7h_3/3\). In particular, a Fano triple costs nothing at capacity three. For every original part, \(k\le |T_i|+\gamma_G(R_i)\), so the savings budget in Appendix A still holds for these chosen cores. None of its scalar constraints requires an optimum on the *original* demand when the size and loss inequalities are satisfied.

The chosen cores give stronger difference bounds. The capacity-four loss is exactly the total size of the groups of size at least five, so \(h_5\le\delta_4\le5h_5/3\). Every removed four-set costs four units of mass and contributes two to its budget, hence \(\delta_3-\delta_4=2h_4\). On \(R_3\) the capacity-two loss is precisely the fractional transversal number of the three-point intersections: the change of variables is \(u_g=1-c_g^2\), and transversal weights may be capped at one. Its lower bound is the number of disjoint matching triples, and its upper bound is the one in (28). Thus \(h_3\le\delta_2-\delta_3\le7h_3/3\). The survivors \(Y\) also omit all \(3h_3\) points of that matching. These statements sum directly over parts.

There is a separate improvement to the local affine covering theorem. For an \(r\)-uniform hypergraph its fractional matching number is at most \((r-1+1/r)\nu\). Here is a proof of the cases used. At an optimal extreme fractional matching let \(m\) edges have positive weight. At least \(m\) vertex inequalities are tight by the rank condition. Some tight vertex is incident to at most \(r\) positive edges, because there are only \(rm\) incidences in total. One incident edge has weight at least \(1/r\). Deleting the edges meeting it removes weight at most \(r-(r-1)/r\), by summing the vertex loads along that edge and subtracting the overcount on the edge itself. Write \(H'\) for the edges disjoint from the chosen edge and \(b=r-1+1/r\). The surviving fractional weights give \(\nu^*(H)\le b+\nu^*(H')\). Every matching of \(H'\) extends by the chosen edge, so induction gives \(b+\nu^*(H')\le b(1+\nu(H'))\le b\nu(H)\), starting with the empty hypergraph. Fractional matching and fractional transversal have equal optimum by finite LP duality.

On a rank-four demand \(U\), let \(v\) be a maximum matching of its full four-point intersections, writing \(v\) also for its size. Lowering the all-ones vector by a fractional transversal of those intersections makes it capacity-three feasible. Thus \(|U|-3\Phi(U)\le13v/4\), since the feasible capacity-three vector divided by three is also half-capped. Delete the \(v\) disjoint four-sets using one center each. Apply the \(2/7,3/7\) inequality from Appendix A to the remainder. The result is
\[
 \gamma_F(U)\le (2/7)|U|+(3/7)\Phi(U)+\rho_F(U)/2-v/7
 \le (22/91)|U|+(51/91)\Phi(U)+\rho_F(U)/2.
\]
For a general demand, first remove entire intersections of size at least five. Their cost per point is at most \(1/5<22/91\). The packing parameters of the remainder only decrease. All the following pairs therefore satisfy
\[
 \gamma_F(T)\le |T|/K+c\Phi(T)+\rho_F(T)/2:
\]
\[
 (2,0),\ (3,1/3),\ (7/2,3/7),\ (4,15/28),\ (91/22,51/91),
 \quad (5,c_5),\ (6,c_5+1/6),\ (7,c_5+1/6+1/7),
 \qquad c_5=139/91-4/5. \tag{29}
\]
The slope three follows by interpolation. To pass to the next integer \(K\), remove groups of size at least \(K\). The remainder has at most \((K-1)\Phi(T)\) vertices because uniform weight \(1/(K-1)\) is feasible there. This gives the remaining coefficients by direct substitution.

In fact the minimum possible coefficient of \(\Phi\) in \(\gamma(T)\le\alpha|T|+\beta\Phi+\rho/2\) is determined throughout \(22/91\le\alpha\le1/2\). It equals \(1-2\alpha\) above \(2/7\), and \(9/7-3\alpha\) below \(2/7\). Interpolating the proved endpoints gives sufficiency. For necessity use independent demand points with a clique of pair centers, one for each pair. The covering number is \(\lceil n/2\rceil\), the fractional optimum is \(n/2\), and \(\rho=1\) for \(n\ge3\). Next take the joined Fano blocks in Appendix A. Their demand has size \(7n\), covering number \(3n\), fractional optimum \(7n/3\), and packing number one. Divide by \(n\) and let \(n\) increase. In both examples an uncapped fractional packing has the same optimum, by the pair or line inequalities. Thus the same two lower obstructions apply to the uncapped version. This determines the tradeoff on the stated interval. For \(\alpha\ge1/2\), the pairing bound suffices with \(\beta=0\). For \(\alpha<22/91\), (29) supplies upper estimates at the listed slopes. The pair and Fano examples still supply lower estimates there; their coincidence with the best achievable coefficient is open in this calculation.

We give a proof of the local version of the two-packing inequality. [Steiner, *A constant-factor step towards Vizing’s conjecture*](https://arxiv.org/html/2606.14414v1)

The inequality is
\[
 3\gamma_F(T)\le |T|+\rho^{\{2\}}_F(T)\le |T|+2L_1(T). \tag{30}
\]
Remove triples until every remaining closed neighborhood meets the remainder \(U\) at most twice. Let \(Q\) be a maximum packing in \(U\). Form a bipartite graph between \(Q\) and \(U\setminus Q\), joining two vertices if they share a dominator. A matching of size \(j\) gives a cover of \(U\) of size \(|U|-j\). A maximum matching gives an independent set \(I\) of that size: start alternating paths at the unmatched left vertices. The unreached left vertices and reached right vertices cover every edge and contain exactly one endpoint of each matched edge. Take the complement of that cover. The function \(1_I+1_Q\) has capacity two. A neighborhood meets at most two vertices of \(U\); if it meets a double-weight vertex it cannot meet a further positive vertex, by the packing and independence conditions. Its sum is at least \(\gamma_F(U)+\rho_F(U)\). Add \(2\gamma_F(U)\le |U|+\rho_F(U)\), cancel \(\rho_F(U)\), and restore the triples. The resulting integer weight is supported on \(T\). Dividing it by two gives the second inequality. Higher integral capacities obey \(q\rho_F(T)\le\rho^{\{q\}}_F(T)\le q L_1(T)\) by scaling. The computations check \(q=2,3,4\). The universal numerical certificate uses the supported capacity-two consequence of (30).

## 3. Row counts and weighted rectangles

Put \(p_g^q=\sum_i c^q_{ig}/l\), \(S_q=[p^q]\), \(P_j^q=P_j(p^q)\), and let \(\Delta_q\) be the sum of the corresponding losses divided by \(M\). Then
\[
 S_q=t-a-C-\Delta_q,\quad 0\le p_g^q\le m_g/l,\quad
 p_g^q+z_g/l\le f,\quad
 \sum_{v\in N[g]}p_v^q\le q(f-z_g/l),\quad S_q\le qf\psi_G. \tag{31}
\]
More precisely, if \(\psi_q=L_q(V(G))/(qk)\), then \(S_q\le qf\psi_q\) by comparison part by part. Rescaling feasible weights gives \(\psi_2\ge\psi_3\ge\psi_4\) and \(2\psi_2\le3\psi_3\le4\psi_4\). The last assertion in (31) divides each core by \(q\); the resulting packing is half-capped for \(q\ge2\). All the typewise capacity and degree upper bounds from (13) use only the coordinate bound and remain valid. The summed masses and token moments are nondecreasing in \(q\).

For an additional estimate, cover each nontrivial component of the graph induced by \(R_i\) by the smaller color class of a spanning tree, then pair isolated vertices with common dominators. The surviving packing \(Y_i^0\) comprises vertices isolated in \(G[R_i]\). Write \(\eta_g=\#\{i:g\in Y_i^0\}/l\), \(I_0=[\eta]\), \(J_0=P(\eta)\), \(J_{0w}=P_w(\eta)\). Then \(fx-E+2O\le I_0\le fx\), by the same covering count as (5). In (31) the upper bound improves by \((q-1)\eta_g\), since only the vertex itself can contribute from such a part in \(N[g]\). The two packing-score lower bounds (24)–(25) apply to \(J_0\). Multiplication of (7) gives \(J_0\le L I_0+fD_0/2\), and \(J_{0w}\ge J_0-p I_0-fd'\). For either extracted packing, its frequency is bounded by \(m_g/l\), hence by \(p_g^q+\delta_g^q/l\), where \(\sum_g\delta_g^q/M=\Delta_q\). This gives \(J\le P^q+L\Delta_q+fD_0/2\) for its degree moment by letting the excess frequency be at most \(f\) and using (7). For the packing \(Y\) surviving the triple removal, the stronger \(J_Y\le P^3,P^4\) holds pointwise. Also \(2J_Y\le(1+z)Y+P_a^q+p\Delta_q+fD_0\).

Write \(B_W=K(f-y/2-c\psi_H)\), \(B_1=K(1-y/2-c\psi_H)\). The proof of (15), with the improved capacity in (31), gives
\[
 \begin{split}
 B_WS_q&\le qf(w+b+O)+(K-1-q)P_w^q+(K-q)P_b^q-qZ_C-(q-1)J_{0w},\\
 B_1S_q&\le qft+(K-1-q)P^q+q(1+z)(b+O)+qfC-(q-1)J_0 .
 \end{split}\tag{32}
\]
Indeed summing the open-neighbor portion of (14) subtracts the self term. For the first bound use \(P_w^q-[w_g z_g/l]_M\le fb-P_b^q+fO-Z_C\), where \([\cdot]_M\) sums row counts divided by \(M\). This follows by writing \(w_g=z_g+o_g\) and \(lp_g^q-z_g=b_g+o_g-C_g-\delta_g^q\). The negative credit is \(Z_C=\sum_g C_g z_g/(lM)\); the remaining loss term \(\sum_g\delta_g^q z_g/(lM)\) can be dropped. Both the isolation credit and this credit enter the *same* sum. Its left side can simultaneously use \(K(f-\rho_H(W)/[2l]-c\Phi_H(W)/l)S_q\). For a conditional optimum on each row, use \(K(f-\rho_H(W)/[2l])S_q-KcV\), with \(V\) as in Section 5. The same replacement on the left applies in (38) and in both orders of the reversed neighborhood sums of Section 6 because the demand in (14) is a subset of \(W\). For the full bound use the truncation in Appendix A before (15). A demand restricted to \(W_H\) may use \(\rho_H(W_H)\) and \(\Phi_H(W_H)\) throughout (29). In particular the coefficient of \(P_w^3\) is \(K-4\), including its negative values.

For every capacity pair \(q,j\), let \(p=p_g^q\), \(v=p_h^{\prime j}\), \(u_g=z_g/l\), and \(u'_h=z'_h/k\) in the following display only. Summing over the union of each token's row and column in a weighted rectangle gives
\[
 S_q S'_j\le j f' P^q+q f P'^j-
 \left\langle p v+j p u'_h+q v u_g\right\rangle_D . \tag{33}
\]
Indeed the total product weight is \(S_qS'_j M\), every product vertex is dominated, the two closed-neighborhood contributions have the bounds (31), and the shared token has weight \(pv\).

The three subtractions in (33) are separate nonnegative variables in the LP. Set \(U=(1+z)/2\). From (7), \((p_g^q-U)_+\le(o_g+d'_g)/(2l)\). Truncating \(d_g\) at \((1+z)l\) proves \(\langle(p_g^q-U)_+\rangle_D\le f(O+d')\): on a row above the clip, \(2lp_g^q\le(1+z)l+o_g+d'_g-C_g\), whence \(C_g\le o_g+d'_g\). The excess of \(d_g\) above \((1+z)l\) is at most \(C_g\). When \(f\le U\) the loss is zero, and otherwise the two coefficients are \(U\) and \(f-U\). The product of nonnegative complements of the two clipped weights now gives
\[
 \langle pv\rangle_D\ge U'P^q+UP'^j-UU't-U'f(O+d')-Uf'(O'+d'{}').
\]
Also \(\langle(p_g^q-u_g)_+\rangle_D\le(1+z)(b+O)+f C\), by truncating at \((1+z)l\) and using \(d_g\le(1+z)l+C_g\). This compares each mixed subtraction to \(\langle pv\rangle_D\) at an error no larger than the last bound times the opposite coordinate cap.

For the proposed coefficient five, take both capacities equal to two and write \(e_g=(b_g+o_g-C_g-\delta_g^2)/l\), so \(u_g=p-e_g\). Define \(e'_h\) in the same way. On each token the signed correction in (33) is exactly \(-5pv+2pe'_h+2ve_g\). The coefficient has the suggested sign, but both error terms require control, and the product expectation itself can vanish.

There is no general positive-correlation inequality. Number four vertices from 0. Take \(E(G)=\{13,23\}\), \(E(H)=\{03,12,13,23\}\), packed sets \(\{0,1\}\) and \(\{0\}\), and tokens \((0,3),(1,1),(2,2),(3,0)\). Here \(k=2,l=1,t=2\). The two core vectors are \((1,0,0,0)\) and \((1/2,0,0,0)\). Their token moments are \(1/2,1/4\), so the proposed product-of-means lower bound is \(1/16\). All three overlap terms in (33) are exactly zero. The token incidence in a part enforces a positive *integer* occupancy at the appropriate endpoint, which does not force any of these mixed moments to be positive.

## 4. Two directions of domination and restricted demands

Write the joint token table as \(d_{ij}=|D\cap(i_G\times j_H)|/M\) for classes \(i,j\in\{a,b,w\}\), meaning packed centers, the rest of their neighborhoods, and the leftover region. Its column and row sums are the two original censuses. Disjointness of the packed blocks gives \(d_{aa}+d_{ab}\le xp+d'\). Every packed center pair requires one token on its row or column in its own pair of blocks, so \(d_{aa}+d_{ab}+d_{ba}\ge xp\) for the initial maximum pair. Let \(C_i\) be the credit summed on row class \(i\). These sum to \(C\), and each is at most \(d_{ib}+d_{iw}\).

Put \(x_W=\rho_G(W_G)/k\), \(\psi_W=\Phi_G(W_G)/k\). Consider the original leftover parts in \(H\), while asking to dominate only \(W_G\) in \(G\). Packed center rows of \(G\) cannot help. Noncenter rows of \(T_i\) and a cover of \(R_i\cap W_G\) suffice. The total size of these residuals divided by \(M\) is exactly \(d_{wb}+d_{ww}-C_w\). Likewise, in a packed column \(h\) use the token rows outside \(P_G\) and cover the missed rows in \(W_G\), whose total is at most \(d_{wb}\). Thus, with \(V=K(f'-x_W/2-c\psi_W)\),
\[
 Vf\le K(w-d_{aw})+d_{wb}+d_{ww}-C_w,\qquad
 Vp\le K(a-d_{aa})+d_{wb}. \tag{34}
\]
Each follows from (29), and using the unrestricted factor parameters also gives a valid bound. On \(P_G\) at most \(m_g\) parts are missed by \(N[g]\); every other part has a distinct token in \(N[g]\times W_H\). Summing over the disjoint neighborhoods gives \(xf\le d_{aw}+d_{bw}+d_{ab}+d_{aw}-C_a\). Restricting the weights in (31) to \(W_G\) gives \(d_{wb}+d_{ww}-C_w-\Delta_q\le q f\psi_W\).

For a second packing choose a maximum packing \(Q\) *inside* \(W_H\), of normalized size \(y_W\). Split its token mass into \(c_a,c_b,c_w\) according to the row class. Each is bounded by the matching entry of column \(w\). Let \(u,v\) count tokens in rows \(W_G\) above \((N[Q]\setminus Q)\cap W_H\) and \((N[Q]\setminus Q)\cap b_H\), respectively. No vertex of \(P_H\) is in \(N[Q]\). Its disjoint blocks must dominate \(W_G\), so
\[
 c_b+c_w+u+v\ge f'y_W,\quad 2(c_b+c_w)+u+v\ge(2f'-x_W)y_W.
\]
The second bound again pairs the rows missed by each center column. The remaining demand \(W_H\setminus N[Q]\) has covering number at least \((f-y_W)l\). Partition it by a minimum cover. Its projection count is at most \(w-d_{aw}-c_b-c_w-u\), and its residual count on \(W_G\) is at most \(d_{wb}+d_{ww}-c_w\). This proves the corresponding last inner-part inequality in the code by (1). The coefficient \(2f'-x_W\) is nonnegative since a packing in \(W_G\) requires at least its size in centers. Summing (7) only over \(Q\) charges its credits to the opposite \(W\) class. Summing (14) over \(Q\) charges neighbor tokens only outside \(P_H\), and in the \(W_G\)-only version only to \(W_G\) columns. These are precisely the full and restricted row bounds for \(c_a+c_b+c_w\). The ordinary score bounds apply since \(Q\) is a packing of the original graph.

Here is the weighted count of missed directions. Let \(A\subseteq V(G),B\subseteq V(H)\) and let \(\alpha,\beta\) be half-capped neighborhood-capacity-one weights supported there. Write \(s=[\alpha],s'=[\beta]'\). Let \(U\) be the sum over \(g\) of \(\alpha_g\) times the number of columns of \(B\) missed by \(D_g\), divided by \(M\). Define \(V\) in reverse. Use any supersets \(A^+\supseteq N[A], B^+\supseteq N[B]\). Put \(T_v=d(A^+,B), T_h=d(A,B^+)\), using \(d(E,F)=|D\cap(E\times F)|/M\). Write \(m=P_{B^+}(\alpha),n=P_B(\alpha)\), with \(m',n'\) the reversed quantities. If \(h\in B\) is missed horizontally at \(g\), an open vertical neighbor must have a token in column \(h\). The \(\alpha\)-weighted count there is at most the sum of \(1-\alpha_a\) over its tokens in rows \(a\in A^+\). There is an identical bound on horizontal witnesses. Multiplying these upper bounds by the complementary weights \(1/2-\beta_h\), \(1/2-\alpha_g\), and bounding the remaining counts by the total rectangle weight proves
\[
 (U+V)/2\le ss'+(T_v+T_h)/2-m-m'-(n+n')/2+\langle\alpha_g\beta_h\rangle_D . \tag{35}
\]
Indeed the two missed directions are disjoint and every token itself misses neither. The product term is subtracted once there and added once in each complementary expansion. It is at most \(\min(n,n')/2\). Also \(U\le T_v-n\), and \(U\ge K(\gamma_H(B)/l-\rho_H(B)/(2l)-c\Phi_H(B)/l)s-Km\) by (29). This proves the four full/leftover combinations. For \(A,B\) full, keeping only the full misses gives \((U+V)/2\le\psi_G\psi_H+t-3(m+m')/2+\langle\mu_g\mu'_h\rangle_D\). If the column weight is the indicator of \(P_H\), its open sources lie only in \(b_H\) and each such vertex sees at most one center. The same expansion gives \(U+V_P/2\le\psi_G y+t-a-P(\mu)+b/2-P_b(\mu)\), where \(V_P\) counts missed rows of the packed columns.

The code also uses (35)'s underlying expansion for clipped core weights \(\alpha=\min(p_g^q,U_0)\), \(U_0=(1+z)/2\); denote the opposite cap by \(V_0\). Their mass loss is at most \((O+d')/2\), and their token-moment loss at most \(f(O+d')\) by the truncation in Section 3. For any upper bound on the open load of the form \(h-b\alpha_g+\epsilon_g\), with \(\langle\epsilon_g\rangle_D\le e_0\), and reverse bound \(h'-b'\beta_h+\epsilon'_h\), the expansion gives
\[
 V_0 U+U_0 V\le ss'+(V_0h+U_0h')t-(h+U_0b')m'-(h'+V_0b)m
 +(b+b'-1)\langle\alpha_g\beta_h\rangle_D+V_0e_0+U_0e'_0 . \tag{36}
\]
Use \((h,b,e_0)=(1,1,0)\) for \(\mu\). For a clipped core take either \((qf,1,0)\) or \((q(f+p),q+1,q(1+z+f)(O+d'))\), with \(p\) the selected packing size ratio. For the latter, \(z_g/l\ge\alpha_g-p-(d'_g+o_g)/l\). The positive error in this estimate is at most \(f\), and summing it on tokens using the last bound in (7) gives the displayed error budget. Lower bounds on full and leftover missed counts use (29) separately.

For the three-layer version repeat the choice of a maximum packing in the current residual, then remove its *closed neighborhoods* from the demand. Let \(P_i,B_i,R_{i+1}\) be its centers, the remaining newly removed vertices, and the remaining demand, starting with \(R_0=V\). Distinct center layers are disjoint and have no edges between them. Write \(p_i,f_i,\psi_i\) for their normalized packing size, covering number of \(R_i\), and capped packing number of \(R_i\). All three sequences decrease weakly, \(f_{i+1}\ge f_i-p_i\), and \(2\psi_i\ge p_i+p_{i+1}\) by giving weight one-half on two disjoint packings. The last residual also has its three parameters. Let \(R_i^+\) exclude just the earlier packed centers, so \(N[R_i]\subseteq R_i^+\). Partition the token table by the six removed classes and the final remainder.

For selected rows in layer \(i\), the number of horizontal misses in any column class is bounded by its tokens in row classes \(B_0,\ldots,B_i\). Each open neighbor sees at most one selected row there. For an opposite center layer, at most its own center and its earlier or current boundary classes can cover it horizontally. These observations give both the upper and lower bounds on the directional-count variables. On a pair of selected center layers the two counts plus tokens in their intersection cannot exceed the number of center pairs. For arbitrary residuals the cover-by-parts proof of (34) gives
\[
 K(f_i-p_i/2-c\psi_i) f'_j
 \le K d(R_i^+,R'_j)+d(R_i,(R'_j)^+).
\]
Partition \(R'_j\) by a minimum cover; every row in \(R_i\) outside the projected neighborhoods must cover the corresponding part, using tokens whose columns are in \((R'_j)^+\). The same proof summed just over a selected row layer uses its directional missed count in (29). Finally (35) with \(K=2\) gives \((2f'_j-p'_j)\psi_i+(2f_i-p_i)\psi'_j-2\psi_i\psi'_j\le d(R_i^+,R'_j)+d(R_i,(R'_j)^+)\). These are the constraints in the layer calculation. Summing (7) over the disjoint later centers charges their credits to \(C_w\) only once.

## 5. A fractional cover carried by the leftover tokens

We give the required form of the construction of Hou and Lu. It works for any packing of size \(pl\). There exist integers \(0\le u_g\le b_g\) such that
\[
 \sum_g u_g/M\le A,\qquad
 \sum_{a\in N[g]}(w_a+u_a)\ge (1-p)l\quad\text{for every }g. \tag{37}
\]
For each packed block \(i\), let \(b_i(g)\) count its open tokens in row \(g\), let \(n_i(g)\) count *all* its tokens in rows \(N[g]\), and set \(v_i(g)=\min(b_i(g),n_i(g)-1)\). Each \(n_i(g)\ge1\) since the product cell over that block's center is dominated. Put \(L_g=\sum_{a\in N[g]}w_a\). The graph \(H\) has a cover of size at most \(L_g+\sum_i(1+v_i(g))\). Take all leftover token columns in those rows. For each packed block take either its center plus every open token in row \(g\), or all its token columns in \(N[g]\), whichever costs less. This covers all own-row token columns and their neighbors: each own-row token is retained as a column of the cover. Any remaining demand needs its own column in a neighboring row and is covered by the block choice or the leftover choice. Thus \(\sum_i v_i(g)\ge(1-p)l-L_g\).

Process the rows with \(L_g<(1-p)l\) in nondecreasing order of \(L_g\), retaining a row whenever it has no previously retained neighbor. Set \(u_g=\sum_i v_i(g)\) on the retained independent set and zero elsewhere. Every deficient row sees a retained row with at least its deficit, proving the neighborhood inequality. In each packed block remove \(v_i(g)\) open tokens at each retained row. The projection of the surviving block still dominates \(G\). At a retained row its closed neighborhood lost tokens only at itself, and at least one of its original \(n_i(g)\) survives. At another row any original token in its own block row survives, or the cell over the block center requires a neighboring center token, which always survives. At least \(k\) tokens per block remain, proving the total budget. This is the ordinary-domination instance of the residual-cover construction. [Hou and Lu, Theorem 3](https://www.sciencedirect.com/science/article/pii/S0012365X08004810)

Multiplying (37) by a capacity-one packing gives \((1-p)\psi_G\le t-p\), in fact with the uncapped parameter as well. If it is supported in \(W_G\), the \(w\)-tokens in rows \(P_G\) are unavailable, so the upper side is \(t-p-d_{aw}\). Define \(Z_w=\sum_g w_g z_g/(lM)\) and \(H_{aw}=\sum_g a_gw_g/(lM)\). Equations (31) and (37) give
\[
 (1-p)S_q\le qf(t-p)-qZ_w-(q-1)J_{0w}.
\]
In this calculation the sum of \(w_g+u_g\) is at most \((t-p)M\); the two subtractions use just its \(w_g\) part. The packing frequencies of \(Y_i\) and \(Y_i^0\) have closed load at most \(f-z_g/l\). The corresponding right side for either packing mass is \(f(t-p)-Z_w\). The packed-column isolated packings \(X_h\) have closed load at most \(p-a_g/l\), giving right side \(p(t-p)-H_{aw}\) for \((1-p)I\).

For each \(R_i\), (30) furnishes a capacity-one packing supported there of mass at least \((3(k-|T_i|)-|R_i|)/2\). It sees no neighborhood centered in \(T_i\). Multiplying by (37) and summing proves
\[
 (1-p)\{3(f-w+O)-(t-a-C)\}/2\le f(t-p)-Z_w .
\]
Similarly for the packed-column residuals the left side is \((1-p)\{3(p-a)-b\}/2\), and the right side is \(p(t-p)-H_{aw}\). From Section 3, \(Z_w\ge P_w^q+P_b^q-f(b+O)\). Cauchy–Schwarz on the original packed rows gives \(x Z_w\ge[d_{aw}-O]_+^2\), and using \(\mu_g\le1/2\) gives \(\psi_G Z_w\ge2[P_w(\mu)-O/2]_+^2\). The code uses tangents to the squares, valid also at zero denominators.

For the conditional estimates let \(U_g=W_H\setminus N[D_g]\). Its capped optimum \(\mu^g\) has zero closed load at every vertex of \(P_H\cup D_g\). For any row weight \(\alpha\) already used put \(V=\sum_g\alpha_g\Phi_H(U_g)/M\). Write \(E_\alpha=\sum_g\alpha_g\sum_{h\in P_H\cup D_g}|D^h|/(kM)\). It is at least \([\alpha]a\); it also exceeds \(\langle\alpha_g p_h^{\prime j}\rangle_D\) since \(p_h^{\prime j}\le |D^h|/k\). The clipping estimate following (33) supplies the LP lower bound for each of these products. Sum the full opposite (14) against \(\mu^g\); its closed load is zero on \(P_H\cup D_g\). Use each of the two degree estimates in (17) on this packing. Multiplication by \(\alpha_g\) and addition gives
\[
 (B'_1-(K-1)L')V\le[t+(K-1)D'_0/4][\alpha]-E_\alpha,
\]
and the version with \(L'\) replaced by \((1+z')/2\) and \(D'_0\) by \(a'+D'_0\) on the right. Always \(V\le[\alpha]\psi_{H,W}\). In the opposite leftover-only sum the analogous (18) bound for \(V\) uses \([\alpha](w'-d_{wa})\) for the neighbor term, \([\alpha](K+1)d_{bw}/4\) for open-block tokens, and \([\alpha](K-1)(C'_w+O')/4\) for the credit and repetitions. This follows because every \(\mu^g\) is supported on \(W_H\). Finally (29) on \(U_g\) itself gives (32), or (18) for \(\alpha=\mu\), with the product \([\alpha]\psi_H\) replaced by \(V\) in its left side. These arguments justify each conditional row separately.

## 6. Packed-block weights and the rows carrying the weight

For each packed column take a capacity-two core on \(S_h=V(G)\setminus N[D^h]\) by the construction of Section 2. Denote the aggregate weight by \(v_g\), its normalized mass by \(s_b\), and its three token moments by \(v_a,v_b,v_w\). Each incidence in \(S_h\) needs a token in that row in the open part of the block. In particular \(v_g\le b_g/l\) and \(v_g+a_g/l\le p\). Also \(b-s_b\le7B/3\). To see this, write \(s_0=\sum_h|S_h|/M\). Then \(B\ge b-s_0+\sum_h h_{S_h}/M\) by the cover inequality from Section 2, while \(b\ge s_0\) and \(s_0-s_b\le7\sum_h h_{S_h}/(3M)\). Restricting to \(W_G\) also gives \(d_{wb}\le2p\psi_W+7B/3\): at most the same total loss separates the restricted token and core counts.

Let \(j_g/l\) be the aggregate weight of the isolated packings \(X_h\) from Appendix A. These have mass \(I\), degree moment \(J\), and individual type moments \(j_a,j_b,j_w\). Then \(j_g/l\le b_g/l\), \(a_g+j_g\le pl\), and \(b-I\le2A\). Summing (7) gives all typewise upper bounds, including \(j_a+j_b\le pI+pd'\) and \(2j_w+j_b\le fI+p(C+O)\). The closed load of \(v\) is bounded by \(2(p-a_g/l)-j_g/l\) by isolation, while that of the \(X_h\) weight is at most \(p-a_g/l\). Summing the leftover row estimate against these two weights gives, with \(V=K(f-y_W/2-c\psi_{H,W})\) or its unrestricted counterpart,
\[
 V s_b\le2pw-2H_{aw}+(K-1)v_w+Kv_b-j_w,\qquad
 V I\le pw-H_{aw}+(K-1)j_w+Kj_b. \tag{38}
\]
Dropping a nonnegative amount from the subtraction in the first inequality is valid; the implemented lower variable for \(j_w\) is at least \(J-pI-pd'\).

For completeness, denote \(H_{ab}=\sum a_gb_g/(lM)\) and \(H_{az}=\sum a_gz_g/(lM)\). The elementary moment comparisons used in the code follow as below.

- \(0\le H_{aw}-H_{az}\le pO\), \(H_{aw}\le pw\), \(H_{az}\le fa\), \(H_{ab}\le pb\), from \(a_g/l\le p,z_g/l\le f\).
- \(0\le H_{ab}-v_a\le7pB/3\) and \(0\le H_{ab}-j_a\le p(b-I)\) by the two mass losses above. Also \(H_{aw}+v_w\le pw\) since \(v_g+a_g/l\le p\).
- Multiplying (7) by \(a_g/l\) and using \(a_g/l\le p\) gives \(2(H_{aw}+H_{ab})\le(1+z+p)a+pD_0\). In the other direction \(\alpha=H_{ab}+H_{aw}+\sum a_g^2/(lM)\); the last term is at least \(d_{aa}^2/x\) using only packed rows. The code uses tangents.
- The identity \(m_g=lp_g^q+\delta_g^q=b_g+w_g-C_g\) gives \(0\le H_{ab}+H_{aw}-P_a^q\le p(C+\Delta_q)\). Multiplying \(w_g/l\le p_g^q+(C_g+\delta_g^q)/l\) by \(v_g\le\min(p,b_g/l)\) gives \(v_w\le P_b^q+p(C+\Delta_q)\).
- To bound \(Z_w\) from below more closely, in \(P_w^q-Z_w\le\sum b_gz_g/(lM)+fO\), split \(b_g\) into \(j_g\), the remaining distinct occupied open blocks, and block repetitions. For the middle count use \(2z_g\le fl+C_g+o_g\) and its upper bound \(pl\). This gives \(Z_w\ge P_w^q-j_w-f(b-I)/2-p(C+O)/2-f(O+d')\).
- In summing (14) against \(v\) or \(\mu\), one may instead bound \(w_g/l\le p_g^q+(C_g+\delta_g^q)/l\) on the *neighbor* side. Symmetry of closed neighborhoods transfers the main term to (31). The error has coefficient at most \(2p\) for \(v\) and one for \(\mu\). Replacing \(z_g\) by \(w_g-o_g\) costs at most \(qpO\) or \(qO/2\), respectively. Subtract the ordinary own-row term when passing from closed to open neighborhoods. This proves the reversed sums in the certificate.

The row bins enforce these constraints on the same tokens. Divide \([0,1/2]\) into six equal intervals and include the remaining interval up to one. In each original row class, group rows by \(p_g^2\), where the superscript here denotes capacity two. For endpoints \(u,v\), let \(N\) be the number of these rows divided by \(k\), and give each count its partial sum on this group. If \(u=0\) outside the packed rows, omit \(N\) and the inequalities using it. Otherwise \(N\le t/u\), or \(N\le x\) on packed rows. The core mass in the group is \(s=b+w-C-\Delta\). It obeys
\[
 uN\le s\le vN,\quad a+b\le pN+d',\quad 2w+b\le fN+C+O,\quad s+w-O\le fN .
\]
Its three token moments are between \(u\) and \(v\) times the corresponding token counts. For the partial \(\mu\) mass \(m\) and token moments \(m_a,m_b,m_w\), we have \(m\le N/2\), each moment is at most half its count, and
\[
 um\le m_b+m_w\le vm+(C+\Delta)/2,\quad
 m_a+m_b\le pm+d'/2,\quad 2m_w+m_b\le fm+(C+O)/2.
\]
These follow by multiplying the row identity above and (7) by \(\mu_g\). Also \(m_w\le fm+O/2\) since \(w_g=z_g+o_g\). On each bin \(Z_w\le\min(fw,vw+f(C+\Delta+O))\): expand \(w_g=z_g+o_g\), then use \(z_g/l\le p_g^2+(C_g+\delta_g^2)/l\). Cauchy–Schwarz gives \(NZ_w\ge(w-O)^2\). The partial masses, moments and credits sum to their global values. Using interval upper endpoints for \(p,f,z\) only weakens these upper bounds.

The stronger bin version also keeps the partial \(X_h\) incidence mass, bad mass and three moments. Pointwise \(j_g\le zl+C_g+\mathrm{bad}_g\) by the cover exchange (8). Thus \(I_{\rm bin}\le zN+C+\mathrm{bad}\) whenever that bin retains \(N\). The total bad mass is at most both \(2A\) and \(B-F_0-d'\). The moment bounds on these incidences follow by the same multiplications, now with \(j_g/l\le p\). In particular \(uI_{\rm bin}\le j_b+j_w\le vI_{\rm bin}+p(C+\Delta)\). This conditional bound addresses the possibility of spreading good incidences over many low-degree rows.

## 7. Changing the packing

First use the two score-minimizing packings of (25). For any pair of selected packings, its joint table has the same margins and center-pair lower bound as in Section 4, with the *selected* size ratios in place of the maximum ones. The true packing ratio of the factor still bounds every extracted packing. All covering counts, (30), and the residual-cover inequalities (37) apply with the selected \(p\) and its actual residual. For an original maximum packing in the opposite factor, (7) also gives \(d(P_G,W_H)\ge a' -xp-d'\). This gives the second tangent lower bound on the scored \(Z_w\). For a mixture of choices the restriction of any original core to an alternative \(W_G\) has mass at least \(w'_{{\rm alt}}-a-C-\Delta_q\), even without its joint table, since at most \(a\) center tokens can lie there. This explains the comparisons between different choices. In applying (19) to the scored pair keep \(I=px-F_0\), \(F_0+d'\le B\) and \(J+2F_0\ge p m_G\); both upper bounds (9) remain valid. They give the displayed scored inequalities directly, including \((1-p)I\le p(t-p)\) from (37).

Uniform deletion has an exact first-moment test. Retain each packed center with probability \(\theta\). Because the packed neighborhoods are disjoint, the expected leftover count in row \(g\) is \(\theta w_g+(1-\theta)d_g\), the expected open count is \(\theta b_g\), and the expected surcharge budget is \(\theta A\). In the averaged version of (37) one may take \(\theta u_g\): its loads are bounded below by the convex combination of the old lower load \((1-p)l\) and the empty-packing load \(l\) from the full projection. The resulting bound is exactly \((1-\theta p)l\). Thus averaging this particular constraint under uniform deletion contributes no extra restriction. The graph verifier constructs the integer \(u_g\) and checks these loads at \(\theta=0,1/3,2/3,1\). The additive terms of Suen–Tarr and Zerbib likewise tend to zero after division by \(kl\) when both factors are copied equally often; the size-dependent counts retained above scale with \(kl\). [Suen and Tarr](https://doi.org/10.37236/15) [Zerbib](https://arxiv.org/abs/1706.03682)

One more packing can actually realize the *average* size and center mass of the isolated packed-column witnesses. Make disjoint copies of each factor. In their product, use an identical copy of \(D\) on every component pair. Size ratios, the two domination and maximum packing ratios and the minimized scores are unchanged. For example, an optimal score on a disjoint union is the mean of the per-copy scores, since both size and cost add and packings in different components never conflict. To choose a new packing of \(G\), take a copy for each packed column of the selected \(H\) packing and use its actual \(X_h\) in that copy. Repeat independently for the reverse orientation. Thus if the source packing has size ratio \(p\), the output has size and center mass ratios \(u,v\) satisfying \(pu=I\) and \(pv=J\). With an empty source both quantities on the right vanish and one may use the empty output packing. Original maximum packings are still available in every copy. Apply the same partition and scored-pair bounds to the two outputs, with their own \(u,v\). This proves the one additional generation in the full system. In the graph check the row counts are averaged over the copied components *before* multiplying them to compute \(P_w,P_b,Z_w\).

## Appendix A. Underlying partition inequalities

The following derivation is included so that the universal argument can be read without opening the Round 2 report. Its references to a second partition designate the original score-minimizing choice. Sections 2–7 above add the further constraints.

### A.1. Definitions and the partition count

All graphs are finite, simple and undirected. An empty factor gives zero on both sides. For nonempty factors put \(k=\gamma(G),\ l=\gamma(H),\ M=kl\), and let \(D\) be any dominating set in \(G\square H\). Write \(d_g=|\{h:(g,h)\in D\}|\), \(t=|D|/M\), \(e=3t-2\). A *packing* is a set with pairwise disjoint closed neighborhoods. Write \(u=\rho(G),v=\rho(H), x=u/k,y=v/l\). Vertices dominating a demand set can be chosen anywhere in its graph. Write \(\gamma_F(S)\) for their minimum number. Pair vertices of \(S\) having a common dominator until no pair remains. The survivors form a packing \(X\), and one center per pair and one per survivor give
\[
 2\gamma_F(S)\le |S|+|X|\le |S|+\rho(F). \tag{1}
\]

The following partition originates with Aliabadi and Krop. [Aliabadi and Krop, arXiv:2607.01109](https://arxiv.org/abs/2607.01109v3)

Select a packing \(P\) in \(H\), initially of any size \(r\). Put \(p=r/l\), \(W=V(H)\setminus N[P]\), \(s=\gamma_H(W)\), \(f=s/l\), \(z=p+f-1\). We have \(0\le z\le p\) because \(P\) and the \(s\) centers dominate \(H\), and \(s\le l\). Partition \(W\) into parts \(\pi_i\) assigned to these centers. Define \(T_i=\{g:D_g\cap\pi_i\ne\varnothing\}\) and \(R_i=V(G)\setminus N[T_i]\). The tokens in row \(g\in R_i\) must dominate all of \(\pi_i\) from that row. Their columns outside \(P\), and the original centers for all remaining parts, dominate \(W\).

Use integer counts with subscript \(g\) and divide global counts by \(M\). In row \(g\) let \(a_g,b_g,w_g\) count tokens above \(P,N[P]\setminus P,W\), let \(m_g=\#\{i:g\in R_i\}\), \(z_g=\#\{i:g\in T_i\}\). The last observation gives \(C_g=b_g+w_g-m_g\ge0\). Put \(o_g=w_g-z_g\ge0\). Lowercase \(a,b,w\) and uppercase \(C,O\) are the corresponding sums divided by \(M\). Put
\[
 A=a+b-p,\quad B=2a+b-p(2-x),\quad
 E=2w+M^{-1}\sum_i|R_i|-f(2-x).
\]
For every \(h\in P\), all rows with a token in \(N[h]\) dominate \(G\). The neighborhoods are disjoint, giving \(A\ge0\). Write \(Z_h=D^h\) for the token rows in column \(h\), and \(S_h=V(G)\setminus N[Z_h]\). Each vertex of \(S_h\) has an own-row token above the open neighborhood of \(h\). Equation (1) gives \(2k\le2|Z_h|+|S_h|+u\); summing proves \(B\ge0\). Similarly \(2k\le2|T_i|+|R_i|+u\), and \(\sum_i|T_i|=M(w-O)\) proves \(E\ge2O\). Expansion now gives
\[
 A+B+C+E+(2-x)z=e+x-p,\quad a=p(1-x)+B-A,\quad b=px+2A-B,\quad w=t-p-A. \tag{2}
\]
Taking maximum packings first in each direction shows \(e\ge |x-y|\), \(t\ge\max(x,y,2/3)\). We henceforth need only consider \(t\le0.70\). Swapping the factors allows \(x\le y\) when optimizing.

### A.2. Exactly how much the fractional core costs

On a demand \(R\), maximize \(\sum c_g\) with \(0\le c_g\le1\), support in \(R\), and \(\sum_{g\in N[a]}c_g\le2\) for every \(a\). Its LP dual minimizes \(2\sum_a v_a+\sum_{g\in R}b_g\) subject to \(v,b\ge0\) and \(\sum_{a\in N[g]}v_a+b_g\ge1\). The upper coordinate bounds matter: a singleton demand has value one and twice its fractional domination number is two.

Greedily remove *entire* intersections of size \(j\ge4\) with a closed neighborhood until none remains. Charge \(j-2\) to a counter \(h_R\) for each. In the remainder the neighborhoods of size three form a triple hypergraph. Take a maximum matching of its triples and add its size \(\nu\) to \(h_R\). Remove those triples, then apply (1) to obtain the packing \(Y\). Using one center per removed group and the pair cover gives
\[
 2\gamma_G(R)\le |R|-h_R+|Y|. \tag{3}
\]
Independently choose an optimal fractional core \(c\) on the original \(R\). Its loss satisfies
\[
 |R|-\sum c_g\le \tfrac73 h_R. \tag{4}
\]
Here are the details. On the remainder after the large groups, the least loss is the fractional transversal number of the triples, by putting \(c_g=1-d_g\). A transversal can be truncated at one. LP duality identifies its minimum with the fractional matching number. An extreme optimal fractional matching on triples has an edge of weight at least \(1/3\) whenever it is nonempty. Indeed, the number of tight vertex constraints is at least the number of positive variables, by the rank condition for an extreme point. There are at most three times as many incident pairs as positive variables, so some tight vertex has at most three positive incident edges. For an edge of weight at least \(1/3\), the sum of weights of all edges meeting it is at most \(3-2/3=7/3\), by summing its three vertex loads and correcting the triple counting of the edge itself. Delete all meeting edges and reoptimize. Induction bounds the initial optimum by \(7\nu/3\), since the chosen edges form a matching. Finally each previously removed group loses at most \(j\le2(j-2)\) weight. This proves (4).

**Sharpness.** Use \(n\) disjoint copies of the seven points of the Fano plane as independent demand vertices. Take a clique of centers, one for each Fano line and one for every pair of demand vertices, incident to the specified points. All demand pairs share a center, and the graph has packing number one. A feasible core gives weight \(2/3\) to each point. Summing the seven line constraints in each copy proves optimality. Its loss is \(7n/3\). Three concurrent lines cover each copy. Within any copy, one chosen line covers three points, two lines cover five, and three or more lines cover at most seven. Thus the number covered by lines is at most twice their number plus one per copy. Pair centers cover at most two each, and a point can be replaced by an incident center. Hence \(\gamma(R)=3n\). The ratio of the loss to \(|R|+\rho-2\gamma(R)=n+1\) tends to \(7/3\). For the counter \(h_R=n\) equality is exact. This rules out keeping two units of weight from *every* triple for a loss of only one per unit of budget. For integral cores the Fano lines also show that a triple-free subset of a copy has at most four points: five points determine ten pairs, more than the seven lines could hold without a triple. Four are attained by the complement of a line. Integral loss three per copy is possible.

Apply (3) and (4) to every \(R_i\). Use \(h=\sum h_{R_i}/M\), \(Y=\sum |Y_i|/M\), \(\Delta=\sum_i(|R_i|-\sum_g c_{ig})/M\), \(S=\sum_{ig}c_{ig}/M\). Because \(T_i\) and a cover of \(R_i\) dominate \(G\), summing yields
\[
 0\le fx-Y\le E-2O-h,\quad 0\le\Delta\le7h/3,\quad S=t-a-C-\Delta. \tag{5}
\]
The proposed Round 1 leftover exchange works with the original integer triple cores as well. If \(q_i\) whole triples were deleted before pairing, (3) holds with \(h_{R_i}=q_i\); this gives exactly the proposed budget for the lost packing sizes. The packing \(Y_i\) in (5) need not lie in the separately optimized fractional core.

Define \(\psi_G\) as the largest total of a packing weight \(0\le\mu_g\le1/2\), \(\sum_{g\in N[a]}\mu_g\le1\), divided by \(k\). Then \(x/2\le\psi_G\), \(S\le2f\psi_G\). The projections onto \(H\) of all tokens in rows \(N[g]\) dominate \(H\), so \(l\le\sum_{a\in N[g]}d_a\). Multiply by any capacity-one packing weight and sum to get Fisher's bound \(t\ge\gamma_f(G)/k\ge\psi_G\). This proof applies also with the factors exchanged.

For *any* demand \(T\) in factor \(F\), write \(\Phi_F=\psi_F\gamma(F)\). The following four affine upper bounds hold:
\[
 \gamma_F(T)\le |T|/K+c\Phi_F+\rho(F)/2,
 \quad(K,c)\in\{(2,0),(7/2,3/7),(4,15/28),(5,103/140)\}. \tag{6}
\]
The first is (1). For the second, combine (3), (4) and \(\sum c_g\le2\Phi_F\) to eliminate \(h_T\). To advance from slope \(K_0\) to integer \(K\), remove disjoint entire neighborhood intersections of size at least \(K\). The residual has size at most \((K-1)\Phi_F\), since uniform weight \(1/(K-1)\) on it is feasible for \(\Phi_F\). Pay \(1/K\) per removed point and use the preceding bound on the residual. This adds \((K-1)(1/K_0-1/K)\) to the previous coefficient \(c\).

### A.3. Row counts and two packings charged to the same tokens

Let \(d'_g\) count repeated token rows within the packing blocks: it is \(a_g+b_g\) minus the number of blocks \(N[h]\) having any token in row \(g\). Write \(d'=\sum_g d'_g/M\), \(D_0=C+O+d'\), \(L=(f+2p)/2\). Since each block projects onto at least \(k\) distinct rows, \(d'\le A\). The stronger \(d'\le B\) follows below. Directly from the definitions,
\[
 m_g+z_g\le s,\quad a_g+b_g\le r+d'_g,\quad
 2w_g+b_g\le s+C_g+o_g,
\]
\[
 2d_g\le (1+z)l+a_g+C_g+o_g+d'_g\le2Ll+C_g+o_g+d'_g,
 \qquad d_g\le(1+z)l+o_g+d'_g. \tag{7}
\]
The final inequality counts the occupied parts of both kinds directly.

For each packed column \(h\) use the induced graph on \(S_h\) from Section 1. Its nonisolated vertices can be dominated by at most half their number. In each nontrivial connected component take the smaller color class of a spanning tree. On the isolated vertices use (1) and call the surviving packing \(X_h\). The two covers together yield \(2k\le2|Z_h|+|S_h|+|X_h|\). Call an incidence \(g\in X_h\) good when row \(g\) dominates all of \(N[h]\). Otherwise some column in that block needs a token in a neighboring row \(a\). Its column differs from \(h\) because row \(g\) itself has a token above a neighbor of \(h\). Its row is outside both \(S_h\) and \(Z_h\), by isolation and the definition of \(S_h\). For a fixed block such witness rows are distinct since \(X_h\) is a packing. The number of open-neighborhood tokens in excess of \(|S_h|\) is exactly the number of repeated rows in the block plus the number of distinct projected rows outside \(S_h\cup Z_h\). Consequently, with \(I=\sum_h|X_h|/M\), \(F_0=px-I\),
\[
 F_0+\#\mathrm{bad}/M+d'\le B,\qquad \#\mathrm{bad}/M\le2A. \tag{8}
\]
For the second bound reserve one own-row token for each incidence. The witness for a bad incidence is unreserved and different incidences use different tokens. Hence \(\#\mathrm{bad}/M\le b-I=2A-B+F_0\le2A\).

A good incidence saves one packing center in the row cover of \(H\). Indeed, that row covers the entire block without using the center itself, since \(g\in S_h\). Other packing centers do not meet the block. The row's noncenter tokens, the original centers of uncredited leftover parts and the other packing centers cover \(H\). Thus a row's number of good incidences is at most \(zl+C_g\).

Write \(j_g\) for all its incidences and \(J=\sum_g j_gd_g/(lM)\). Since each incidence lacks its packing-center token, \(a_g\le r-j_g\). After subtracting \((o_g+d'_g)/2\) from \(d_g\) and truncating below at zero, the remaining weight \(d_g^0\) is at most \(Ll+(C_g-j_g)/2\). If \(C_g\ge j_g\), this implies \(d_g^0 j_g\le LlC_g\) since \(j_g/2\le Ll\). Otherwise \(d_g^0\le Ll\) and \(j_g\le zl+C_g+\mathrm{bad}_g\). Summation gives both bounds
\[
 J\le zt+L(C+B-F_0-d')+p(o+d')/2,
 \qquad J\le zt+L(C+2A)+p(o+d')/2, \tag{9}
\]
where \(o=O\). These estimates also apply to any subset of rows, using their partial sums, with \(zt\) an upper bound for the corresponding first term.

Fix a maximum packing \(P_G\) in the opposite factor. Let \(a'\) be its center token mass, \(b_{00}=|D\cap(P_G\times P)|/M\), and \(C_P=\sum_{g\in P_G}C_g/M\). Thus \(0\le b_{00}\le xp\), \(b_{00}\le a\), \(0\le C_P\le C\). Summing (7) only over these rows proves
\[
 2a'\le (1+z)x+b_{00}+C_P+d'+O. \tag{10}
\]
At most \((xp-b_{00})M\) of the incidences in (8) lie in these rows: each needs a distinct missing pair of packing centers. Apply (9) outside \(P_G\) and bound the inside weights first by the middle, then by the last bound in (7). This gives two further upper bounds for \(J\), with \(U=zt+L(C-C_P+B-F_0-d')\):
\[
 J\le U+L(xp-b_{00})+p(d'+O+C_P)/2,
 \quad J\le U+(1+z)(xp-b_{00})+p(d'+O). \tag{11}
\]
Define \(Z_C=\sum_g z_gC_g/(lM)\). On \(P_G\), \(C_g\le b_g+z_g+o_g\) and \(\sum b_g/M\le xp-b_{00}+d'\). It follows by Cauchy–Schwarz that
\[
 xZ_C\ge [C_P-xp+b_{00}-d'-O]_+^2. \tag{12}
\]
Indeed \(z_g C_g\ge[C_g-b_g-o_g]_+^2\). The linear certificate uses the consequences \(Z_C\ge2v_0(C_P-xp+b_{00}-d'-O)-v_0^2x\) for \(v_0=0,1/16,\ldots,1\).

### A.4. Row domination, including the leftover region alone

Set \(p_g=\sum_i c_{ig}/l\), \(\delta_g=m_g-lp_g\), \(n_g=b_g+w_g\). Thus \(0\le p_g\le n_g/l\), \(p_g+z_g/l\le f\), and \(\sum\delta_g/M=\Delta\). Write \(P_a=\sum a_gp_g/M\) and analogously \(P_b,P_w,P=P_a+P_b+P_w\). In particular \(P_j\le f j\) for \(j=a,b,w\). The following inequalities keep track of the same row's occupancy in both kinds of parts:
\[
 P_a+P_b\le pS+fd',\quad 2P_w+P_b\le fS+f(C+O),\quad
 2P\le(1+z)S+P_a+fD_0,\quad
 2P_b\le(1+z)b+fd'+pO. \tag{13}
\]
The first three follow by multiplying (7) and the block bound by \(p_g\). For the last, \(2lp_g\le2m_g\le s+b_g+o_g-C_g\le (1+z)l+d'_g+o_g\). Apply it to \(\min(b_g,r)\), bounding its coefficient on the error terms by \(r\); use \(p_g\le f\) on the excess. Since \(\sum (b_g-r)_+/M\le d'\) and \(f+p=1+z\), the displayed bound follows. The nonnegative coefficient on this excess may be replaced by zero when \(f<p\): in that case the elementary bound \(2P_b\le2fb\le(f+p)b\) suffices.

Fix a slope \((K,c)\) of (6); set \(B_1=K(1-y/2-c\psi_H)\), \(B_W=K(f-y/2-c\psi_H)\). For row \(g\), the columns missed by its own-row tokens need tokens in open neighboring rows. On \(W\), tokens above \(P\) cover none of the demand. Apply (6) to the missed demand in each case and add the own-row cover. This proves
\[
 B_1l\le Kd_g+\sum_{a\in N(g)}d_a,\qquad
 B_Wl\le Kn_g+\sum_{a\in N(g)}w_a. \tag{14}
\]
For \(K=2\) the second inequality also holds with the sharper unnormalized left side \(2s-\rho_H(W)\), where the packing is required to lie in \(W\).

In summing (14) against \(p_g\), each closed neighborhood has load at most \(2(f-z_g/l)\), by the capacity constraints of the cores and their disjointness from \(N[T_i]\). The open-neighborhood bound subtracts its own \(p_g\). For the full row estimate use
\[
 M^{-1}\sum_g d_g(p_g-z_g/l)\le(1+z)(b+O)+fC.
\]
Indeed \(p_g-z_g/l\le(b_g+o_g)/l\), and \(d_g\le(1+z)l+C_g\) since \(m_g\le s, a_g\le r\). Truncate the token count at \((1+z)l\) where the difference is positive. For the \(W\) estimate use the exact identity \(lp_g-z_g=b_g+o_g-C_g-\delta_g\). Writing \(w_g=z_g+o_g\) gives
\[
 M^{-1}\sum_g w_g(p_g-z_g/l)\le M^{-1}\sum_g (b_gz_g/l+o_gp_g)-Z_C.
\]
Using \(p_g+z_g/l\le f\) now gives
\[
 B_1S\le2ft+(K-3)P+2(1+z)(b+O)+2fC,
\]
\[
 B_WS\le2f(w+b+O)+(K-3)P_w+(K-2)P_b-2Z_C. \tag{15}
\]

Different rows may use different slopes. For \(K>2\) write \(b_*=K-2\), \(c_*=K+2\), \(a_*=f-y/2-Kc\psi_H/b_*\). Taking the stronger of the \(K\) and 2 bounds in each row adds \(b_*[n_g/l-a_*]_+\) to the required number of neighbor tokens in the \(K\) estimate. Write \(H_*=M^{-1}\sum_g lp_g[n_g/l-a_*]_+\). Set \(u_g=\min(b_g/l,p)\). Since \(p_g\le n_g/l\),
\[
 u_gp_g-p_g[n_g/l-a_*]_+\le u_g\max(a_*,p).
\]
This follows separately for \(p_g\le\max(a_*,p)\) and \(p_g\) above it, where \(u_g\le p_g\). Thus \(P_b-H_*\le b\max(a_*,p)+fd'\), and this expression may replace \(P_b\) in (15).

There is a second useful bound. In the summation before (15), the terms involving the \(b\) tokens have coefficients \(Kp_g+2z_g/l\). On the repeated tokens their coefficient is at most \(Kf\), because \(p_g+z_g/l\le f\). On the others use \(z_g/l\le p_g-u_g+(C_g+\delta_g)/l\). This costs at most \(2p(C+\Delta)\) in total. Subtract the gain \(b_*H_*\) from choosing the better row slope. For \(u_g>0\), the remaining coefficient per token is bounded by the supremum of
\[
 c_*v-2u-b_*v[v-a_*]_+/u,\qquad v\ge0,\quad 0<u\le p.
\]
An upper bound \(H_K(a_*,p)\) is as follows. Put \(a_+=\max(a_*,0)\). If \(p=0\) or \(b_*a_+\ge c_*p\), use \(c_*a_+\). Otherwise use the larger of \(c_*a_+\) and \((c_*p+b_*a_+)^2/(4b_*p)-2p\). To verify it, maximize first in \(v\). For \(u\le b_*a_+/c_*\) the maximum is \(c_*a_+-2u\). Otherwise it is \((c_*u+b_*a_+)^2/(4b_*u)-2u\), a convex function of \(u\); its maximum on the remaining interval occurs at an endpoint. This bound is nondecreasing in \(p\) by the supremum description. It is convex in \(a_*\): for fixed \(u\) the quadratic branch joins its linear continuation with identical derivative at \(a_+=c_*u/b_*\); taking their supremum and replacing negative arguments by zero preserves convexity and monotonicity. We obtain
\[
 B_WS\le 2f(w+O)+(K-3)P_w+H_K(a_*,p)b+2p(\Delta+C)+Kfd'-2Z_C. \tag{16}
\]

### A.5. Fractional weights, rectangles and the cost of changing packings

Take an optimal capped weight \(\mu\) defining \(\psi_G\), and write \(m_\mu=M^{-1}\sum_g\mu_g d_g\), \(\alpha=(lM)^{-1}\sum_g a_gd_g\). From (7), the capacity of \(\mu\), and \(\mu_g\le1/2\),
\[
 m_\mu\le L\psi_G+D_0/4,\qquad
 2m_\mu\le(1+z)\psi_G+(a+D_0)/2,\qquad
 B_1\psi_G\le t+(K-1)m_\mu. \tag{17}
\]
For the last inequality sum (14) with weights \(\mu_g\), subtracting the self term from each closed neighborhood. The \(W\)-only version gives
\[
 B_W\psi_G\le w+(K-1)f\psi_G/2+(K+1)b/4+(K-1)(C+O)/4. \tag{18}
\]
Indeed let \(m_w,m_b\) denote the analogous two weighted masses. The immediate bound is \(w+(K-1)m_w+Km_b\); now \(2m_w+m_b\le f\psi_G+(C+O)/2\) by (7), and \(m_b\le b/2\).

Summing the full row inequality instead over the packings \(X_h\) gives
\[
 B_1 I\le pt-\alpha+(K-1)J. \tag{19}
\]
For each \(h\) every neighborhood sees at most one member of \(X_h\), and sees none if its center is in \(Z_h\). When summing over \(h\in P\), these exclusions subtract exactly the mass \(\alpha\) from the upper bound. An additional lower bound is \(\alpha\ge p a'-L(xp-b_{00})-pD_0/2\): on the opposite packed rows subtract \((r-a_g)d_g\) from \(r d_g\) and use (7). Applying (6) to each \(S_h\) and \(R_i\) also gives, with \(B_G=K(1-x/2-c\psi_G)\),
\[
 B_Gp\le Ka+b,\qquad B_Gf\le K(w-O)+t-a-C. \tag{20}
\]

The unpadded rectangle estimate is \(SS'\le2(f'P+fP')\). For each pair of cores a token covers weight at most twice its row membership plus twice its column membership. One can subtract the weight of the token itself when counted in both directions. More precisely, for a token \((g,h)\), its normalized total upper contribution is
\[
 2p_g(f'-z'_h/k)+2p'_h(f-z_g/l)-p_gp'_h.
\]
Summing this expression over tokens and dividing by \(M\) still bounds \(SS'\). On the rectangle restricted in *both* coordinates to the corresponding \(W\)'s, tokens with a coordinate at the corresponding packing center cannot contribute. The full opposite core is a subset of a residual in its own factor; it need not lie outside the packing neighborhoods of the first construction. For a concrete example take two paths 0–1–2, packing {0} in each, and tokens (0,0), (0,1), (1,0), (2,2). Both leftover regions are {2}, both residual cores are {0}, and the token (0,0) covers the entire core rectangle.

For clarity, the following exchange also controls packings of *nonmaximum* size. If \(Q\subseteq G\) has size \(\xi k\), write \(a_Q=M^{-1}\sum_{g\in Q}d_g\). Reversing (2) gives the identity
\[
 a_Q=(2-y)\xi-(e+y)+2B_Q+C_Q+E_Q+(2-y)z_Q. \tag{21}
\]
The subscripted quantities belong to the partition formed with \(Q\). Thus every such packing has a linear lower bound of slope \(2-y\). It admits the following iteration. Suppose every packing in \(G\) has lower bound \(a_Q\ge K_G\xi-(e+y)\), with \(2-y\le K_G\le2\). For an arbitrary packing in \(H\) of size \(pl\), summing over its \(X_h\) and using (8)–(9) proves
\[
 p[K_G x-(e+y)]\le zt+LC+K_G(B-d')+p(d'+O)/2
 \le (2-x)z+C+2B+E. \tag{22}
\]
Here \(L\le1\). From (2), \(p+z\le p+(e+x-p)/(2-x)\), an increasing function of \(p\) bounded by \(y+2e/(2-x)<1\) for \(t\le0.71\). Also \(K_G\ge L\), \(K_G\le2\), \(t\le2-x\), and \(2O\le E\). Applying (21) in the other orientation now increases its slope from \(2-x\) to \(2-x+[K_Gx-(e+y)]_+\). The increase is at most \(x\), since \(K_G\le2\) and \(x-y\le e\). Start with both old slopes and iterate monotonically. Their bounded limits take the form
\[
 K_G=2-y+\beta_G,\quad K_H=2-x+\beta_H,
 \quad \beta_H=[K_Gx-e-y]_+,\quad \beta_G=[K_Hy-e-x]_+. \tag{23}
\]
In the certificate the equality is relaxed by keeping the lower affine bound, nonnegativity and the just-proved upper bounds on the increases. Equation (21) with these slopes applies individually to every packed column, to every leftover packing and to a maximum packing. In particular with \(J_Y=(lM)^{-1}\sum_i\sum_{g\in Y_i}d_g\),
\[
 J\ge K_G I-p(e+y),\qquad
 K_G Y-f(e+y)\le J_Y\le LY+fD_0/2,\qquad a'\ge K_G x-e-y. \tag{24}
\]
The upper bound follows by summing (7) and noting that each row occurs in at most \(s\) packings. With (5) this proves the proposed linear leftover exchange while retaining its size-deficit term.

For the original integer cores \(U_i\), \(Y_i\subseteq U_i\) and the complementary token mass is indeed the full core token mass minus \(J_Y\). Inserting the integer version of (5) into (24) already gives the explicit estimate
\[
 J_Y\ge f[(2-y)x-e-y]-(2-y)(E-2O-q),
\]
where \(q\) is the normalized number of deleted triples. The complementary part can still cover vertices of a crossed rectangle. Equations (24)–(26) use the positive mass of \(Y\) directly to constrain the next packing choice, without requiring the fractional core to contain the integer packing.

Finally choose, independently in each factor, a packing minimizing
\[
 m_H=a_Q+2(y-|Q|/l),\qquad m_G=a_Q+2(x-|Q|/k)
\]
with the corresponding orientation for \(a_Q\). Denote its relative size in \(H\) by \(p\). This is a finite minimization over actual packings. For the original maximum-packing partition, denoting by primes the data from reversing factors, minimality gives
\[
 m_H\le a,\qquad x m_H\le J'+2F'_0,\qquad f'm_H\le J'_Y+2(f'y-Y'). \tag{25}
\]
These follow by comparison with the maximum packing, then with each extracted packing separately. Form a second partition using this minimizing packing. Equations (2), (5), (7), (10), (13), (15) and (16) apply using its own \(p\), budgets and cores. The packing ratio in the pair estimate for \(H\) remains \(y\). The fractional parameters belong to the original factors. For this partition, \(pm_G\le J+2F_0\) and \(f m_G\le J_Y+2(fx-Y)\). Substitution into (9), (11), (24) yields the four inexpensive closure constraints used in the code:
\[
\begin{aligned}
 pm_G&\le V+LC,\\
 pm_G&\le V+L(C-C_P+xp-b_{00})+pC_P/2,\\
 pm_G&\le V+L(C-C_P)+(1+z)(xp-b_{00})+p(d'+O)/2,\\
 fm_G&\le Lfx+fD_0/2+2(E-2O-3\Delta/7),
\end{aligned}\tag{26}
\]
where \(V=zt+2(B-d')+p(d'+O)/2\). For the first three inequalities use \(F_0\le B-d'\) and \(2\ge L\); for the last use (5). In the second partition the LP uses (15)–(16) without subtracting \(2Z_C\); dropping that nonnegative improvement is valid. These extra partitions test the information discarded by a single choice of maximum packing.
