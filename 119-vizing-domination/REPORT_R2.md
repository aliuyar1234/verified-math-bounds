# Round 2. A lower bound for domination in Cartesian products

**Theorem.** For all finite simple graphs, \(\gamma(G\square H)\ge(13777/20000)\,\gamma(G)\gamma(H)\). This gives **0.68885**, compared with 0.66719 in Round 1. The proof uses exact rational certificates. Section 8 distinguishes the exact finite-LP extremum from the unlinearized obstruction at 0.68893494. The argument awaits independent mathematical review.

A row that saves a token in one factor has fewer ways to cover missed vertices in the other. The proof counts both uses of the same tokens, then repeats the count with a packing chosen to carry less token mass. Exact arithmetic checks which combinations can coexist.

## 1. Definitions and the partition count

All graphs are finite, simple and undirected. An empty factor gives zero on both sides. For nonempty factors put \(k=\gamma(G),\ l=\gamma(H),\ M=kl\), and let \(D\) be any dominating set in \(G\square H\). Write \(d_g=|\{h:(g,h)\in D\}|\), \(t=|D|/M\), \(e=3t-2\). A *packing* is a set with pairwise disjoint closed neighborhoods. Write \(u=\rho(G),v=\rho(H), x=u/k,y=v/l\). Vertices dominating a demand set can be chosen anywhere in its graph. Write \(\gamma_F(S)\) for their minimum number. Pair vertices of \(S\) having a common dominator until no pair remains. The survivors form a packing \(X\), and one center per pair and one per survivor give
\[
 2\gamma_F(S)\le |S|+|X|\le |S|+\rho(F). \tag{1}
\]

The following partition originates with Aliabadi and Krop. Select a packing \(P\) in \(H\), initially of any size \(r\). Put \(p=r/l\), \(W=V(H)\setminus N[P]\), \(s=\gamma_H(W)\), \(f=s/l\), \(z=p+f-1\). We have \(0\le z\le p\) because \(P\) and the \(s\) centers dominate \(H\), and \(s\le l\). Partition \(W\) into parts \(\pi_i\) assigned to these centers. Define \(T_i=\{g:D_g\cap\pi_i\ne\varnothing\}\) and \(R_i=V(G)\setminus N[T_i]\). The tokens in row \(g\in R_i\) must dominate all of \(\pi_i\) from that row. Their columns outside \(P\), and the original centers for all remaining parts, dominate \(W\).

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

## 2. Exactly how much the fractional core costs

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

## 3. Row counts and two packings charged to the same tokens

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

## 4. Row domination, including the leftover region alone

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

## 5. Fractional weights, rectangles and the cost of changing packings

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
Summing this expression over tokens and dividing by \(M\) still bounds \(SS'\). On the rectangle restricted in *both* coordinates to the corresponding \(W\)'s, tokens with a coordinate at the corresponding packing center cannot contribute. The full opposite core is a subset of a residual in its own factor; it need not lie outside the packing neighborhoods of the first construction. For a concrete example take two paths 0–1–2, packing {0} in each, and tokens (0,0), (0,1), (1,0), (2,2). Both leftover regions are {2}, both residual cores are {0}, and the token (0,0) covers the entire core rectangle. The atlas test also found 80 opposite packing-center incidences in the integer residuals. The graph script checks the unpadded, overlap-corrected and restricted rectangles. The main scalar certificate needs only the unpadded full rectangle.

For clarity, the following exchange also controls packings of *nonmaximum* size. If \(Q\subseteq G\) has size \(\xi k\), write \(a_Q=M^{-1}\sum_{g\in Q}d_g\). Reversing (2) gives the identity
\[
 a_Q=(2-y)\xi-(e+y)+2B_Q+C_Q+E_Q+(2-y)z_Q. \tag{21}
\]
The subscripted quantities belong to the partition formed with \(Q\). Thus every such packing has a linear lower bound of slope \(2-y\). It admits the following iteration. Suppose every packing in \(G\) has lower bound \(a_Q\ge K_G\xi-(e+y)\), with \(2-y\le K_G\le2\). For an arbitrary packing in \(H\) of size \(pl\), summing over its \(X_h\) and using (8)–(9) proves
\[
 p[K_G x-(e+y)]\le zt+LC+K_G(B-d')+p(d'+O)/2
 \le (2-x)z+C+2B+E. \tag{22}
\]
Here \(L\le1\). From (2), \(p+z\le p+(e+x-p)/(2-x)\), an increasing function of \(p\) bounded by \(y+2e/(2-x)<1\) for \(t\le0.70\). Also \(K_G\ge L\), \(K_G\le2\), \(t\le2-x\), and \(2O\le E\). Applying (21) in the other orientation now increases its slope from \(2-x\) to \(2-x+[K_Gx-(e+y)]_+\). The increase is at most \(x\), since \(K_G\le2\) and \(x-y\le e\). Start with both old slopes and iterate monotonically. Their bounded limits take the form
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

## 6. How the universal certificate is checked

The computation has two logically distinct steps. First, every pair of nonempty graphs and every product dominating set determines numbers satisfying the displayed inequalities. This step uses no graph enumeration. Second, rational linear inequalities bound their possible range. The executable definition of the finite relaxation is `make` in `r2_certificates.py`. All mass variables are nonnegative. It includes both orientations, the scored packings in (25), and the trivial size and budget bounds in (2), (5), (7), (13), (17), and (24). For instance \(S\le t\), \(J_Y\le ft\), \(I\le xy\), and \(J\le xy+e+x-y\) in the maximum orientation, since the last bound of (7) gives \(J\le(1+z)I+y(O+d')\). The parameter called `phi` in code is the **capped** parameter \(\psi\). It may be less than the usual fractional domination ratio. In both orientations \(\psi\le t\).

For the initialization of numerical intervals, write \(b_0=e+x-y\) for the available maximum-packing budget. Equations (2) and (5) imply \(z\le b_0/(2-x)\), \(D_0\le b_0\), \(\Delta\le7b_0/3\) and \(S\ge t-y(1-x)-7b_0/3\): the coefficient on each of \(B,C,E\) is at most \(7/3\). Combining the \(K=2\) case of (17) with its two upper bounds yields \((3-3y)\psi_G\le2t+b_0\) and \((3-2y-z)\psi_G\le2t+(a+b_0)/2\). For the first bound use \(z\psi_G+D_0/2\le b_0\), itself a consequence of (2). All denominators are positive for the tested range. The lower bound \(S/(2f)\le\psi_G\) is used when tightening the same interval. In the scored partition (25) gives \(p\ge y-a/2\) because its center mass is nonnegative.

For a rectangular box in \((x,y)\), a product variable \(v=ab\) for known intervals \([a_0,a_1],[b_0,b_1]\) is relaxed using the four inequalities
\[
 v\ge a_i b+b_i a-a_ib_i\ (i=0,1),\qquad
 v\le a_0 b+b_1 a-a_0b_1,\quad v\le a_1 b+b_0 a-a_1b_0.
\]
Each follows by multiplying two signed differences. Equivalent expansions of the same product share elementary monomial variables. The convex bound in (16) is majorized by its secant over the threshold interval using the upper endpoint of \(p\). Interval bounds for all variables use rational arithmetic. The ordered triangle is covered by repeated bisection; trimming uses \(0\le y-x\le3T-2\) when testing \(t\le T\).

Here is the arithmetic check underlying every discarded box and every tightening. Write the LP rows as \(c_j+v_j\cdot X\ge0\), variable bounds as \(l_i\le X_i\le u_i\), and objective as \(h\cdot X\). For **any** nonnegative rational multipliers \(\lambda_j\), set \(q=h-\sum_j\lambda_jv_j\). Every feasible point obeys
\[
 h\cdot X\ \ge\ -\sum_j\lambda_jc_j+
 \sum_i q_i\begin{cases}l_i&q_i\ge0,\\u_i&q_i<0.\end{cases} \tag{27}
\]
A floating-point simplex solver proposes multipliers from an elastic LP. The script rounds them to nonnegative fractions and recomputes (27) exactly; it never uses the reported floating-point objective as a proof. Tightening applies the same argument to individual coordinates with either sign, rounding the resulting bounds *outward*. An empty interval proves an empty box. The maximum packing comparison covers \(t\ge 0.70\) immediately for the present theorem, so all domain restrictions used in (22) hold throughout the calculation.

For the exact optimum of the finite LP system, `r2_optimize.py` first orders the boxes by (27). On a potentially minimizing feasible box it takes a proposed simplex basis, reconstructs the primal vector and dual multipliers by exact rational linear algebra, checks every row and bound, and verifies equality between its objective and (27). No objective value is accepted on the strength of solver tolerance. The `--full` option prints the complete extremal vector, including the lifted product coordinates. The outer LP can admit products different from their true values. A separate exact point of the unlinearized scalar constraints is given below.

## 7. Graph falsification and the sharp local examples

`r2_stress.py` runs the Round 1 atlas pairs and all small dominating sets again, adds every nonempty graph of the full seven-vertex atlas as a factor, and runs all fourteen named families from Round 1. The atlas pairs through four vertices use an optimal dominating set. The exhaustive line through three vertices uses *every* dominating set. Each of the 1,252 full-atlas factors is paired with one of two small partners. Independent exhaustive cover enumeration also checks every demand subset of every atlas factor against all four bounds in (6). Larger named products use the two original deterministic constructions. For every tested set the script checks domination directly before evaluating the inequalities in both orientations. It also checks the alternative scored partitions. The finite examples test identities derived before restricting the theorem proof to a small value of \(t\); no graph with ratio below one is needed to exercise the local estimates.

For fractional cores and capped fractional packing numbers the graph script reconstructs **both** a rational primal and a rational dual optimum, checks feasibility, and checks equality of costs. For the larger ordinary factor-cover problems it uses Round 1's zero-relative-gap integer solver. The scored packing uses an integer-weight independent-set recurrence. In the split graphs the factor parameters also have direct certificates. On the \(a\)-subsets of an \(m\)-set take the point stars and one center for every disjoint pair, with the centers forming a clique. Then \(\rho=1\) and \(\gamma=m-a+1\): using \(m-j\) stars leaves \(\binom ja\) elements, each additional pair center covers at most two, and \(m-a+1\) stars suffice. The integral lower bound is minimized exactly by the formula in the script. Weight \(1/a\) on the stars is a fractional cover. Uniform weight \(1/\binom{m-1}{a-1}\le1/2\) on the elements is a matching fractional packing. Thus the usual and capped packing ratios both equal \(m/[a(m-a+1)]\). They approach \(1/2\) and \(1/3\) for the two arities. The explicit product checks include the two-strip construction with a nonempty residual in each orientation, even on the 933-vertex ternary factor. The largest symbolic cases check the factor parameters by exact class counts.

The key gain over Round 1 cannot be explained by changing the numerical cutoff alone. A cheap witness in a packing block must now pay from the isolated-column budget (8). When the same tokens are also charged to opposite packing rows, (10)–(12) restrict how much of that budget they can use twice. At small packing ratios the affine row bounds (6) and their row-dependent combination (16) still apply. The test scripts evaluate these steps separately.

Reproduction used Python 3.13.13, NetworkX 3.7, NumPy 2.5.5, SciPy 1.18.1, HiGHS Python bindings 1.16.1 and python-flint 0.9.0. From this directory run:

```sh
uv run --python 3.13.13 --with networkx==3.7 --with numpy==2.5.5 --with scipy==1.18.1 python -u r2_stress.py
uv run --python 3.13.13 --with numpy==2.5.5 --with scipy==1.18.1 --with highspy==1.16.1 python -u r2_certificates.py
uv run --python 3.13.13 --with numpy==2.5.5 --with scipy==1.18.1 --with highspy==1.16.1 --with python-flint==0.9.0 python -u r2_optimize.py
```

Exact output of `r2_stress.py`:

```text
atlas optimal products 171 exhaustive dominating sets 2530 opposite packing-center incidences 80
named families 14 product dominating sets 210
full atlas through seven vertices, one product per nonempty factor 1252
full atlas demand sets, all four local covering bounds 144922
P3 square: both residuals {0}, W={2}, token (0,0) covers their rectangle
explicit split square m,a,n,gamma,core 5 2 30 4 1
explicit split square m,a,n,gamma,core 8 2 246 7 3
explicit split square m,a,n,gamma,core 9 3 933 7 5
all exact graph comparisons passed
```

The unlinearized obstruction is rational. In the symmetric ordering used by `r2_witness.py`, the original partition has the following exact values (finite decimals denote rationals):

| quantity | value | quantity | value |
|---|---:|---|---:|
| \(t\) | .68893494 | \(x=y\) | .0307083908 |
| \(A\) | .0139698330 | \(B\) | .0000417445 |
| \(h=E\) | .0520146190 | \(z=O=d'\) | 0 |
| \(\Delta\) | .1213674443 | \(\psi\) | .4680076452 |
| \(P_w\) | .2537091076 | \(P_b\) | .0140146888 |
| \(P_a\) | .0022954265 | \(I\) | .0009012609 |
| \(J\) | .00040126416 | \(J_Y\) | .0157169688 |
| \(b_{00}\) | .0001875849 | \(fx-Y\) | 0 |

Both scored packings have relative size \(x\). Their partition parameters are \(A=.0139797038\), \(B=O=z=d'=0\), \(\Delta=.1210096815\), \(E=.0518612921\), \(P_w=.2533815010\), \(P_b=.0144512063\). `verify_barrier` supplies every remaining coordinate, including the row-overlap terms and packing slopes. It checks the unlinearized inequalities, then evaluates every lifted LP product by actual rational multiplication and checks every LP row again. This point proves that the scalar method recorded here cannot yield 0.70, 0.75 or 1. It is an obstruction in the counting model. No pair of graphs is claimed to realize it.

At this point almost all the budget left after paying \(A\) is spent on the fractional-core loss: \(7h/3-\Delta=1/30000000000\). The Fano example proves that the coefficient itself is sharp on isolated demands. A way forward would have to constrain how such demands overlap *in one product dominating set*, or use further information beyond these scalar budgets. The ordinary fractional-domination bound by itself already allows both split families above.

## 8. Universal constant and extremal calculation

The rational box certificate proves first \(t\ge86/125\), then \(t\ge551/800=0.68875\). To see the logical implication, any counterexample in the tested interval supplies feasible coordinates in one of the boxes, by Sections 1–6. On that box (27), or a contradictory pair of rational coordinate bounds, excludes its strict inequality \(t<T\). Applying this to a minimum dominating set proves the theorem. The gain over \(2/3\) is \(53/2400\); Round 1's gain was \(157/300000\).

Exact output of `r2_certificates.py`:

```text
Fano fractional/integral loss per block: 7/3 3
split a,m,n,gamma,rho,psi: 2 8 246 7 1 4/7
split a,m,n,gamma,rho,psi: 2 32 108408 31 1 16/31
split a,m,n,gamma,rho,psi: 2 101 12253926 100 1 101/200
split a,m,n,gamma,rho,psi: 2 1001 124750376751 1000 1 1001/2000
split a,m,n,gamma,rho,psi: 3 9 933 7 1 3/7
split a,m,n,gamma,rho,psi: 3 30 5941840 28 1 5/14
split a,m,n,gamma,rho,psi: 3 99 11205449508 97 1 33/97
split a,m,n,gamma,rho,psi: 3 999 13599642757645008 997 1 333/997
unlinearized rational witness t,x,y: 34446747/50000000 76770977/2500000000 76770977/2500000000
witness checks: all scalar inequalities and all lifted rows with exact products passed
exact box certificate: 2/3 86/125 leaves 50
exact box certificate: 86/125 551/800 leaves 169
```

**Further exact subdivision.** Starting at the proved endpoint \(551/800\), divide the ordered parameter domain into 16 strips in \(x\), then apply (27) and the same exact tightening and bisection separately to each. The 321 accepted leaves cover the entire domain up to \(13777/20000\). This sharper subdivision proves the headline theorem. Reproduce the final interval using `r2_certificates.py --lower .68875 --slices .68885` with the certificate environment above. The exact gain over \(2/3\) is \(1331/60000\), over 42 times the Round 1 gain.

The certificate call for this last successful interval returned:

```text
551/800 13777/20000 (True, 321)
```

The corresponding 16-strip run on \(0.68885\le t\le0.68890\) was inconclusive at the chosen mesh. The first unresolved square had both coordinates in \([50813/1638400,1281953/40960000]\); the computed rational lower certificate there was about 0.6888992464. A separate single-domain run at 0.68888 also reached the mesh cutoff. These runs supply no graph example. The exact conclusions about the unlinearized scalar optimum are
\[
 \boxed{0.68885\ \le\ \inf t\ \le\ 0.68893494}.
\]
The width of this certified interval is exactly \(4247/50000000=0.00008494\). Even perfect optimization of these scalar constraints leaves more than 0.011 to reach 0.70.

**Exact finite-relaxation optimum.** The refinement retained 378 non-excluded LP boxes after exact empty-interval checks. Take the upper endpoint \(689/1000\), start at the already proved lower bound \(86/125\), refine against \(68886/100000\) and stop at coordinate width \(1/1000\). In each surviving leaf retain its exact lower cut (27) as well as the rebuilt tightened LP. Retaining the cut allows equivalent auxiliary dual optima to round differently without affecting the proof. Boxes above the upper endpoint already satisfy the resulting theorem. The following is the exact minimum over this finite relaxation, achieved by a rational primal point and matched by the rational lower certificate. It is also a universal graph lower bound.

```text
c_LP = 32254107887378612048284344228348285856936638946180369028886405402470075109507308559651168850557379796846630103577024283346793584227904076258977867928483412050952283518719330349365688519095736393/46826636372235080509625622338294103177183127197793846428434830736481905335299460140626745794635513286252305048269748304672676200853452406450205108148253220001461994583229078823644885942272000000
```

Numerically, \(c_\mathrm{LP}\approx0.688798307677\). The attaining box for each of \(x,y\) is \([91353/512000,183529/1024000]\). Its packing coordinates are \(x=91353/512000\) and

```text
y = 8159482427330548145982287311328306687490298872366591003121235564803086433602564115800204474074820779267796572941236000006924186355360511887232583890330919908816979072948356093130540981757/45729137082260820810181271814740335133967897654095553152768389391095610679003379043580806440073743443605766648700926078781910352395949615674028425926028535157677729085184647288715708928000
```

The rest of the 468-coordinate point is fixed by the basis below. Indices start at zero in `make`'s variable and constraint order. Set each nonfree variable to its indicated upper bound, or to its lower bound if unlisted. Solve the active equalities for the free variables. `r2_optimize.py --extremal --full` prints every resulting fraction and verifies every constraint and the dual objective in the attaining box. Running without `--extremal` verifies the global comparison of all retained boxes and checks the discarded regions. The two packing ratios in this *linear outer* extremum differ from those in the unlinearized obstruction in Section 7.

<details><summary>Exact primal and dual basis for the attaining box</summary>

```text
free 0 2 3 4 5 6 7 8 11 13 14 15 16 18 19 20 21 22 23 24 25 26 27 28 30 31 32 33 34 35 37 38 39 40 41 42 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 70 72 73 74 75 76 77 78 81 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 100 101 102 103 104 105 107 108 109 110 111 112 114 115 116 117 118 119 120 121 122 123 124 125 126 127 128 129 130 131 132 133 134 135 136 137 138 140 141 142 143 144 145 146 147 148 149 150 151 152 153 154 155 156 160 161 162 163 164 165 166 168 169 170 171 172 173 174 176 177 178 179 180 181 182 183 184 185 186 187 188 189 190 191 192 193 194 195 196 197 198 199 200 201 202 203 204 205 206 207 208 209 210 211 212 213 214 215 216 217 218 219 220 221 222 223 224 225 226 227 228 229 230 231 232 236 237 238 239 240 241 242 244 245 246 247 248 249 250 252 253 254 255 256 257 258 259 260 261 262 263 264 265 266 267 268 269 270 271 272 273 274 275 276 277 278 279 280 281 282 283 284 285 286 287 288 289 290 291 292 293 294 295 296 297 298 299 300 301 302 303 305 306 307 308 310 312 313 314 315 316 317 318 319 320 321 322 323 327 328 329 330 331 332 333 334 335 336 337 338 339 340 341 342 343 344 345 346 347 348 349 350 351 352 353 354 355 356 357 358 359 360 361 362 364 365 366 367 369 371 372 373 374 375 376 377 378 379 380 381 382 386 387 388 389 390 391 392 393 394 395 396 397 398 399 400 401 402 403 404 405 406 407 408 409 410 411 412 413 414 415 417 418 419 420 421 422 423 424 425 427 429 430 431 432 434 435 436 437 438 439 440 441 443 444 445 446 447 448 449 450 452 454 455 456 457 459 460 461 462 463 464 465 466 467
active 4 9 11 17 21 22 25 27 28 29 30 33 35 48 51 55 60 62 70 73 76 91 95 99 105 119 120 125 130 135 139 144 145 149 158 160 164 166 167 175 176 181 182 186 190 200 204 208 213 222 225 231 233 238 243 247 249 256 258 261 262 265 267 268 269 270 273 275 279 288 291 295 300 302 310 313 316 329 331 339 345 348 359 360 370 375 379 384 385 393 398 400 404 406 407 415 416 421 422 432 435 440 444 448 453 462 465 469 473 478 483 490 495 496 498 504 505 509 510 518 523 531 533 534 540 554 573 582 583 587 588 602 605 620 627 630 641 651 657 663 670 675 677 683 686 692 694 701 707 714 721 724 730 738 740 748 750 757 762 767 771 778 783 785 791 792 798 799 801 806 812 818 825 829 832 839 846 849 860 866 870 881 887 894 901 908 915 922 929 935 942 947 948 956 957 961 970 975 983 985 986 992 993 1025 1029 1034 1035 1039 1040 1054 1057 1072 1079 1086 1087 1093 1103 1109 1115 1122 1127 1129 1135 1142 1149 1155 1162 1169 1172 1186 1188 1196 1198 1205 1210 1215 1219 1227 1231 1233 1239 1240 1246 1247 1253 1254 1260 1266 1273 1280 1283 1287 1294 1301 1308 1314 1322 1329 1335 1337 1342 1349 1356 1363 1366 1377 1383 1388 1392 1400 1402 1407 1414 1416 1419 1420 1429 1431 1434 1439 1441 1444 1446 1447 1449 1453 1455 1460 1480 1483 1487 1493 1498 1507 1511 1517 1518 1520 1528 1534 1535 1545 1546 1552 1557 1566 1571 1577 1580 1586 1587 1593 1600 1606 1609 1613 1620 1626 1630 1634 1642 1644 1645 1649 1658 1661 1662 1671 1673 1676 1678 1683 1686 1688 1689 1691 1695 1697 1702 1725 1729 1735 1740 1749 1753 1759 1760 1762 1765 1770 1776 1777 1787 1788 1794 1799 1808 1813 1819 1822 1828 1829 1835 1842 1848 1851 1855 1862 1868 1873 1876 1891 1893 1898 1899 1904 1905 1906 1913 1919 1922 1932 1938 1939 1945 1949 1952 1953 1957 1967 1976 1977 1981 1985 1994 1999 2002 2017 2019 2025 2028 2035 2041 2044 2060 2061 2067 2071 2072 2074 2075 2088 2089 2098 2099 2103 2107 2116 2118 2122 2127
upper 
```

</details>

The global minimum of the *unlinearized* inequalities has a certified lower endpoint from the graph-independent box calculation and the exact upper endpoint \(34446747/50000000=0.68893494\) from Section 7. The exact minimum of that nonlinear system has not been determined. The exact optimum above is for the finite linear relaxation used in the proof. Neither endpoint identifies a graph extremizer or an upper bound on the best universal coefficient for actual graphs.

## Sources

The packing-block partition and its \(2/3\) aggregate bound are due to Mohsen Aliabadi and Elliot Krop. [A 2/3 Bound for Vizing's Conjecture, version 3](https://arxiv.org/abs/2607.01109v3)

The demand-pairing estimate and the higher-capacity packing approach are discussed by Raphael Steiner. [A constant-factor step towards Vizing's conjecture](https://arxiv.org/abs/2606.14414)

The fractional product bound is due to David C. Fisher. [Domination, Fractional Domination, 2-Packing, and Graph Products](https://doi.org/10.1137/S0895480191217806)

The triple-matching ingredient of (4) is the three-uniform case of the fractional matching bound of Zoltán Füredi. Section 2 gives the needed case directly. [Maximum degree and fractional matchings in uniform hypergraphs](https://doi.org/10.1007/BF02579271)
