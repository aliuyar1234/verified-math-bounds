"""Write checked exact comparisons and the self-contained proof from the foundational text."""
import json,re
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from decimal import Decimal
from math import ceil,floor
ROOT=Path(__file__).resolve().parents[1]
def up(v,n=7):return f'{Decimal(ceil(v*10**n))/10**n:.{n}f}'
def down(v,n=6):return f'{Decimal(floor(v*10**n))/10**n:.{n}f}'
d=json.loads((ROOT/'r5_weights.json').read_text())
r={e['id']:F(e['bound']) for e in d['identities']}
before=json.loads((ROOT/'r4_weights.json').read_text());rr={e['id']:F(e['bound']) for e in before['identities']}
def vals(results):
    universal=min(v for k,v in results.items() if k in ('outer','kl') or k.startswith('klstep'))
    return (1+min(universal,results['kluniform']),universal,min(v for k,v in results.items() if k=='two' or k.startswith('twostep')),min(v for k,v in results.items() if k=='one' or k.startswith('symstep'))/2)
new=vals(r);old=vals(rr)
# Published comparison values; these do not occur in the certificate.
external=[F('5.286816985'),F('4.286816985'),F('7.792457'),F('3.1434084925')];targets=[F(5),F(4),F('5.25'),F('2.5')]
labels=['Covering $C_{18}$','Universal $c_{\\rm KL}$','Two-law $c_{\\rm ent}$','One-law $c_{\\rm sym}$']
rows=[]
for nm,x,y,z,t in zip(labels,new,old,external,targets):
    assert x < t
    rows.append(f'| {nm} | {up(x)} | {down(y-x)} | {down(z-x)} | {down(t-x,7)} |')
intro='# Track 131, Round 5\n\n'+'''If a nonempty finite subset $A$ of a binary vector space satisfies $|A+A|\\le K|A|$, then at most $2K^{4.9980864}$ translates of a single subspace of size at most $|A|$ cover $A$. Both entropic bounds cross their requested thresholds as well. The proof starts from the elementary coefficient 16. Song–Yue's published diagonal bound implies the universal KL comparison used in the fourth column.

| Quantity | Strict R5 upper bound | Gain over R4 | Gain over Song–Yue | Margin below 5, 4, 5.25 or 2.5 |
|---|---:|---:|---:|---|
'''+ '\n'.join(rows)+'\n\nThe three margin columns round down. The comparison uses Song–Yue’s $1057363397/200000000$ for covering, $857363397/200000000$ for the diagonal, $7792457/1000000$ for the two-law coefficient, and $1257363397/400000000$ for the one-law coefficient. The terminal uniform-set and universal KL witnesses are checked separately. [Certificate data](r5_weights.json) · [Standalone verifier](r5_cert.py) · [Song–Yue manuscript](https://arxiv.org/abs/2608.30336v2)\n\n'
body=(ROOT/'R4_PROOF.md').read_text().split('## 1. Statements',1)[1].split('## 8. Discovery and replay',1)[0]
body='## 1. Statements'+body
body=body.replace('$M\\le t_0+$c+1$k$','$M\\le t_0+(c+1)k$')
oldpar=next(x for x in body.split('\n') if x.startswith('**Contraction.**'))
body=body.replace(oldpar,r'''**Simultaneous contraction.** Write $c$ for the diagonal trial and $g$ for the general trial. The latter asserts $M\le\tau(X)+\tau(Y)+g\,d(X,Y)$. The initialization in Section 2 supplies a finite initial scale for both and for every proposed cyclic source. In each identity the verifier checks $\gamma N-L=\sum_j w_j r_j$ with exact positive rational $w_j$. The outer and general normalizations are their respective original distances. A cyclic branch normalizes by its proposed charge $a_i x+b_i s$. All bootstrap identities may use the three trial hypotheses together. Let $\rho$ be the maximum of the outer output divided by $c$, the general output divided by $g$, and the cyclic branch ratios. Every ratio is strictly below one.

Suppose the three hypotheses hold for all admissible penalties with the proposed coefficients multiplied by $\lambda\ge1$. Since $M_{\tau/\lambda}=M_\tau/\lambda$, division by $\lambda$ gives the unscaled trial coefficients for $\tau/\lambda$. The same implication holds on each chain power because $(\tau/\lambda)^{[N]}=\tau^{[N]}/\lambda$. Conditioning and convolution bounds still hold for the scaled penalty. The identities now reduce each trial coefficient by a factor at most $\rho$. Multiplication by $\lambda$ proves the three hypotheses at scale $\max(1,\lambda\rho)$. Finite iteration reaches one, including when a normalizing distance or charge vanishes. The subsequent general and reference identities use only earlier certified coefficients.''')
pos=body.index('**Coordinate identities.**')
body=body[:pos]+r'''**Channel comparisons added in Round 5.** Let $f,g,h$ be posterior experiments on independent inputs, after conditioning on their independent labels and, in an inner diagram, on the common outer label. Use $h(f)$ for mean output entropy, with the common offset removed when required. An offset cancels in each comparison below.

* For `noise_gain`, let $F,G,H$ be independent conditional draws. The increase from $G$ to $G+F$ is $I(F;G+F)$. Adding independent $H$ can only reduce it. Thus $H(F+G)+H(G+H)\ge H(G)+H(F+G+H)$. Conditioning on $G$ as an extra summand also shows $H(F+H)\le H(F+G+H)$, yielding the entropic Ruzsa triangle used by `triangle`.
* Write $f\star g$ for one input observed through the sum of the two, including both component labels. For `series_gain` take $G$ as the central input and observe $G+F$ and $G+H$. These observations are independent given $G$. Consequently $I(G;G+H\mid G+F)\le I(G;G+H)$, and $h(f\star g)+h(g\star h)\le h(g)+h((f\star g)\star h)$. The second-stage observations determine the two differences with $G$ and conversely. Translation by a known observation preserves posterior entropy.
* For `channel_loss`, refine the conditioning of output $V$ from $K$ to $W$, with $K\subseteq W$. Let $N$ be independent noise from a further posterior experiment. Condition first on its label. Data processing gives $I(V+N;W\mid K)\le I(V;W\mid K)$. At the fine label either output may be shifted by a known quantity. Subtract the two conditional entropy losses and average.
* A conditional coordinate cover on $m\ge2$ forms uses all $m$ faces obtained by omitting one form. Given the common base, expand face entropies in the same coordinate order. Each retained coordinate in a face has at most the conditioning it has in the full tuple. Each occurs $m-1$ times. The sum of face entropies is therefore at least $(m-1)$ times the full conditional entropy. The binary forms extend the chosen base independently, so the centered rank terms also cancel. This proves the `shearer` and `ushearer` rows.
* For `lift_ineq`, replace each formal input by a disjoint copy of a fixed posterior experiment $f$. Condition on all its component labels. Entropy of a formal code is the entropy of its expanded rows and labels, minus the entropy of those labels. Center by $\dim(W)h(f)$. A marked posterior has the expanded conditioning and marked output; subtract $2\tau(f)+h(f)$ from its potential. These are precisely the coordinates of the elementary comparison on independent posterior blocks. The allowed primitives are entropy inequalities for independent inputs, or the direct upper bound proved in this section. The latter uses one constituent summand and then averages the component labels. Replicating an odd-width flag in a typed diagram rounds the spacing up to the next even position. In the exact parity check, replicating one $X$ in the `fiberpos` sum gives positions 0 and 2, both of type $X$. Reverting to positions 0 and 1 makes this check fail.
* In the independent-pair experiment every block may independently flip its own endpoint by its own label. More generally, draw two independent blocks, each with a label $C_i$ and two conditionally independent endpoints. Fixing both labels leaves four independent endpoint draws, and each law is invariant under translation by its own label after the product symmetrization. Thus any subset of the four flips, either within-block permutation, and exchange of the blocks preserve the joint law. A row space supported separately on the two blocks has additive entropy; otherwise its orbit is represented by the lexicographically least transformed reduced basis. Shannon submodularity on these six coordinates proves `cluster_sub`. The finite reduction from a general cyclic law is the same symmetrization argument above. Independent pairs with only one endpoint per label admit the corresponding independent flips.

'''+body[pos:]
pos=body.index('Finally a cyclic or matched')
body=body[:pos]+r'''For a mixture of any finite number of components with probabilities $p_i$, the same argument gives `qensemble`. Assign reference $X$ weight $\alpha_i$ and $Y$ weight $2p_i-\alpha_i$, where $0\le\alpha_i\le2p_i$ and $\sum_i\alpha_i=1$. Both reference row sums are one and each component receives total weight $2p_i$. Summing the pointwise projection transfers and applying the one-law ensemble theorem yields the stored comparison with distance $\sum_{i,j}p_i p_jD(f_i,f_j)$.

'''+body[pos:]
entries=d['identities'];fams=Counter(n[0] for e in entries for n,w in e['weights']);u=entries[-1]
r0=max(r['outer']/F(d['c']),r['genboot']/F(d['general_trial']),*[v for k,v in r.items() if k.startswith('branch')])
rk=max(v for k,v in r.items() if k.startswith('klbranch'))
step_ratio=max(F(e['bound'])/F(e['kl_cap']) for e in entries if e['id'].startswith('klstep'))
same=any(e['id'].startswith('klstep') and e['kl_cap']==u['kl_cap'] and e['bound']==u['bound'] for e in entries)
def recorded_seconds(log):
    match=re.search(r'^real (\d+(?:\.\d+)?)$',(ROOT/'r5_discovery'/log).read_text(),re.M)
    return match.group(1) if match else None
replay,stress=map(recorded_seconds,('replay.log','stress.log'))
timings=f' The exact replay finished in {replay} seconds and the full stress suite in {stress} seconds.' if replay and stress else ''
end=f"""## 8. Exact replay and discovery limits

The common bootstrap uses {len(d['curve'])} cyclic directions and has maximum contraction ratio below {up(r0,12)}. The KL bootstrap uses {len(d['kl_curve'])} directions and has maximum contraction ratio below {up(rk,12)}. In the 29 subsequent universal KL transfers every output is strictly smaller than its input cap. The largest output-to-cap ratio is below {up(step_ratio,12)}. The common diagonal output is below {up(r['outer'],10)} and the simultaneous general output is below {up(r['genboot'],10)}. The verifier checks {len(entries)} identities and {sum(fams.values()):,} positive multipliers. Each identity encodes the multipliers as positive integer numerators with one common denominator. Integer accumulation and rational cancellation check every coordinate.

At the same input cap the universal and uniform terminal outputs {'are exactly equal' if same else 'differ'}. The terminal witness uses {sum(n[0]=='klplus' for n,_ in u['weights'])} uniform-only positivity rows. A failed search for a smaller exponent gives no lower bound for Marton's conjecture. [Discovery notes](r5_discovery/README.md)

**What closed the gap.** Round 4 gave 4.08106698 for the common diagonal and 4.07600391 for universal KL. Round 5 lowers the common diagonal to {up(r['outer'],8)}, and a separate KL recurrence removes another {down(r['outer']-new[1],8)}. In one numerical test at input 4, removing the coarsenings of marked row spaces raised the output from 4.00607370 to 4.01445540. One active Shannon inequality compares two sets of differences to the same input, each omitting a different observation. Pricing two independently conditioned blocks across a grid of lengths moved a later output at the same cap from 4.00062351 to 3.99975854. Refining the cyclic directions and the comparison rows then gave the certified descent. Universal step 9 is the first exact step below four. A numerical test at input 3.95 gave 3.96833740, above its input. [Removed-family comparisons](r5_discovery/price_at_four.log) · [Before the grid](r5_discovery/map4.log) · [After the grid](r5_discovery/mapstar.log) · [Final trial map](r5_discovery/mapdeep.log)

**What changed in the entropic bounds.** Before the final typed search the certified one-law and two-law bounds were {up(r['symstep9']/2)} and {up(r['twostep9'])}. The last seven pairs of identities used additional coarsenings of conditioning spaces, preserving the two input types. Across the certificate there are {fams['channel_loss']} positive channel-loss multipliers, {fams['minor']} minor inequalities, {fams['cluster_sub']} two-label cluster inequalities, {fams['lift_ineq']} substituted inequalities, {fams['klself_match']} recursive KL matches and {fams['klself_mix']} recursive KL mixtures. All selected rows with an ensemble tag use two components. [Final entropic transfers](r5_discovery/entropic_finish.log)

**Separating the effects.** These one-step numerical solves hold scalar input caps fixed at 4.030735 for the common diagonal, 4.532 for the general coefficient, 5.045494 for the doubled one-law cap and 5.374637 for the two-law cap. Only the available rows or the common cyclic curve change. For the one-law theorem, changing the rows alone moves the output below 2.5. At universal KL input 4 the R5 rows give 4.012366 with the R4 common curve, 4.002979 with the R5 common curve, and 3.999288 after adding the dedicated KL curve. The proof uses the unrounded rational identities. [Controlled comparisons](r5_discovery/curve_ablation.log)

| Output | R4 rows, R4 curve | R4 rows, R5 curve | R5 rows, R4 curve | R5 rows, R5 curve |
|---|---:|---:|---:|---:|
| Common diagonal | 4.052787 | 4.041637 | 4.042146 | 4.030679 |
| One-law | 2.519390 | 2.513113 | 2.480807 | 2.473905 |
| Two-law | 5.368795 | 5.357702 | 5.326048 | 5.315683 |

From this directory run `python3 -IBS r5_cert.py` and `python3 -B r5_stress.py`. Add `--fractions` to print the unrounded rational coefficients.{timings} The stress tests include 65,536 exact paired-flip mass comparisons, 192 directly enumerated Dirichlet experiments on the four-element group, and 512 small-bias tests of the decisive star overlaps through rank 123. The latter sum all observations by Hamming weight. Independent Bernoulli inputs have absolute parity bias at most 0.12. Separately, each certified row received 3,000 affine-product and 2,048 sparse nonlinear trials. In the high-rank sparse trials the omitted mass for three or more flips is at most $\\binom{{n}}{{3}}p^3$ when independent flip probabilities are at most $p$. The numerical tolerance is $7\\times 10^{{-8}}$. [Exact replay](r5_discovery/replay.log) · [Stress run](r5_discovery/stress.log)

### Unrounded rational bounds

These are the certificate upper bounds. The decimals in the opening table round strictly upward.

"""
for name,v in zip(labels,new):end+=f'- {name} is at most `{v}`.\n'
(ROOT/'R5_PROOF.md').write_text(intro+body+end)
