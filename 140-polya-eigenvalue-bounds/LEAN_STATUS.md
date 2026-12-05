# Track 140 Lean verification

Lean 4.34.0 and Mathlib v4.34.0 build the project. The full R1 table follows from the standard normalized Dirichlet Fourier and eigenfunction hypotheses. The R2 table and all 1,227 raw shell certificates hold for the specified finite optimization programs. The requested transfer through every physical Gram row fails for the current abstract input records. In dimension two their low spectral data can make the final global matrix negative. The example below has normalized mass 0.9 and satisfies the numerical eigenvalue inequality itself. It distinguishes failure of the proposed bridge from failure of the coefficient for a Dirichlet Laplacian.

| Dimension | R1 Dirichlet coefficient | R2 finite-program coefficient | R2 shells |
|---:|---:|---:|---:|
| 2 | 0.713446 | 0.72532285 | 154 |
| 3 | 0.773984 | 0.78224749 | 119 |
| 4 | 0.813901 | 0.82205650 | 119 |
| 5 | 0.842031 | 0.85005389 | 179 |
| 6 | 0.862862 | 0.87062891 | 119 |
| 7 | 0.878866 | 0.88640800 | 119 |
| 8 | 0.891590 | 0.89876011 | 119 |
| 9 | 0.901904 | 0.90883525 | 120 |
| 10 | 0.910437 | 0.91710296 | 179 |

- `Polya.finite_measure_R1_table` passes the nine bounded-domain bounds through min–max exhaustion with the Dirichlet form-core hypotheses. Its proof uses 11,036 rational integration cells. `Polya.outward_root` gives the general integer root enclosure. [Finite-domain theorem](lean/Polya/FiniteResults.lean) · [PDE inputs](lean/Polya/FourierData.lean)
- `Polya.r2_dimension2` through `Polya.r2_dimension10` each bind the exact global residual, every interior and tail shell, the rounded coefficient and an attaining rational allocation to the same program. In the plane the exact finite-program mass ceiling is 61543534733071650377/44638932187500000000. [R2 certificates](lean/Polya/R2Results.lean)
- `Polya.Coordinates.weighted_coordinate_T`, `weighted_coordinate_U` and `corrected_yang` give the weighted identities and all natural exponents. `Polya.two_trB_le`, `weighted_trHB_upper`, `weighted_trHB_lower`, `block_gradient_projection` and `Polya.WholeGradient.dirichlet_B_squared` give the trace and gradient bounds. [Coordinate identities](lean/Polya/Coordinates.lean) · [Trace bounds](lean/Polya/TraceBounds.lean) · [Gradient Gram](lean/Polya/WholeGradientGram.lean)
- `Polya.EigenfunctionRealization.physical_vector_cap` and `physical_radial_cap` derive the occupation caps. The radial cap takes value one at zero denominator. `Polya.signed_fourth_from_operators` derives the fourth-moment estimate from contractions and the signed trace identity. [Vector cap](lean/Polya/PhysicalVector.lean) · [Radial cap](lean/Polya/OperatorRealization.lean) · [Fourth moment](lean/Polya/FourthFromOperators.lean)
- `Polya.signed_beats_wang_xie` strictly improves the optimized November occupation formula in every dimension at least two. The proof uses a negative right derivative at an attained optimum. `Polya.finite_measure_strict_improvement` transfers one improved coefficient per dimension to the finite-measure setting. [November formula](lean/Polya/WangXieFormula.lean) · [Finite-measure comparison](lean/Polya/FiniteImprovement.lean)

## Why the physical-to-program bridge fails in dimension two

The last required matrix is `Bernstein.D2.glob26`. Set every compressed momentum matrix to zero. Put normalized spectral mass $31/100$ at energy $1/3$ and $59/100$ at energy 1. In the stored 64-coordinate order, this gives $m_a=(31/100)3^{-a}+59/100$, all transition moments zero, fourth trace zero and fixed coordinate one. Test the matrix with top coordinate 1 and lower polynomial coefficients for $-4+3x$ and $-4/3+x$. Its quadratic value is **−4/75**. Lean evaluates the actual sparse matrix and proves `Polya.R2PlanarObstruction.fails_of_two_energy_levels` for the physical monomial array. [Physical arrays](lean/Polya/R2PhysicalMoments.lean) · [Matrix and radial checks](lean/Polya/R2PlanarObstruction.lean)

For these two energies the test polynomials take precisely the values $-1/x$ and $-1/(3x)$. The coordinate measure has mass $2m$ and the occupied tail level is $3x$. Completing the two squares therefore gives the same value directly,
$$
4-\frac83\left(3\cdot\frac{31}{100}+\frac{59}{100}\right)
=-\frac4{75}.
$$

The physical array definitions cover global monomials, shifted Legendre modes, and the three local Bernstein bins for both ordinary and inverse radii. `Polya.DirichletFourierData.r2_global_boxes` proves the global `MomentBox` for all nine stored bases from the original records. Its fourth-trace bound follows from the ordinary gradient contraction. [Global box proof](lean/Polya/R2GlobalBox.lean)

### Realization under the stated input records

The following construction supplies the fields of both records. Lean checks the finite radial sums, the occupation bound and the matrix evaluation. The angular integration, assembly of the records, and Weyl counting argument below are mathematical proofs in this document.

1. Set the domain field of the abstract record to the open disk of radius 200. Its area is $40000\pi$, $\kappa=\pi/10000$ and the mass per state is $\kappa/\pi=1/10000$. Take 3,100 low states of energy $x=1/3$ and 5,900 of energy $x=1$. Set all low coordinate entries and all $A_j$ to zero. Choose tail energies $y_0=1,y_1=3,y_{j+2}=4+j/10000$. For each low state give only the tail level $y=3x$ the coordinate weight $1/x$. Its first row sum is $(3x-x)/x=2$ and its second is $(3x-x)^2/x=4x$. The tail has finitely many levels in every sublevel set. The complete counting function is $10000t+O(1)$, the required Weyl constant for this disk.
2. Write $t=|\xi|^2$. Use `cellHeight true` for the first group and `cellHeight false` for the second on the half-open cells $[j/120,(j+1)/120)$, with zero density past the last cell. Their supports are disjoint. With respect to $dt$, the two masses are $31/100,59/100$ and their first moments are $31/300,59/100$. Each height $h$ satisfies $0\le h$ and $h(1+1.01t/x)\le1$ throughout its cell. These claims are exact rational computations, recorded in `profile_integrals` and `profile_cap`.
3. In a group of size $N$, divide the angles modulo $\pi$ into $N$ equal half-open intervals. Give each state its interval and the opposite sector. On its two sectors set $z_i(\xi)=\sqrt{h(t)}$ and set every other coefficient to zero. Set all coefficients to zero at the origin. At most one coefficient is nonzero at each point. Polar area is $dt\,d\theta/2$, so a state's unweighted integral is $\pi(\int h)/N=\kappa$ and its kinetic integral is $\pi(\int th)/N=\kappa x$. The signed first moments vanish by $\xi\mapsto-\xi$. Products between different states vanish pointwise. All these observables are bounded and compactly supported.
4. Use a complex Euclidean space with orthonormal vectors $u_i,v_i,w_i$ for each low state and one spare unit vector. For an interval's central direction $p$ and perpendicular direction $q$, put $g_{ji}=\sqrt{199x/200}\,p_jv_i+\sqrt{x/200}\,q_j w_i$. These gradients are orthogonal to the low modes and $\sum_j\langle g_{ji},g_{j\ell}\rangle=x_i\delta_{i\ell}$. On an occupied sector choose wave coordinates along $(u_i,v_i,w_i)$ equal to
   $$
   \sqrt h\left(1,\frac{\xi\cdot p}{\sqrt{199x/200}},\frac{\xi\cdot q}{\sqrt{x/200}}\right).
   $$
   The angular distance to either central ray is at most $\pi/(2N)<1/1000$. Therefore $(\xi\cdot q)^2\le t/10^6$ and the sum of squared coordinates is at most $h(1+1.01t/x)\le1$. Add the nonnegative square root of the remaining squared norm in the spare direction. Outside the occupied sectors use just the spare vector. This gives a unit wave with $\langle u_i,e\rangle=z_i$ and $\langle g_{ji},e\rangle=\xi_j z_i$ for every state and frequency.

The abstract records relate the disk to the spectral data through volume and Weyl asymptotics. A genuine planar Dirichlet Laplacian has additional relations between its coordinate operators and its full eigenbasis. The independently parameterized `PlanarRows` uses that structure to obtain the inverse-trace budget. The example above violates precisely the polynomial consequence needed by `glob26`. Also, the interior local matrices enter as base plus radius times slope. The first slope alone has value $-2m$ on the vector $(1,-1,0,\ldots)$ in a bin of mass $m$.

The separate theorem `WholeGradient.dirichlet_B_squared` also takes a `WholeGradient s F` as an explicit argument. The global box proof above uses only the weaker fourth-trace box. The planar example suffices to rule out the requested nine-model construction regardless of how the whole-gradient tests are handled. [Whole-gradient theorem](lean/Polya/WholeGradientGram.lean)

## Verification

The original 475-module snapshot is documented in its [kernel replay](.lean-verification/kernel-replay.txt), [281-declaration audit](.lean-verification/build-and-axioms.txt) and [source scan](.lean-verification/source-scan.txt). The original build log contains 1,320 warning lines. The physical input records and all generated certificate sources match their hashes in the original [source manifest](.lean-verification/source.sha256).

With the three new modules, `lake build` exited 0 after 4,009 jobs. All 1,320 warnings came from original, unchanged sources. The standalone `lake env lean Verify.lean` exited 0 and audited 291 declarations. Of these, 255 used `propext`, `Classical.choice` and `Quot.sound`, 18 used only `propext`, and 18 had no dependencies on those principles. Individual `leanchecker -v` processes exited 0 for each of the five modules listed below. A raw-byte scan of all 485 files under `lean/`, including 478 Lean modules, found zero forbidden tokens. [Verification entry point](lean/Verify.lean)

Run the build and audit from `lean/`. Replay each changed module in a separate process to limit peak memory.

```sh
~/.elan/bin/lake build
~/.elan/bin/lake env lean Verify.lean
for m in Polya.R2PhysicalMoments Polya.R2PlanarObstruction Polya.R2GlobalBox Polya.AllResults Verify
do
  ~/.elan/bin/lake env leanchecker -v "$m" || exit 1
done
```
