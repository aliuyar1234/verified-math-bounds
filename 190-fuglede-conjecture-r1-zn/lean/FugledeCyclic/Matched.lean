import FugledeCyclic.BlockIdentity
import FugledeCyclic.FourierBound

noncomputable section
namespace FugledeCyclic
open Finset
open scoped MatrixOrder ComplexOrder Matrix
variable {N p n m j : ℕ} [NeZero N] [NeZero m] {A B : Finset (ZMod N)}

def strip (m : ℕ) (U V : Finset (ZMod N)) : Matrix U V ℂ :=
  restrictedFourier (fun a : U => red m a.val) (fun b : V => red m b.val)

theorem rectangle_factor (hp : p.Prime) (he : N = m*p^n) (hj : j < n)
    (a b : ZMod N) :
    let U := fiber A (p^(n-j)) a
    let W := strip m U (fiber B (p^(j+1)) b)
    rectangle U B p n m (j+1) b = W * Wᴴ := by
  intro U W
  ext x y
  have hh := (mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm
  have hz := (block_iff hp he hj.le x.val y.val).mpr hh
  have hz' : p^(j+1) • (m • (x.val-y.val)) = 0 := by rw [pow_succ',mul_smul,hz,smul_zero]
  have hd : m ∣ N := ⟨_,he⟩
  rw [rectangle, Matrix.of_apply, piece]
  simp only [hz',↓reduceIte]
  rw [Matrix.mul_apply,
    ← sum_coe_sort (fiber B (p^(j+1)) b)]
  refine sum_congr rfl fun z _ => ?_
  rw [charPair_red (he.trans (mul_comm ..)),red_sub hd,charPair_sub,
    charPair_comm (red m z.val) (red m x.val),charPair_comm (red m z.val) (red m y.val)]
  rfl

theorem rectangle_strict (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hj : LastLevel N p n (j+1) B)
    (hv : (pureZeroLevels N p n B).card = padicValNat p B.card)
    (hb : p^((pureZeroLevels N p n B).card-1)*m < A.card)
    (a b : ZMod N) :
    let U := fiber A (p^(n-j)) a
    ∀ Y : Matrix U U ℂ, rectangle U B p n m (j+1) b * Y = (A.card : ℂ) • Y → Y = 0 := by
  intro U Y
  have hn := (mem_Icc.mp (pureZeroLevels_subset p n B hj.1)).2
  rw [rectangle_factor hp he hn]
  apply strict_gram _ hb
  unfold strip
  apply restricted_bound
  · intro x y heq
    exact Subtype.ext (last_column_inj hp he hm h hj hv b x.property y.property heq)
  · intro x
    have hu := last_row_mult hp he hm h hj a x
    rw [show n-(j+1)+1 = n-j by omega] at hu
    apply le_trans _ hu
    refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    intro z hz
    exact mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩

/-- Lemma 5 at the largest remaining column level. -/
theorem matched [NeZero p] (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hj : LastLevel N p n (j+1) B)
    (hv : (pureZeroLevels N p n B).card = padicValNat p B.card)
    (hb : p^((pureZeroLevels N p n B).card-1)*m < A.card)
    (a b : ZMod N) (t : ZMod p) :
    let U := fiber A (p^(n-j)) a
    rectangle U B p n m (j+1) (child (p^j) b t) = rectangle U B p n m (j+1) b := by
  intro U
  have hn := (mem_Icc.mp (pureZeroLevels_subset p n B hj.1)).2
  let D := fun z : ZMod p => rectangle U B p n m (j+1) (child (p^j) b z)
  have hd (z) : (D z).PosSemidef := by
    unfold D U
    rw [rectangle_factor hp he hn]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hs : (∑ z, D z) ≤ (A.card : ℂ) • (1 : Matrix U U ℂ) := by
    have hpos : (∑ z, D z).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (hd z).nonneg)
    apply projection_le hpos (card_pos.mpr h.1).ne'
    have hh : ∑ z, D z = rectangle U B p n m j b := rectangle_sum hp he hn a b
    rw [hh]
    exact rectangle_sq hp he hm (by omega) (by omega) h a b
  have hz (t s) : (A.card : ℂ) • D t - D t * D t =
      (A.card : ℂ) • D s - D s * D s :=
    (rectangle_difference hp he hm hn h a b t).trans
      (rectangle_difference hp he hm hn h a b s).symm
  have hh := local_matrix (by rw [ZMod.card]; exact hp2 : 2 < Fintype.card (ZMod p))
    D _ hd hs (fun z => rectangle_strict hp he hm h hj hv hb a _) hz t 0
  simpa only [D,child_zero] using hh

end FugledeCyclic
