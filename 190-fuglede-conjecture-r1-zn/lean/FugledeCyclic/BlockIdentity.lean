import FugledeCyclic.Reflection

noncomputable section
namespace FugledeCyclic
open Finset
variable {N p n m j : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def rectangle (U B : Finset (ZMod N)) (p n m j : ℕ) (b : ZMod N) : Matrix U U ℂ :=
  Matrix.of fun x y => piece B p n m j b (x.val-y.val)

theorem rectangle_sq (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) (hj : j ≤ n) (h : IsSpectralPair N A B) (a b : ZMod N) :
    let S := rectangle (fiber A (p^(n-j)) a) B p n m j b
    S*S = (A.card : ℂ) • S := by
  intro S
  ext x y
  exact rect_square hp he hm hn hj h.symm b a x y

theorem rectangle_sum [NeZero p] (hp : p.Prime) (he : N = m*p^n) (hj : j < n)
    (a b : ZMod N) :
    let U := fiber A (p^(n-j)) a
    ∑ t : ZMod p, rectangle U B p n m (j+1) (child (p^j) b t) =
      rectangle U B p n m j b := by
  intro U
  ext x y
  rw [Matrix.sum_apply]
  have hl := (mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm
  exact piece_diag he hp hj b _ ((block_iff hp he hj.le x.val y.val).mpr hl)

theorem rectangle_difference [NeZero p] (hp : p.Prime) (he : N = m*p^n)
    (hm : p.Coprime m) (hj : j < n) (h : IsSpectralPair N A B)
    (a b : ZMod N) (t : ZMod p) :
    let U := fiber A (p^(n-j)) a
    let D := fun z => rectangle U B p n m (j+1) z
    (A.card : ℂ) • D (child (p^j) b t) - D (child (p^j) b t) * D (child (p^j) b t) =
    (A.card : ℂ) • D b - D b * D b := by
  intro U D
  have hu : U ⊆ A := filter_subset ..
  ext x y
  let f := fun (z c : ZMod N) =>
    piece B p n m (j+1) c (x.val-z) * piece B p n m (j+1) c (z-y.val)
  have heq (c : ZMod N) :
      ((A.card : ℂ) • D c - D c * D c) x y = ∑ z ∈ A \ U, f z c := by
    have hh := piece_mul hp he hm (by omega) h.symm c (j+1) (j+1)
      ⟨x.val,hu x.property⟩ ⟨y.val,hu y.property⟩
    rw [max_self] at hh
    rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,sub_eq_iff_eq_add]
    change (A.card : ℂ) * piece B p n m (j+1) c (x.val-y.val) =
      _ + ∑ z : U, f z.val c
    rw [sum_coe_sort U (fun z => f z c),sum_sdiff hu]
    exact (sum_coe_sort A (fun z => f z c)).symm.trans hh |>.symm
  rw [heq,heq]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hz,hzu⟩ := mem_sdiff.mp hz
  have hl (w : U) : p^j • (m • (w.val-z)) ≠ 0 := by
    intro heq
    exact hzu (mem_filter.mpr ⟨hz,((block_iff hp he hj.le _ _).mp heq).symm.trans
      (mem_filter.mp w.property).2⟩)
  have hr : p^j • (m • (z-y.val)) ≠ 0 := by
    rw [← neg_sub y.val z,smul_neg,smul_neg,neg_ne_zero]
    exact hl y
  have hxz : x.val ≠ z := fun e => hzu (e ▸ x.property)
  have hzy : z ≠ y.val := fun e => hzu (e.symm ▸ y.property)
  unfold f
  rw [piece_off hp he hm hj b _ (hl x) (h.symm.2.2 _ (hu x.property) _ hz hxz) t,
    piece_off hp he hm hj b _ hr (h.symm.2.2 _ hz _ (hu y.property) hzy) t]

end FugledeCyclic
