import FugledeCyclic.Binary
import FugledeCyclic.Layers

namespace FugledeCyclic
open Finset
variable {N s a p n m j : ℕ} [NeZero N] [NeZero s] {A B : Finset (ZMod N)}

theorem twice_mask (he : N = s*2^a) (hs : ¬2 ∣ s) (ha : 0 < a) {x : ZMod N}
    (hz : ∑ b ∈ B, charPair N b x = 0) :
    Twice s (∑ b ∈ B, charPair s (red s b) (red s x)) := by
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr hs
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (aux_order he x)
  cases i with
  | zero =>
    rw [pow_zero] at ho
    have hh := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
    rw [one_smul] at hh
    have ht := vanish_twist Nat.prime_two he hc ha Nat.prime_two.not_dvd_one hz
    simp only [hh,smul_zero,add_zero,charPair_red (he.trans (mul_comm ..))] at ht
    rw [ht]
    exact Twice.zero _
  | succ j =>
    have hd : 2^(j+1) ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
    have hd' := (pow_dvd_pow 2 (Nat.le_succ j)).trans hd
    let g : ZMod (2^j) → ZMod 2 := fun _ => 0
    refine ⟨∑ b ∈ layer B 2 j g, charPair s (red s b) (red s x),
      Subalgebra.sum_mem _ (fun b _ => char_mem _ _),?_⟩
    simp only [← charPair_red (he.trans (mul_comm ..))]
    rw [← layer_sum hd g, ← fiber_total hd g,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    let b := chosen (N := N) g y
    have hw (t : ZMod 2) :
        ∑ z ∈ fiber B (2^(j+1)) (child (2^j) b t), charPair N z (2^a • x) =
        ∑ z ∈ fiber B (2^(j+1)) b, charPair N z (2^a • x) := by
      rw [pow_succ'] at ho ⊢
      exact weighted_child Nat.prime_two he hc ha hz ho (child_red hd' b t)
    have hh := fiber_children (A := B) (show 2^j*2 ∣ N by rwa [← pow_succ]) (by positivity)
      b (fun z => charPair N z (2^a • x))
    simp only [← pow_succ,hw,sum_const,card_univ,ZMod.card] at hh
    rw [nsmul_eq_mul,Nat.cast_ofNat] at hh
    exact hh.symm

omit [NeZero s] in
theorem fiber_refine {r R : ℕ} [NeZero R] (hR : R ∣ N) (hr : r ∣ R)
    (b : ZMod N) (f : ZMod N → ℂ) (hz : ∀ c, ∑ z ∈ fiber B R c, f z = 0) :
    ∑ z ∈ fiber B r b, f z = 0 := by
  rw [← sum_fiberwise _ (red R)]
  refine sum_eq_zero fun c _ => ?_
  by_cases hh : red r c = red r b
  · have heq : (fiber B r b).filter (fun z => red R z = c) = fiber B R (c.val : ZMod N) := by
      ext z
      simp only [fiber,mem_filter,red_cast hR,ZMod.natCast_zmod_val]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by
        rw [← red_red hr z,h.2,hh]⟩,h.2⟩⟩
    rw [heq,hz]
  · apply sum_eq_zero
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact (hh (by rw [← hz',red_red hr]; exact (mem_filter.mp hz).2)).elim

omit [NeZero s] in
theorem restricted_vanish (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hk : ¬p ∣ A.card)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : p^j • (m • (x-y)) ≠ 0) (b : ZMod N) :
    ∑ z ∈ fiber B (p^(j+1)) b, charPair N z (p^n • (x-y)) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow hp).mp (aux_order he (x-y))
  rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,ho,Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hxy
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hd : p^(d+1) ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
  apply fiber_refine hd (pow_dvd_pow _ (by omega))
  intro c
  have hn : p^d • (m • (x-y)) ≠ 0 := by
    rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,ho,Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega
  have hh := piece_zero hp hp2 he hm hi h.symm hk c ⟨x,hx⟩ ⟨y,hy⟩ hn
  have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
  simpa only [piece,hz,↓reduceIte] using hh

end FugledeCyclic
