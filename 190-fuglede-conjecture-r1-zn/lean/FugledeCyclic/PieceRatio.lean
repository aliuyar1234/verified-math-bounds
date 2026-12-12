import FugledeCyclic.Matched
import FugledeCyclic.Layers

namespace FugledeCyclic
open Finset
variable {N p n m j : ℕ} [NeZero N] [NeZero p] [NeZero m] {A B : Finset (ZMod N)}

theorem piece_ratio (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hj : LastLevel N p n (j+1) B)
    (hv : (pureZeroLevels N p n B).card = padicValNat p B.card)
    (hb : p^((pureZeroLevels N p n B).card-1)*m < A.card)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hl : p^(j+1) • (m • (x-y)) = 0 → p^j • (m • (x-y)) = 0) (b : ZMod N) :
    (p : ℂ) * piece B p n m (j+1) b (x-y) = piece B p n m j b (x-y) := by
  have hn := (mem_Icc.mp (pureZeroLevels_subset p n B hj.1)).2
  by_cases h₁ : p^(j+1) • (m • (x-y)) = 0
  · have hh := (block_iff hp he (show j ≤ n by omega) _ _).mp (hl h₁)
    let U := fiber A (p^(n-j)) x
    let u : U := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    let v : U := ⟨y,mem_filter.mpr ⟨hy,hh.symm⟩⟩
    have hs : ∑ t : ZMod p, rectangle U B p n m (j+1) (child (p^j) b t) =
        rectangle U B p n m j b := rectangle_sum hp he hn x b
    have hr (t : ZMod p) : rectangle U B p n m (j+1) (child (p^j) b t) =
        rectangle U B p n m (j+1) b := matched hp hp2 he hm h hj hv hb x b t
    simp only [hr,sum_const,card_univ,ZMod.card] at hs
    have e := congrFun (congrFun hs u) v
    simpa only [Matrix.smul_apply,nsmul_eq_mul,rectangle,Matrix.of_apply,u,v] using e
  · have h₂ : p^j • (m • (x-y)) ≠ 0 := by
      intro hz
      exact h₁ (by rw [pow_succ',mul_smul,hz,smul_zero])
    simp only [piece,h₁,h₂,↓reduceIte,mul_zero]

omit [NeZero m] in
theorem shifted_sum (C : Finset (ZMod N)) (c : ℕ) (u x : ZMod N) :
    shifted C c u x = charPair N u x * ∑ a ∈ C, charPair N a (c • x) := by
  unfold shifted
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [charPair_std,← AddChar.map_add_eq_mul,nsmul_eq_mul]
  congr 1
  ring

theorem layer_orth (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hj : LastLevel N p n (j+1) B)
    (hv : (pureZeroLevels N p n B).card = padicValNat p B.card)
    (hb : p^((pureZeroLevels N p n B).card-1)*m < A.card)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hl : p^(j+1) • (m • (x-y)) = 0 → p^j • (m • (x-y)) = 0)
    (f : ZMod (p^j) → ZMod p) :
    ∑ a ∈ layer B p j f, charPair N a (x-y) = 0 := by
  have hn := (mem_Icc.mp (pureZeroLevels_subset p n B hj.1)).2
  have hd : p^(j+1) ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hn) _
  have hz := h.symm.2.2 _ hx _ hy hne
  let c := p^n+m
  have hc : c.Coprime N := by
    simpa [c] using unit_twist hp he hm (by omega) (l := 1) hp.not_dvd_one
  suffices hh : ∑ a ∈ layer B p j f, charPair N a (c • (x-y)) = 0 by
    rwa [charSum_zero_iff,addOrderOf_nsmul,(hc.symm.of_dvd_left (order_dvd_N _)).gcd_eq_one,
      Nat.div_one,← charSum_zero_iff] at hh
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)
  rw [mul_zero,← vanish_unit B _ hc hz, ← layer_sum hd f,← fiber_total hd f, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  let b := chosen (N := N) f t
  have hh := piece_ratio hp hp2 he hm h hj hv hb hx hy hl b
  rw [piece_eq hp he hm (by omega) _ _ (Or.inr hz),
    piece_eq hp he hm (by omega) _ _ (Or.inr hz),shifted_sum,shifted_sum,mul_left_comm] at hh
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hh

end FugledeCyclic
