import FugledeCyclic.Orders

namespace FugledeCyclic
open Finset
variable {N M p n r : ℕ} [NeZero N] [NeZero M] {A B : Finset (ZMod N)}

/-- Reduction of the original labels on either side, with no change of dual coordinates. -/
def red (M : ℕ) (x : ZMod N) : ZMod M := x.val

omit [NeZero M] in
theorem red_eq (h : M ∣ N) (x : ZMod N) : red M x = ZMod.castHom h (ZMod M) x := by
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,red]

omit [NeZero M] in
theorem red_sub (h : M ∣ N) (x y : ZMod N) :
    red M (x-y) = red M x - red M y := by simp only [red_eq h,map_sub]

omit [NeZero M] in
theorem red_mul (h : M ∣ N) (x y : ZMod N) :
    red M (x*y) = red M x * red M y := by simp only [red_eq h,map_mul]

omit [NeZero M] in
theorem red_cast (h : M ∣ N) (k : ℕ) :
    red M (k : ZMod N) = k := by simp only [red_eq h,map_natCast]

omit [NeZero N] [NeZero M] in
theorem red_red {R : ℕ} [NeZero R] (h : M ∣ R) (x : ZMod N) :
    red M (red R x) = red M x := red_cast h _

omit [NeZero N] [NeZero M] in
theorem red_eq_iff (x y : ZMod N) : red M x = red M y ↔ x.val ≡ y.val [MOD M] :=
  ZMod.natCast_eq_natCast_iff ..

theorem std_scale (he : N = r*M) (x : ZMod N) :
    ZMod.stdAddChar (r • x) = ZMod.stdAddChar (red M x) := by
  have hr : r ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne N : r*M ≠ 0)
  rw [show r • x = (↑(r*x.val) : ZMod N) by simp [nsmul_eq_mul],
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, red, ZMod.stdAddChar_apply,
    ZMod.toCircle_natCast]
  congr 1
  have hn : (N : ℂ) = r * (M : ℂ) := by exact_mod_cast he
  rw [hn,Nat.cast_mul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hm' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

theorem charPair_red (he : N = r*M) (x y : ZMod N) :
    charPair N x (r • y) = charPair M (red M x) (red M y) := by
  have h : M ∣ N := by rw [he]; exact dvd_mul_left _ _
  rw [charPair_std, mul_smul_comm, std_scale he, red_mul h, charPair_std]

theorem order_dvd_N (x : ZMod N) : addOrderOf x ∣ N := by
  simpa [Nat.card_eq_fintype_card,ZMod.card] using addOrderOf_dvd_natCard x

theorem vanish_unit (A : Finset (ZMod N)) (x : ZMod N) (h : r.Coprime N)
    (hz : ∑ a ∈ A, charPair N a x = 0) : ∑ a ∈ A, charPair N a (r • x) = 0 := by
  rw [charSum_zero_iff, addOrderOf_nsmul, (h.symm.of_dvd_left (order_dvd_N x)).gcd_eq_one,
    Nat.div_one, ← charSum_zero_iff]
  exact hz

theorem vanish_ne_zero (A : Finset (ZMod N)) (ha : A.Nonempty) {x : ZMod N}
    (h : ∑ a ∈ A, charPair N a x = 0) : x ≠ 0 := by
  rintro rfl
  exact (Nat.cast_ne_zero (R := ℂ)).mpr (card_pos.mpr ha).ne' (by simpa using h)

def OrthRed (M : ℕ) (A B : Finset (ZMod N)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
    ∑ a ∈ A, charPair M (red M a) (red M x - red M y) = 0

def Projects (M : ℕ) [NeZero M] (A B : Finset (ZMod N)) : Prop :=
  Set.InjOn (red (N := N) M) ↑A ∧ Set.InjOn (red (N := N) M) ↑B ∧
  IsSpectralPair M (A.image (red M)) (B.image (red M))

omit [NeZero N] in
theorem OrthRed.inj (h : OrthRed M A B) (ha : A.Nonempty) : Set.InjOn (red (N := N) M) ↑B := by
  intro x hx y hy he
  by_contra hn
  have ht := h x hx y hy hn
  rw [he, sub_self] at ht
  exact (Nat.cast_ne_zero (R := ℂ)).mpr (card_pos.mpr ha).ne' (by simpa using ht)

theorem Projects.of_orth (h : IsSpectralPair N A B)
    (h₁ : OrthRed M A B) (h₂ : OrthRed M B A) : Projects M A B := by
  have ha := h₂.inj h.symm.1
  have hb := h₁.inj h.1
  refine ⟨ha,hb,h.1.image _,?_,?_⟩
  · rw [card_image_of_injOn ha, card_image_of_injOn hb, h.2.1]
  intro x hx y hy hne
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  rw [sum_image ha]
  exact h₁ b hb' c hc (fun e => hne (congrArg _ e))

theorem red_levels (he : N = r*M) (hn : p^n ∣ M) (hi : Set.InjOn (red (N := N) M) ↑A) :
    pureZeroLevels M p n (A.image (red M)) = pureZeroLevels N p n A := by
  ext j
  simp only [pureZeroLevels,mem_filter]
  refine and_congr_right fun hj => ?_
  have hd := (pow_dvd_pow p (mem_Icc.mp hj).2).trans hn
  have hq : N / p^j = r * (M / p^j) := by rw [he,Nat.mul_div_assoc _ hd]
  have hm : M ∣ N := by rw [he]; exact dvd_mul_left _ _
  rw [sum_image hi,hq,Nat.cast_mul,← nsmul_eq_mul]
  simp only [charPair_red he,red_cast hm]

end FugledeCyclic
