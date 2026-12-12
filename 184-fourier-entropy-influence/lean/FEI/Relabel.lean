module

public import FEI.RelabelBase
public import FEI.Axis

/-! Reordering and complementing input bits permutes the fair spectrum.
The sign of the output may be reversed as well. A coordinate selected
on the ordered cube therefore has the same pivotal mass on the original. -/
@[expose] public section
noncomputable section
namespace FEI.Relabel
open Cube Finset Real
open scoped Classical
variable {a b : Cube}

def masks : {a b : Cube} → Relabel a b → (b.X ≃ a.X)
  | _, _, .empty h => (empty h).e
  | _, _, .snoc i r _ =>
      { toFun := fun x => i.split.symm (x.2, r.masks x.1)
        invFun := fun x => (r.masks.symm (i.split x).2,(i.split x).1)
        left_inv := by rintro ⟨x,z⟩; simp
        right_inv := by intro x; simp }

theorem masks_nil (r : Relabel a b) : r.masks b.nil = a.nil := by
  induction r with
  | empty => rfl
  | @snoc a b i r p ih =>
    apply i.split.injective
    change i.split (i.split.symm (false, r.masks b.nil)) = _
    rw [Equiv.apply_symm_apply,ih,i.nil_split]; rfl

theorem masks_size (r : Relabel a b) (s : b.X) : a.size (r.masks s) = b.size s := by
  induction r with
  | @empty a h =>
    change a.size a.nil = 0
    rw [size_nil]
  | @snoc a b i r p ih =>
    obtain ⟨s,z⟩ := s
    change a.size (i.split.symm (z, r.masks s)) = _
    rw [i.size_split,Equiv.apply_symm_apply,size,size,ih,add_comm]; rfl

private theorem lift_read (i : Axis a) (j : Axis i.rest) :
    ∃ k : Axis a, ∀ s : a.X, (k.split s).1 = (j.split (i.split s).2).1 := by
  induction a with
  | unit => exact nomatch i
  | bit => exact nomatch j
  | pair a b ha hb =>
    cases i with
    | inl i =>
      change Axis (i.rest ⊗ᶜ b) at j
      cases j with
      | inl j =>
        obtain ⟨k,h⟩ := ha i j
        exact ⟨Sum.inl k, fun s => h s.1⟩
      | inr j => exact ⟨Sum.inr j, fun _ => rfl⟩
    | inr i =>
      change Axis (a ⊗ᶜ i.rest) at j
      cases j with
      | inl j => exact ⟨Sum.inl j, fun _ => rfl⟩
      | inr j =>
        obtain ⟨k,h⟩ := hb i j
        exact ⟨Sum.inr k, fun s => h s.2⟩

theorem masks_read (r : Relabel a b) (j : Axis b) :
    ∃ k : Axis a, ∀ s : b.X, (k.split (r.masks s)).1 = (j.split s).1 := by
  induction r with
  | empty => exact nomatch j
  | @snoc a b i r p ih =>
    cases j with
    | inl j =>
      obtain ⟨l,hl⟩ := ih j
      obtain ⟨k,hk⟩ := lift_read i l
      refine ⟨k,?_⟩
      rintro ⟨s,z⟩
      change (k.split (i.split.symm (z,r.masks s))).1 = (j.split s).1
      rw [hk,Equiv.apply_symm_apply]
      exact hl s
    | inr j =>
      refine ⟨i,?_⟩
      rintro ⟨s,z⟩
      change (i.split (i.split.symm (z,r.masks s))).1 = z
      rw [Equiv.apply_symm_apply]

private theorem χ_split (i : Axis a) (s x : a.X) :
    a.χ s x = bit.χ (i.split s).1 (i.split x).1 *
      i.rest.χ (i.split s).2 (i.split x).2 := by
  induction a with
  | unit => exact nomatch i
  | bit => exact (mul_one _).symm
  | pair a b ha hb =>
    obtain ⟨s,t⟩ := s
    obtain ⟨x,y⟩ := x
    cases i with
    | inl i =>
      change a.χ s x * b.χ t y = bit.χ (i.split s).1 (i.split x).1 *
        (i.rest.χ (i.split s).2 (i.split x).2 * b.χ t y)
      rw [ha i s x,mul_assoc]
    | inr i =>
      change a.χ s x * b.χ t y = bit.χ (i.split t).1 (i.split y).1 *
        (a.χ s x * i.rest.χ (i.split t).2 (i.split y).2)
      rw [hb i t y,mul_left_comm]

private theorem χ_perm (p : Bool ≃ Bool) (z : Bool) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ x : Bool, bit.χ z (p x) = c * bit.χ z x := by
  cases z with
  | false => exact ⟨1,by norm_num,fun _ => (one_mul _).symm⟩
  | true =>
    have h : p false ≠ p true := p.injective.ne (by decide)
    cases h₀ : p false <;> cases h₁ : p true
    · exact (h (h₀.trans h₁.symm)).elim
    · exact ⟨1,by norm_num,by intro x; cases x <;> norm_num [χ,h₀,h₁]⟩
    · exact ⟨-1,by norm_num,by intro x; cases x <;> norm_num [χ,h₀,h₁]⟩
    · exact (h (h₀.trans h₁.symm)).elim

theorem masks_χ (r : Relabel a b) (s : b.X) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ x : b.X, a.χ (r.masks s) (r.e x) = c * b.χ s x := by
  induction r with
  | @empty a h =>
    refine ⟨1,by norm_num,?_⟩
    intro x
    change a.χ a.nil a.nil = 1 * 1
    simp
  | @snoc a b i r p ih =>
    obtain ⟨s,z⟩ := s
    obtain ⟨c,hc,h⟩ := ih s
    obtain ⟨d,hd,k⟩ := χ_perm p z
    refine ⟨c*d,by rw [mul_pow,hc,hd,one_mul],?_⟩
    rintro ⟨x,y⟩
    change a.χ (i.split.symm (z,r.masks s)) (i.split.symm (p y,r.e x)) =
      c*d*(b.χ s x * bit.χ z y)
    rw [χ_split i,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change bit.χ z (p y) * i.rest.χ (r.masks s) (r.e x) = _
    rw [k,h]
    ring

abbrev Related (r : Relabel a b) (f : Fn a) (g : Fn b) : Prop :=
  (∀ x, g x = f (r.e x)) ∨ (∀ x, g x = 1 - f (r.e x))

variable {f : Fn a} {g : Fn b}

theorem mass (r : Relabel a b) (hg : r.Related f g) (s : b.X) :
    P (fair a) (sign f) (r.masks s) = P (fair b) (sign g) s := by
  obtain ⟨c,hc,h⟩ := r.masks_χ s
  have H : ∃ d : ℝ, d^2 = 1 ∧ ∀ x, sign f (r.e x) = d * sign g x := by
    rcases hg with he|he
    · exact ⟨1,by norm_num,fun x => by simp [sign,he]⟩
    · exact ⟨-1,by norm_num,fun x => by rw [sign,sign,he]; ring⟩
  obtain ⟨d,hd,k⟩ := H
  have hm : hat (sign f) (r.masks s) = (d*c) * hat (sign g) s := by
    rw [hat,hat,← avg_mul,avg,avg,Fintype.card_congr r.e]
    congr 1
    symm
    apply Fintype.sum_equiv r.e
    intro x
    rw [h,k]
    ring
  rw [P_fair,P_fair,power,power,hm,mul_pow,mul_pow,hd,hc,one_mul,one_mul]

theorem influence (r : Relabel a b) (hg : r.Related f g) : I g = I f := by
  rw [← D_fair,← D_fair,D,D,deg,deg]
  apply Fintype.sum_equiv r.masks
  intro s
  rw [r.masks_size,r.mass hg]

theorem variance (r : Relabel a b) (hg : r.Related f g) :
    V (fair b) g = V (fair a) f := by
  rw [V,V,← r.mass hg,r.masks_nil]

theorem entropy (r : Relabel a b) (hg : r.Related f g) :
    nats (fair b) g = nats (fair a) f := by
  rw [fair_entropy,fair_entropy]
  apply Fintype.sum_equiv r.masks
  intro s
  have hs : r.masks s = a.nil ↔ s = b.nil := by
    rw [← r.masks_nil,Equiv.apply_eq_iff_eq]
  rw [nonemptyLaw,nonemptyLaw,changeZero,changeZero,hs,r.mass hg]

theorem profile (r : Relabel a b) (hg : r.Related f g) (h : GapProfile g) : GapProfile f := by
  intro v hv hu
  rw [Delta,D_fair,← r.entropy hg,← r.variance hg,← r.influence hg,← D_fair]
  exact h v hv hu

private theorem pivotal_mass (i : Axis a) (f : Fn a) :
    pivotMass (fair i.rest) (i.slice f false) (i.slice f true) =
      ∑ s, if (i.split s).1 = true then P (fair a) (sign f) s else 0 := by
  let u := i.slice f false
  let v := i.slice f true
  have he : i.pull (sign f) = mux (sign u) (sign v) := by
    funext ⟨z,x⟩
    cases z <;> rfl
  have hh : (∑ s, if (i.split s).1 = true then P (fair a) (sign f) s else 0) =
      ∑ t : (bit ⊗ᶜ i.rest).X, if t.1 = true then P (fair bit,fair i.rest)
        (mux (sign u) (sign v)) t else 0 := by
    apply Fintype.sum_equiv i.split
    intro s
    rw [i.P_split,i.bias_fair,i.law_fair,he]
  rw [hh,sum_pair,sum_bit]
  simp only [Bool.false_eq_true,ite_false,sum_const_zero,zero_add,ite_true]
  change pivotMass (fair i.rest) u v = _
  rw [pivotMass,← parseval_product (fair i.rest) (diff u v)]
  apply sum_congr rfl
  intro s _
  rw [P,P,diff_U,(mux_U (fair bit) (fair i.rest) (sign u) (sign v) s).2]
  norm_num [ν,fair]

theorem select (r : Relabel a b) (hg : r.Related f g)
    (h : ∃ i : Axis b, 3/10 * V (fair b) g ≤
      pivotMass (fair i.rest) (i.slice g false) (i.slice g true)) :
    ∃ i : Axis a, 3/10 * V (fair a) f ≤
      pivotMass (fair i.rest) (i.slice f false) (i.slice f true) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk⟩ := r.masks_read i
  refine ⟨k,?_⟩
  rw [← r.variance hg]
  apply hi.trans_eq
  rw [pivotal_mass,pivotal_mass]
  apply Fintype.sum_equiv r.masks
  intro s
  rw [hk,r.mass hg]

end FEI.Relabel
