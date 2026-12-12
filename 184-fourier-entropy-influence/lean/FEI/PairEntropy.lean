module

public import FEI.Conditional

/-! The auxiliary empty mass and the refined entropy estimate (F2). -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a b : Cube}

def changeZero (p : Fn a) (A : ℝ) : Fn a := fun x => if x = a.nil then A else p x

def levelOne (p : Fn a) := ∑ s, if a.size s = 1 then p s else 0

def R (q : Law a) (f : Fn a) := levelOne (P q (sign f))
def W (q : Law a) (f : Fn a) := V q f - R q f

theorem size_one_le (s : a.X) (hs : s ≠ a.nil) : 1 ≤ a.size s := by
  induction a with
  | unit => cases s; exact False.elim (hs rfl)
  | bit => cases s; exact False.elim (hs rfl); exact le_rfl
  | pair a b ha hb =>
    obtain ⟨s,t⟩ := s
    by_cases h : s = a.nil
    · have ht : t ≠ b.nil := by intro hh; exact hs (Prod.ext h hh)
      rw [size,h,size_nil,zero_add]; exact hb t ht
    · rw [size]; exact (ha s h).trans (le_add_of_nonneg_right (size_nn b t))

theorem size_two_le (s : a.X) (hs : s ≠ a.nil) (hu : a.size s ≠ 1) : 2 ≤ a.size s := by
  induction a with
  | unit => cases s; exact False.elim (hs rfl)
  | bit => cases s; exact False.elim (hs rfl); exact False.elim (hu rfl)
  | pair a b ha hb =>
    obtain ⟨s,t⟩ := s
    rw [size] at hu ⊢
    by_cases h : s = a.nil
    · have ht : t ≠ b.nil := by intro hh; exact hs (Prod.ext h hh)
      rw [h,size_nil,zero_add] at hu ⊢
      exact hb t ht hu
    by_cases k : t = b.nil
    · rw [k,size_nil,add_zero] at hu ⊢
      exact ha s h hu
    linarith [size_one_le s h,size_one_le t k]

theorem levelOne_pair (p : Fn (a ⊗ᶜ b)) :
    levelOne p = levelOne (a := a) (fun s => p (s,b.nil)) +
      levelOne (a := b) (fun t => p (a.nil,t)) := by
  have he (s : a.X) (t : b.X) : (if (a ⊗ᶜ b).size (s,t) = 1 then p (s,t) else 0) =
      (if t = b.nil then if a.size s = 1 then p (s,b.nil) else 0 else 0) +
      (if s = a.nil then if b.size t = 1 then p (a.nil,t) else 0 else 0) := by
    by_cases h : s = a.nil
    · simp [h,size]
    by_cases k : t = b.nil
    · simp [k,size,h]
    have hn : a.size s + b.size t ≠ 1 := by linarith [size_one_le s h,size_one_le t k]
    simp [size,hn,h,k]
  unfold levelOne
  rw [sum_pair]
  simp_rw [he,sum_add_distrib]
  congr 1
  · simp
  · rw [sum_comm]; simp

theorem change_conditional (p : Fn a) (A : ℝ) :
    conditional a (changeZero p A) = conditional a (changeZero p 0) +
      levelOne (a := a) (fun s => ent (p s) + ent A - ent (p s + A)) := by
  induction a with
  | unit => simp [conditional,levelOne,size]
  | bit =>
    simp only [conditional,entropy,levelOne,changeZero,nil,size]
    norm_num
    simp [ent]
  | pair a b ha hb =>
    rw [conditional,conditional,levelOne_pair]
    have h₁ (t : b.X) :
        conditional a (fun s => changeZero p A (s,t)) =
        conditional a (fun s => changeZero p 0 (s,t)) +
          if t = b.nil then levelOne (a := a)
            (fun s => ent (p (s,b.nil)) + ent A - ent (p (s,b.nil) + A)) else 0 := by
      by_cases k : t = b.nil
      · subst t
        simpa [changeZero,nil] using! ha (fun s => p (s,b.nil))
      · simp [changeZero,nil,k]
    have h₂ (s : a.X) :
        conditional b (fun t => changeZero p A (s,t)) =
        conditional b (fun t => changeZero p 0 (s,t)) +
          if s = a.nil then levelOne (a := b)
            (fun t => ent (p (a.nil,t)) + ent A - ent (p (a.nil,t) + A)) else 0 := by
      by_cases k : s = a.nil
      · subst s
        simpa [changeZero,nil] using! hb (fun t => p (a.nil,t))
      · simp [changeZero,nil,k]
    simp_rw [h₁,h₂,sum_add_distrib]
    simp
    ring

theorem sign_mass (q : Law a) {f : Fn a} (hf : Boolean f) : ∑ s, P q (sign f) s = 1 := by
  rw [parseval_product]
  have he : (fun x => sign f x ^ 2) = (fun _ => (1:ℝ)) := by
    funext x
    rcases hf x with h|h <;> norm_num [sign,h]
  rw [he,mean,U_const,ite_eq_left rfl]

theorem sum_change (p : Fn a) (A : ℝ) (g : ℝ → ℝ) :
    ∑ s, g (changeZero p A s) = (∑ s, g (p s)) + (g A - g (p a.nil)) := by
  have he : (∑ s : a.X, if s = a.nil then g A - g (p a.nil) else 0) = g A - g (p a.nil) := by simp
  rw [← he,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hs : s = a.nil <;> simp [changeZero,hs]

theorem zero_mass (q : Law a) {f : Fn a} (hf : Boolean f) :
    ∑ s, changeZero (P q (sign f)) 0 s = V q f := by
  have h := sum_change (P q (sign f)) 0 id
  simp only [id_eq,sign_mass q hf] at h
  rw [h,V]; ring

theorem V_bounds (q : Law a) {f : Fn a} (hf : Boolean f) : 0 ≤ V q f ∧ V q f ≤ 1 := by
  constructor
  · rw [← zero_mass q hf]
    apply sum_nonneg
    intro s _
    unfold changeZero
    split
    · exact le_rfl
    · exact P_nn _ _ _
  · rw [V]
    exact sub_le_self _ (P_nn _ _ _)

theorem weight_bounds (q : Law a) {f : Fn a} (hf : Boolean f) :
    0 ≤ R q f ∧ 0 ≤ W q f ∧ W q f ≤ V q f ∧ W q f ≤ Delta q f := by
  have hr : 0 ≤ R q f := by
    apply sum_nonneg
    intro s _
    split
    · exact P_nn _ _ _
    · exact le_rfl
  refine ⟨hr,?_,sub_le_self _ hr,?_⟩
  · rw [W,← zero_mass q hf,sub_nonneg]
    apply sum_le_sum
    intro s _
    by_cases h : s = a.nil
    · simp [changeZero,h]
    · simp only [changeZero,ite_eq_right h]
      split
      · exact le_rfl
      · exact P_nn _ _ _
  · rw [W,Delta,← zero_mass q hf,R,levelOne,D,deg,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro s _
    have hn := P_nn q (sign f) s
    by_cases h : s = a.nil
    · simp [h,changeZero]
    simp only [changeZero,ite_eq_right h]
    split
    next ht => simp [ht]
    next ht => linarith only [mul_le_mul_of_nonneg_right (size_two_le s h ht) hn]

theorem delta_nonneg (q : Law a) {f : Fn a} (hf : Boolean f) : 0 ≤ Delta q f :=
  (weight_bounds q hf).2.1.trans (weight_bounds q hf).2.2.2

def κ (A : ℝ) := (1+A)*log (1+1/A) - 1
def charge (A : ℝ) := 1 + log A + κ A

private theorem ent_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    ent y ≤ ent x - (y-x)*(1+log x) := by
  have he := mul_le_mul_of_nonneg_left (ent_le (div_nonneg hy hx.le)) hx.le
  have hz := ent_mul x (y/x)
  rw [mul_div_cancel₀ _ hx.ne'] at hz
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hx.ne'] at he
  unfold ent at hz he ⊢
  have H : y / x * (-x * log x) = -y * log x := by field_simp
  rw [H] at hz
  linarith only [he,hz]

private theorem ent_chord {A v : ℝ} (ha : 0 < A) (hl : 0 ≤ v) (hu : v ≤ 1) :
    ent A - ent (A+v) ≤ v * charge A := by
  have he : charge A = ent A - ent (A+1) := by
    rw [charge,κ,show 1+1/A = (A+1)/A by field_simp,log_div (by positivity) ha.ne',ent,ent]
    ring
  rw [he]
  have h₁ := ent_tangent (x := A+v) (by positivity) ha.le
  have h₂ := ent_tangent (x := A+v) (by positivity) (show (0:ℝ) ≤ A+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left h₂ hl]

def refLog (q : Law a) (f : Fn a) := ∑ s, P q (sign f) s * log (ν a q s)

/-- T of §7.1. The zero empty mass leaves the singleton costs separate. -/
def T (q : Law a) (f : Fn a) :=
  conditional a (changeZero (P q (sign f)) 0) +
  levelOne (a := a) (fun s => ent (P q (sign f) s)) + refLog q f

theorem Hplus_refs (q : Law a) (f : Fn a) :
    Hplus q f * log 2 = (∑ s, ent (changeZero (P q (sign f)) 0 s)) + refLog q f := by
  rw [Hplus,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',refLog,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : s = a.nil
  · simp [h,changeZero,ent]
  rw [ite_eq_right h,changeZero,ite_eq_right h]
  by_cases hp : P q (sign f) s = 0
  · simp [hp,ent]
  have hn : ν a q s ≠ 0 := by intro he; exact hp (by simp [P,he])
  rw [log_div hn hp,ent]
  ring

theorem pair_entropy (q : Law a) {f : Fn a} (hf : Boolean f) {A : ℝ} (ha : 0 < A) :
    T q f ≤ Hplus q f * log 2 + κ A * R q f + charge A * W q f := by
  let p := P q (sign f)
  have hn := P_nn q (sign f)
  have hl : ∀ s, 0 ≤ changeZero p A s := by
    intro s
    unfold changeZero
    split; exact ha.le; exact hn _
  have he := conditional_le _ hl
  have hc : (∑ s, changeZero p A s) = A + V q f := by
    have H := sum_change p A id
    simp only [id_eq] at H
    rw [H]
    unfold p
    rw [sign_mass q hf,V]; ring
  have hd : (∑ s, ent (changeZero p A s)) =
      (∑ s, ent (changeZero p 0 s)) + ent A := by
    rw [sum_change,sum_change,show ent 0 = 0 by simp [ent]]
    ring
  rw [change_conditional,entropy,hc,hd] at he
  have hj : levelOne (a := a) (fun s => ent (p s)) + (1+log A) * R q f ≤
      levelOne (a := a) (fun s => ent (p s) + ent A - ent (p s + A)) := by
    unfold R levelOne
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    split
    · have hp : 0 ≤ p s := hn s
      have hh := ent_tangent ha (show 0 ≤ p s + A by positivity)
      change ent (p s) + (1+log A) * p s ≤ _
      linarith only [hh]
    · simp
  have hv := ent_chord ha (V_bounds q hf).1 (V_bounds q hf).2
  rw [Hplus_refs,T,W]
  unfold charge at hv ⊢
  unfold p at he hj
  linarith only [he,hj,hv]

end FEI
