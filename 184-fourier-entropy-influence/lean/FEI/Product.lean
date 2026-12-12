module

public import FEI.Spectrum

@[expose] public section


/-!
Product laws include deterministic leaves. The kernel for an absent bit
takes the expectation, and the kernel for a present bit takes the
half-difference. Multiplying the squared transform by the mask variance
gives the squared orthonormal coefficients without square roots (§1).
-/
noncomputable section
namespace FEI
open Finset Cube
open scoped Classical
variable {a b : Cube}

abbrev Bias := Set.Icc (0:ℝ) 1

@[reducible] def Law : Cube → Type
  | unit => Unit
  | bit => Bias
  | pair a b => Law a × Law b

def fair : (a : Cube) → Law a
  | unit => ()
  | bit => ⟨1/2, by norm_num, by norm_num⟩
  | pair a b => (fair a, fair b)

def kernel : (a : Cube) → Law a → a.X → Fn a
  | unit, _, _, _ => 1
  | bit, p, s, x => if s = true then (if x = true then 1/2 else -1/2)
      else (if x = true then (p : ℝ) else 1 - (p : ℝ))
  | pair a b, (p,q), (s,t), (x,y) => kernel a p s x * kernel b q t y

def ν : (a : Cube) → Law a → Fn a
  | unit, _, _ => 1
  | bit, p, s => if s = true then 4 * (p : ℝ) * (1 - (p : ℝ)) else 1
  | pair a b, (p,q), (s,t) => ν a p s * ν b q t

def U (p : Law a) (f : Fn a) : Fn a := fun s => ∑ x, f x * kernel a p s x
def mean (p : Law a) (f : Fn a) := U p f a.nil
def P (p : Law a) (f : Fn a) : Fn a := fun s => ν a p s * U p f s ^ 2
def D (p : Law a) (f : Fn a) := deg (P p (sign f))
def V (p : Law a) (f : Fn a) := 1 - P p (sign f) a.nil
def Delta (p : Law a) (f : Fn a) := D p f - V p f
def Hplus (p : Law a) (f : Fn a) :=
  (∑ s, if s = a.nil then 0 else
    P p (sign f) s * Real.log (ν a p s / P p (sign f) s)) / Real.log 2
def H (f : Fn a) := (∑ s, -power (sign f) s * Real.log (power (sign f) s)) / Real.log 2
def Bound (C : ℝ) (p : Law a) (f : Fn a) := Hplus p f ≤ C * Delta p f

@[simp] theorem ν_nil (p : Law a) : ν a p a.nil = 1 := by
  induction a with
  | unit => rfl
  | bit => rfl
  | pair a b ha hb => obtain ⟨p,q⟩ := p; simp [nil,ν,ha,hb]

theorem ν_nn (p : Law a) (s : a.X) : 0 ≤ ν a p s := by
  induction a with
  | unit => exact zero_le_one
  | bit =>
    cases s
    · exact zero_le_one
    · exact mul_nonneg (mul_nonneg (by norm_num) p.property.1) (sub_nonneg.mpr p.property.2)
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := p
    obtain ⟨s,t⟩ := s
    exact mul_nonneg (ha p s) (hb q t)

theorem P_nn (p : Law a) (f : Fn a) (s : a.X) : 0 ≤ P p f s :=
  mul_nonneg (ν_nn p s) (sq_nonneg _)

theorem kernel_mean_nn (p : Law a) (x : a.X) : 0 ≤ kernel a p a.nil x := by
  induction a with
  | unit => exact zero_le_one
  | bit => cases x; exact sub_nonneg.mpr p.property.2; exact p.property.1
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := p
    obtain ⟨x,r⟩ := x
    exact mul_nonneg (ha p x) (hb q r)

theorem kernel_sum (p : Law a) (s : a.X) :
    ∑ x, kernel a p s x = if s = a.nil then 1 else 0 := by
  induction a with
  | unit => cases s; simp [kernel,nil]
  | bit => cases s <;> rw [sum_bit] <;> simp [kernel,nil]; ring
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := p
    obtain ⟨s,t⟩ := s
    rw [sum_pair]
    simp only [kernel,← mul_sum,← sum_mul,ha,hb]
    by_cases h : s = a.nil <;> by_cases k : t = b.nil <;> simp [h,k,nil]

theorem U_const (p : Law a) (r : ℝ) (s : a.X) :
    U p (a := a) (fun _ => r) s = if s = a.nil then r else 0 := by
  rw [U,← mul_sum,kernel_sum]
  split <;> simp

theorem U_affine (p : Law a) (f : Fn a) (r v : ℝ) (s : a.X) :
    U p (a := a) (fun x => r * f x + v) s =
    r * U p f s + if s = a.nil then v else 0 := by
  simp only [U,add_mul,mul_assoc,sum_add_distrib,← mul_sum,kernel_sum]
  split <;> simp

theorem U_tensor (p : Law a) (q : Law b) (f : Fn a) (g : Fn b) (s : a.X) (t : b.X) :
    U (p,q) (f ⊗ₓ g) (s,t) = U p f s * U q g t := by
  unfold U
  rw [sum_pair,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [tensor,kernel]
  ring

theorem P_tensor (p : Law a) (q : Law b) (f : Fn a) (g : Fn b) :
    P (p,q) (f ⊗ₓ g) = P p f ⊗ₓ P q g := by
  funext ⟨s,t⟩
  rw [P,U_tensor,ν]
  change _ = (ν a p s * U p f s ^ 2) * (ν b q t * U q g t ^ 2)
  ring

theorem mean_tensor (p : Law a) (q : Law b) (f : Fn a) (g : Fn b) :
    mean (p,q) (f ⊗ₓ g) = mean p f * mean q g := U_tensor _ _ _ _ _ _

theorem U_neg (p : Law a) (f : Fn a) (s : a.X) :
    U p (neg f) s = - U p f s + if s = a.nil then 1 else 0 := by
  have he : neg f = (fun x => (-1) * f x + 1) := by funext x; unfold neg; ring
  rw [he,U_affine,neg_one_mul]

theorem mean_neg (p : Law a) (f : Fn a) : mean p (neg f) = 1 - mean p f := by
  rw [mean,U_neg,ite_eq_left rfl,mean]; ring

theorem mean_bounds (p : Law a) {f : Fn a} (hf : Boolean f) :
    0 ≤ mean p f ∧ mean p f ≤ 1 := by
  have hi (g : Fn a) (hg : Boolean g) : 0 ≤ mean p g := by
    apply sum_nonneg
    intro x _
    apply mul_nonneg _ (kernel_mean_nn _ _)
    rcases hg x with h|h <;> simp [h]
  have := hi _ hf.neg
  rw [mean_neg] at this
  exact ⟨hi _ hf,sub_nonneg.mp this⟩

theorem kernel_ortho (p : Law a) (x y : a.X) :
    ∑ s, ν a p s * kernel a p s x * kernel a p s y =
      if x = y then kernel a p a.nil x else 0 := by
  induction a with
  | unit => cases x; cases y; simp [kernel,ν]
  | bit =>
    rw [sum_bit]
    cases x <;> cases y <;> norm_num [ν,kernel,nil] <;> ring
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := p
    obtain ⟨x,r⟩ := x
    obtain ⟨z,w⟩ := y
    rw [sum_pair]
    trans (if x = z then kernel a p a.nil x else 0) *
          (if r = w then kernel b q b.nil r else 0)
    swap
    · by_cases h : x = z <;> by_cases k : r = w <;> simp [h,k,kernel,nil]
    rw [← ha,← hb,sum_mul]
    apply sum_congr rfl
    intro s _
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [ν,kernel]
    ring

theorem parseval_product (p : Law a) (f : Fn a) :
    ∑ s, P p f s = mean p (fun x => f x ^ 2) := by
  simp only [P,U,sq,mul_sum,sum_mul]
  rw [sum_comm]
  unfold mean U
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  calc
    _ = ∑ y, f x * f y * (∑ s, ν a p s * kernel a p s x * kernel a p s y) := by
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by simp [kernel_ortho]

theorem P_mass (p : Law a) {f : Fn a} (hf : Boolean f) : ∑ s, P p f s = mean p f := by
  rw [parseval_product]
  congr 1
  funext x
  rcases hf x with h|h <;> simp [h]

theorem U_fair (f : Fn a) (s : a.X) : U (fair a) f s = hat f s := by
  have he (c : Cube) (t x : c.X) :
      kernel c (fair c) t x = c.χ t x / Fintype.card c.X := by
    induction c with
    | unit => simp [kernel,χ,X]
    | bit =>
      change _ = _ / (Fintype.card Bool : ℝ)
      cases t <;> cases x <;> norm_num [χ,kernel,fair]
    | pair a b ha hb =>
      obtain ⟨s,t⟩ := t
      obtain ⟨x,r⟩ := x
      rw [fair,kernel,ha,hb,χ]
      change _ = _ / (Fintype.card (a.X × b.X) : ℝ)
      rw [Fintype.card_prod,Nat.cast_mul]
      ring
  simp only [U,he,hat,avg,div_eq_mul_inv,← mul_assoc,← sum_mul]

theorem P_fair (f : Fn a) : P (fair a) f = power f := by
  have he (c : Cube) (s : c.X) : ν c (fair c) s = 1 := by
    induction c with
    | unit => rfl
    | bit => cases s <;> norm_num [ν,fair]
    | pair a b ha hb => obtain ⟨s,t⟩ := s; simp [ν,fair,ha,hb]
  funext s
  rw [P,he,one_mul,U_fair,power]

theorem D_fair (f : Fn a) : D (fair a) f = I f := by rw [D,P_fair,I]
end FEI
