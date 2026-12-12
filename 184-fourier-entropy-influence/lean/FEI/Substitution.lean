module

public import FEI.Potential

@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a b c d : Cube}

def col (q : Law b) (F : Fn (a ⊗ᶜ b)) (t : b.X) : Fn a :=
  fun x => U q (a := b) (fun y => F (x,y)) t

theorem U_col (p : Law a) (q : Law b) (F : Fn (a ⊗ᶜ b)) (s : a.X) (t : b.X) :
    U (p,q) F (s,t) = U p (col q F t) s := by
  unfold U col
  rw [sum_pair]
  apply sum_congr rfl
  intro x _
  rw [U,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [kernel]; ring

theorem mean_col (p : Law a) (q : Law b) (F : Fn (a ⊗ᶜ b)) :
    mean (p,q) F = mean p (col q F b.nil) := U_col _ _ _ _ _

theorem potential_pair (K : ℝ) (p : Law a) (q : Law b) (F : Fn (a ⊗ᶜ b)) :
    potential K (p,q) F =
      ∑ t, ν b q t * (potential K p (col q F t) -
        K * b.size t * mean (a := a) p (fun x => col q F t x ^ 2)) := by
  rw [potential_sum,sum_pair,sum_comm]
  apply sum_congr rfl
  intro t _
  rw [potential_sum,← parseval_product p (col q F t),mul_sum,
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [P,ν,U_col,size]
  ring

def flip (F : Fn (a ⊗ᶜ b)) : Fn (b ⊗ᶜ a) := fun (y,x) => F (x,y)

theorem U_flip (p : Law a) (q : Law b) (F : Fn (a ⊗ᶜ b)) (s : a.X) (t : b.X) :
    U (q,p) (flip F) (t,s) = U (p,q) F (s,t) := by
  unfold U
  rw [sum_pair,sum_pair (a := a) (b := b),sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [flip,kernel,mul_comm]

theorem potential_flip (K : ℝ) (p : Law a) (q : Law b) (F : Fn (a ⊗ᶜ b)) :
    potential K (q,p) (flip F) = potential K (p,q) F := by
  rw [potential_sum,potential_sum,sum_pair,sum_pair (a := a) (b := b),sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  simp only [P,U_flip,ν,size,mul_comm,add_comm]

variable {K : ℝ} {p : Law a} {q : Law b} {r : Law c} {w : Law d}
  {φ : a.X → b.X} {ψ : c.X → d.X}

theorem Subst.id (K : ℝ) (p : Law a) : Subst (a := a) (b := a) K p p id :=
  ⟨fun _ => rfl, fun _ => le_rfl⟩

theorem Subst.trans {τ : b.X → c.X} (h : Subst K p q φ) (k : Subst K q r τ) :
    Subst K p r (τ ∘ φ) := by
  constructor
  · intro F
    exact (h.law (F ∘ τ)).trans (k.law F)
  · intro F
    exact (h.le (F ∘ τ)).trans (k.le F)

theorem Subst.left (h : Subst K p q φ) (r : Law c) :
    Subst (a := a ⊗ᶜ c) (b := b ⊗ᶜ c) K (p,r) (q,r) (fun (x,y) => (φ x,y)) := by
  constructor
  · intro F
    rw [mean_col,mean_col]
    exact h.law (col r F c.nil)
  · intro F
    rw [potential_pair,potential_pair]
    apply sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ (ν_nn _ _)
    apply sub_le_sub (h.le (col r F t))
    rw [← h.law (fun x => col r F t x ^ 2)]
    exact le_rfl

theorem Subst.swap (K : ℝ) (p : Law a) (r : Law c) :
    Subst (a := a ⊗ᶜ c) (b := c ⊗ᶜ a) K (p,r) (r,p) (fun (x,y) => (y,x)) := by
  constructor
  · intro F
    exact U_flip r p F c.nil a.nil
  · intro F
    exact (potential_flip K r p F).le

theorem Subst.pair (h : Subst K p q φ) (k : Subst K r w ψ) :
    Subst (a := a ⊗ᶜ c) (b := b ⊗ᶜ d) K (p,r) (q,w) (fun (x,y) => (φ x,ψ y)) :=
  (h.left r).trans ((Subst.swap K q r).trans ((k.left q).trans (Subst.swap K w q)))

theorem Subst.bound {C : ℝ} (h : Subst (C*log 2) p q φ) {F : Fn b}
    (hf : Boolean F) (hF : Bound C q F) : Bound C p (F ∘ φ) := by
  rw [bound_iff (show Boolean (a := a) (F ∘ φ) from fun x => hf (φ x)),h.law]
  exact (h.le F).trans ((bound_iff hf).mp hF)

end FEI
