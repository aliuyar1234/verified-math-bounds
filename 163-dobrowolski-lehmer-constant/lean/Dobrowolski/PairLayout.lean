import Dobrowolski.GroupedProfile

namespace Dobrowolski.PairLayout

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- P selects the exterior representative of a pair. The involution
carries it to the interior representative. -/
structure Pairing (α : Type*) where
  flip : α → α
  twice : Function.Involutive flip
  outside : α → Prop
  test : DecidablePred outside
  apart : ∀ a, outside a → ¬ outside (flip a)

attribute [instance] Pairing.test

namespace Pairing

variable (p : Pairing α)

abbrev Exterior := {a : α // p.outside a}
abbrev Single := {a : α // ¬p.outside a ∧ ¬p.outside (p.flip a)}
abbrev Groups := p.Exterior ⊕ p.Single
abbrev Nodes := p.Exterior ⊕ (p.Exterior ⊕ p.Single)

noncomputable def split : p.Nodes ≃ α where
  toFun := Sum.elim Subtype.val (Sum.elim (fun a => p.flip a.val) Subtype.val)
  invFun x := if h : p.outside x then Sum.inl ⟨x,h⟩ else if h' : p.outside (p.flip x) then
    Sum.inr (Sum.inl ⟨p.flip x,h'⟩) else Sum.inr (Sum.inr ⟨x,h,h'⟩)
  left_inv u := by
    rcases u with u | (u | u)
    · simp [u.prop]
    · simp [p.apart _ u.prop,p.twice _,u.prop]
    · simp [u.prop.1,u.prop.2]
  right_inv x := by
    by_cases h : p.outside x <;> by_cases h' : p.outside (p.flip x) <;> simp [h,h',p.twice _]

def size (m : α → ℕ) : p.Groups → ℕ
  | .inl a => m a.val+m a.val
  | .inr a => m a.val

def slot (m : α → ℕ) : (q : p.Groups) → Fin (size p m q) → p.Nodes
  | .inl a, j => if j.val < m a.val then .inl a else .inr (.inl a)
  | .inr a, _ => .inr (.inr a)

def groupOf : p.Nodes → p.Groups
  | .inl e => .inl e
  | .inr (.inl e) => .inl e
  | .inr (.inr s) => .inr s

omit [Fintype α] [DecidableEq α] in
theorem slot_group (m : α → ℕ) (q : p.Groups) (i : Fin (size p m q)) :
    groupOf p (slot p m q i) = q := by
  cases q with
  | inl q => by_cases h : i.val < m q.val <;> simp [slot,h,groupOf]
  | inr q => rfl

omit [Fintype α] [DecidableEq α] in
theorem distinct (m : α → ℕ) (q r : p.Groups) (i : Fin (size p m q)) (j : Fin (size p m r))
    (h : split p (slot p m q i) = split p (slot p m r j)) : q=r :=
  (slot_group p m q i).symm.trans ((congrArg (groupOf p) ((split p).injective h)).trans (slot_group p m r j))

omit [DecidableEq α] in
theorem sum_nodes {M : Type*} [AddCommMonoid M] (m : α → ℕ)
    (hm : ∀ u, p.outside u → m (p.flip u)=m u) (f : α → M) :
    ∑ q : p.Groups, ∑ j : Fin (size p m q), f (split p (slot p m q j)) =
      ∑ u : α, m u • f u := by
  classical
  have he (a : p.Exterior) :
      ∑ j : Fin (size p m (.inl a)), f (split p (slot p m (.inl a) j)) =
      m a.val • f a.val + m a.val • f (p.flip a.val) := by
    change (∑ j : Fin (m a.val+m a.val), f (split p (if j.val < m a.val then .inl a else .inr (.inl a)))) = _
    rw [Fin.sum_univ_add]
    simp [split]
  have hs (a : p.Single) :
      ∑ j : Fin (size p m (.inr a)), f (split p (slot p m (.inr a) j)) = m a.val • f a.val := by
    change (∑ _j : Fin (m a.val), f a.val) = _
    simp
  rw [← (split p).sum_comp (fun u => m u • f u),Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [he,hs,Fintype.sum_sum_type,Finset.sum_add_distrib]
  change _ = (∑ i : p.Exterior, m i.val • f i.val) +
    ((∑ i : p.Exterior, m (p.flip i.val) • f (p.flip i.val)) + (∑ i : p.Single, m i.val • f i.val))
  simp only [hm _ (Subtype.prop _),add_assoc]

theorem counts (m : α → ℕ) (hm : ∀ u, p.outside u → m (p.flip u)=m u) (v : α) :
    ∑ q : p.Groups, (univ.filter (fun j => split p (slot p m q j)=v)).card = m v := by
  classical
  have h := sum_nodes p m hm (fun u => if u=v then (1:ℕ) else 0)
  simp only [sum_boole,Nat.cast_id,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',mem_univ,ite_true] at h
  exact h

omit [DecidableEq α] in
theorem total (m : α → ℕ) (hm : ∀ u, p.outside u → m (p.flip u)=m u) :
    ∑ q : p.Groups, size p m q = ∑ u, m u := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id] using sum_nodes p m hm (fun _ => (1:ℕ))

end Pairing

end Dobrowolski.PairLayout
