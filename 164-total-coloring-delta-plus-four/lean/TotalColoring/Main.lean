module

public import TotalColoring.Process
public import TotalColoring.Repair
public import TotalColoring.Edges

/-!
# Assembly and the sharp support guarantee

Merge the two disjoint palettes. The edges of repair color are exactly the
last blanks, so charging them to their directed tails gives an embedding
into Z. This module does not import either public statement file.
-/

@[expose] public section
namespace TotalColoring.Construction
open Edges
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {p : V → ℕ} {c : V → V → ℕ} {Z : Set V}
    {q : ℕ} {F : V → V → Prop} {g : V → V → ℕ}

structure Finished (G : SimpleGraph V) (p : V → ℕ) (c : V → V → ℕ) (Z : Set V)
    (q : ℕ) (F : V → V → Prop) (d : V → V → ℕ) : Prop where
  symm : ∀ x y, d x y = d y x
  proper : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → d x y = d x z → y = z
  bound : ∀ ⦃x y⦄, G.Adj x y → d x y < q + 3
  safe : ∀ ⦃x y⦄, G.Adj x y → d x y ≠ p x
  stable : ∀ ⦃x y⦄, G.Adj x y → x ∉ Z → y ∉ Z → d x y = c x y
  extra : ∀ ⦃x y⦄, G.Adj x y → (q ≤ d x y ↔ Blank F x y)

theorem Stage.finish [Fintype V] (S : Stage G p c Z q F g)
    (bound : ∀ ⦃x y⦄, G.Adj x y → c x y < q) :
    ∃ d, Finished G p c Z q F d := by
  obtain ⟨r, hr⟩ := S.control.repair
  have old {x y} (e : G.Adj x y) (n : ¬Blank F x y) := S.valid e n (bound e)
  refine ⟨fun x y => if Blank F x y then r x y else g x y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have sym : Blank F x y ↔ Blank F y x := or_comm
    simp only [sym, hr.symm x y, S.symm x y]
  · intro x y z e k eq
    split at eq <;> split at eq
    next a b => exact hr.proper a b eq
    next a b => exact ((old k b).1.not_ge (eq ▸ (hr.valid a).1)).elim
    next a b => exact ((old e a).1.not_ge (eq.symm ▸ (hr.valid b).1)).elim
    next a b => exact S.proper e k a b eq
  · intro x y e
    split
    next a => exact (hr.valid a).2.1
    next a => exact lt_of_lt_of_le (old e a).1 (Nat.le_add_right q 3)
  · intro x y e
    split
    next a => exact (hr.valid a).2.2
    next a => exact (old e a).2
  · intro x y e nx ny
    split
    next b =>
      exact (b.elim (fun h => nx (S.control.support h)) (fun h => ny (S.control.support h))).elim
    next => exact S.stable e nx ny
  · intro x y e
    split
    next b => exact iff_of_true (hr.valid b).1 b
    next n => exact iff_of_false (old e n).1.not_ge n

/-- Count by a genuine injection into endpoints. No default vertex is needed,
including for a graph on the empty type. -/
theorem charge {Z : Finset V} (ctrl : Controlled p (↑Z : Set V) q F)
    (extra : Finset G.edgeSet)
    (blank : ∀ e ∈ extra, ∀ x y, e.val = s(x, y) → Blank F x y) :
    (∃ f : ↥extra ↪ ↥Z, ∀ e, (f e).val ∈ e.val.val) ∧ extra.card ≤ Z.card := by
  have orient (e : extra) : ∃ a : Z, ∃ b, F a b ∧ e.val.val = s(a.val, b) := by
    obtain ⟨x, y, eq⟩ := endpoints e.val
    rcases blank e e.prop x y eq with h | h
    · exact ⟨⟨x, ctrl.support h⟩, y, h, eq⟩
    · exact ⟨⟨y, ctrl.support h⟩, x, h, eq.trans Sym2.eq_swap⟩
  choose f b hF he using orient
  have inj : Function.Injective f := by
    intro e e' eq
    have h := hF e
    rw [eq] at h
    have same := ctrl.out h (hF e')
    apply Subtype.ext
    apply Subtype.ext
    rw [he e, he e', eq, same]
  constructor
  · refine ⟨⟨f, inj⟩, fun e => ?_⟩
    rw [he e]
    exact Sym2.mem_mk_left _ _
  · simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

variable [Fintype V]

/-- The extension theorem in terms of just adjacency and incidence.
Z can be any superset of the original conflict vertices. -/
theorem extend (G : SimpleGraph V) (ψ : G.edgeSet → Fin q) (φ : V → Fin (q + 3))
    (hψ : ∀ e f : G.edgeSet, e ≠ f → (∃ x, x ∈ e.val ∧ x ∈ f.val) → ψ e ≠ ψ f)
    (hφ : ∀ ⦃a b⦄, G.Adj a b → φ a ≠ φ b) (Z : Finset V)
    (conflict : ∀ a (e : G.edgeSet), a ∈ e.val → (ψ e).val = (φ a).val → a ∈ Z) :
    ∃ ψ' : G.edgeSet → Fin (q + 3),
      (∀ e f : G.edgeSet, e ≠ f → (∃ x, x ∈ e.val ∧ x ∈ f.val) → ψ' e ≠ ψ' f) ∧
      (∀ e : G.edgeSet, ∀ x, x ∈ e.val → ψ' e ≠ φ x) ∧
      (∀ e : G.edgeSet, (∀ x ∈ e.val, x ∉ Z) → ψ' e = (ψ e).castAdd 3) ∧
      (let extra := Finset.univ.filter fun e : G.edgeSet => q ≤ (ψ' e).val
       (∃ f : ↥extra ↪ ↥Z, ∀ e, (f e).val ∈ e.val.val) ∧ extra.card ≤ Z.card) := by
  let p := fun a => (φ a).val
  have I : Inputs G p (read ψ) (↑Z : Set V) := by
    refine ⟨fun _ _ h eq => hφ h (Fin.ext eq), read_symm ψ,
      fun _ _ _ a b => read_proper hψ a b, ?_⟩
    intro a b h eq
    rw [read_eq ψ h] at eq
    exact conflict a ⟨s(a, b), G.mem_edgeSet.mpr h⟩ (Sym2.mem_mk_left _ _) eq.symm
  obtain ⟨F, g, S⟩ := I.process q
  obtain ⟨d, D⟩ := S.finish (fun _ _ => read_lt ψ)
  obtain ⟨ψ', r⟩ := encode G d D.symm D.bound
  refine ⟨ψ', r.proper D.proper, r.safe D.safe, ?_, ?_⟩
  · intro e outside
    obtain ⟨x, y, eq⟩ := endpoints e
    have a : G.Adj x y := G.mem_edgeSet.mp (eq ▸ e.prop)
    have nx := outside x (by rw [eq]; exact Sym2.mem_mk_left _ _)
    have ny := outside y (by rw [eq]; exact Sym2.mem_mk_right _ _)
    exact Fin.ext ((r e _ _ eq).trans ((D.stable a nx ny).trans (represents_read ψ e _ _ eq).symm))
  · apply charge S.control
    intro e he x y eq
    have a : G.Adj x y := G.mem_edgeSet.mp (eq ▸ e.prop)
    apply (D.extra a).mp
    rw [← r e _ _ eq]
    exact (Finset.mem_filter.mp he).2

end TotalColoring.Construction
