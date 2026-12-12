module

public import FEI.Substitution

/-! Composition at unbounded arity and depth, with the original input
blocks split between the children, and the precise single-gate targets. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real
open scoped Classical
variable {a b : Cube}

/-- Linear scores with arbitrary signed real weights on the true bits. -/
inductive LinearScore : ∀ {a : Cube}, Fn a → Prop
  | nil : LinearScore (a := unit) (fun _ => 0)
  | single (w : ℝ) : LinearScore (a := bit) (fun x => w * lit x)
  | pair {a b : Cube} {f : Fn a} {g : Fn b} :
      LinearScore f → LinearScore g → LinearScore (a := a ⊗ᶜ b) (fun (x,y) => f x + g y)

def Threshold (f : Fn a) : Prop :=
  ∃ (w : Fn a) (t : ℝ), LinearScore w ∧ ∀ x, f x = if t ≤ w x then 1 else 0

theorem Threshold.boolean {f : Fn a} (hf : Threshold f) : Boolean f := by
  obtain ⟨_,_,_,h⟩ := hf
  intro x
  rw [h]
  split <;> simp

theorem Score.linear {f : Fn a} (hf : Score f) : LinearScore f := by
  induction hf with
  | nil => exact LinearScore.nil
  | single w _ => exact LinearScore.single w
  | pair _ _ ih ig => exact ih.pair ig

theorem PositiveThreshold.threshold {f : Fn a} (hf : PositiveThreshold f) : Threshold f := by
  obtain ⟨w,t,hs,h⟩ := hf
  exact ⟨w,t,hs.linear,h⟩

abbrev GateClass := ∀ {a : Cube}, Fn a → Prop

/-- A bank of wires, disjoint banks placed side by side, or a gate taking
the existing bank as its input. There is no duplication operation. -/
inductive Forest (G : GateClass) : ∀ {a b : Cube}, (a.X → b.X) → Prop
  | wires (a : Cube) : Forest G (a := a) (b := a) id
  | pair {a b c d : Cube} {φ : a.X → b.X} {ψ : c.X → d.X} :
      Forest G (a := a) (b := b) φ → Forest G (a := c) (b := d) ψ →
        Forest G (a := a ⊗ᶜ c) (b := b ⊗ᶜ d) (fun (x,y) => (φ x,ψ y))
  | node {a b : Cube} {φ : a.X → b.X} {F : Fn b} :
      Forest G (a := a) (b := b) φ → G F →
        Forest G (a := a) (b := bit) (answer F ∘ φ)

def Single (G : GateClass) (C : ℝ) : Prop :=
  ∀ {a : Cube} {f : Fn a}, G f → ∀ p : Law a, Bound C p f

def ReadOnceGates (G : GateClass) (f : Fn a) : Prop :=
  Boolean f ∧ Forest G (a := a) (b := bit) (answer f)

theorem forest_substitution {G : GateClass} {C : ℝ}
    (hBool : ∀ {a : Cube} {f : Fn a}, G f → Boolean f) (hGate : Single G C)
    {φ : a.X → b.X} (h : Forest G (a := a) (b := b) φ) (p : Law a) :
    ∃ q : Law b, Subst (a := a) (b := b) (C * log 2) p q φ := by
  induction h with
  | wires a => exact ⟨p,Subst.id _ _⟩
  | pair _ _ ih ig =>
    obtain ⟨p,r⟩ := p
    obtain ⟨q,hq⟩ := ih p
    obtain ⟨w,hw⟩ := ig r
    exact ⟨_,hq.pair hw⟩
  | node _ hF ih =>
    obtain ⟨q,hq⟩ := ih p
    exact ⟨_,hq.trans (subst_bit (hBool hF) (hGate hF q))⟩

theorem disjoint_composition {G : GateClass} {C : ℝ}
    (hBool : ∀ {a : Cube} {f : Fn a}, G f → Boolean f) (hGate : Single G C)
    {f : Fn a} (hf : ReadOnceGates G f) (p : Law a) : Bound C p f := by
  obtain ⟨q,hq⟩ := forest_substitution hBool hGate hf.2 p
  have he : lit ∘ answer f = f := by
    funext x
    rcases hf.1 x with h|h <;> simp [Function.comp,lit,answer,h]
  have hb := hq.bound Tree.leaf.boolean (Bound.lit C q)
  rwa [he] at hb

theorem threshold_composition (hs : Single (@Threshold) (35/4))
    {f : Fn a} (hf : ReadOnceGates (@Threshold) f) (p : Law a) :
    Hplus p f ≤ (35/4) * (D p f - V p f) :=
  disjoint_composition (fun h => Threshold.boolean h) hs hf p

end FEI
