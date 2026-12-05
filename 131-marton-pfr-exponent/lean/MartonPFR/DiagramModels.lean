import MartonPFR.Clusters

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
noncomputable section

def TablesCompatible (o : Array OrdinaryColumn) (t : Array SharedColumn) : Prop :=
  (∀ j : Fin 3, o[j.val]?.getD .other = .other ∧ t[j.val]?.getD .other = .other) ∧
  ∀ j : Fin t.size, t[j]≠.other → o[j.val]?.getD .other = .other

instance (o : Array OrdinaryColumn) (t : Array SharedColumn) : Decidable (TablesCompatible o t) := by
  unfold TablesCompatible
  infer_instance

variable {G : Type} [Fintype G] [AddCommGroup G]
variable (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ)
variable (o : Array OrdinaryColumn) (t : Array SharedColumn)

def innerOther (j : Nat) : ℝ :=
  match t[j]?.getD .other with
  | .entropy m b => (sharedSample τ m w F).center b
  | .potential m b v => (sharedSample τ m w F).pot τ b v
  | .cluster b => clusterValue w F b
  | .other => if j=0 then minimumCost τ-2*meanCost τ w F else if j=1 then cyclicX w F else cyclicS w F / 2

def innerValue := ordinaryValue (homogeneous w F) τ o (innerOther w F τ t)

theorem innerModels (hc : TablesCompatible o t) (sym : ∀ c, translate (F c) c=F c) [Module (ZMod 2) G] :
    let x := innerValue w F τ o t
    OrdinaryValues (homogeneous w F) τ o x ∧ SharedValues w F τ t x ∧ ClusterValues w F τ t x ∧
    x 0=minimumCost τ-2*meanCost τ w F := by
  let x := innerValue w F τ o t
  have B {j : Nat} {b : SharedColumn} (h : t[j]?=some b) (hb : b≠.other) :
      o[j]?.getD .other = .other := by
    have hj : j<t.size := by
      by_contra! hle
      have N := Array.getElem?_eq_none (xs := t) (i := j) hle
      cases N.symm.trans h
    apply hc.2 ⟨j,hj⟩
    have E : t[j]=b := Option.some.inj ((Array.getElem?_eq_getElem hj).symm.trans h)
    exact E ▸ hb
  have sv : SharedValues w F τ t x := by
    constructor
    · have h := hc.1 1
      simp only [Fin.val_one] at h
      simp [x,innerValue,ordinaryValue,innerOther,h.1,h.2]
    · have h := hc.1 2
      change o[2]?.getD .other = .other ∧ t[2]?.getD .other = .other at h
      simp [x,innerValue,ordinaryValue,innerOther,h.1,h.2]
    · intro j n b h
      simp [x,innerValue,ordinaryValue,innerOther,B h (by intro eqn; cases eqn),h]
    · intro j n b v h
      simp [x,innerValue,ordinaryValue,innerOther,B h (by intro eqn; cases eqn),h]
  refine ⟨ordinaryValue_models ..,sv,concreteClusters w F τ sym sv ?_,?_⟩
  · intro j b h
    simp [innerValue,ordinaryValue,innerOther,B h (by intro eqn; cases eqn),h]
  · have h := hc.1 0
    change o[0]?.getD .other = .other ∧ t[0]?.getD .other = .other at h
    simp [innerValue,ordinaryValue,innerOther,h.1,h.2]

end
end MartonPFR.Certificate
