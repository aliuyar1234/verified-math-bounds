import CrossingVariants.Variants
import CrossingVariants.Hereditary
namespace CrossingVariants

theorem zero_relation_line {S} (F : DrawingSemantics S) : Valid S ⟨0,0⟩ := by
  intro n m X d
  have hx : 0 ≤ X := by rw [← F.crossingCount d]; unfold numberX; exact_mod_cast Nat.zero_le _
  change 0*m-0*n ≤ X; grind

/-- An empty-relation cap gives the unit-slope seed by peeling one marked pair. -/
theorem cap_to_seed {S c} (F : DrawingSemantics S) (cap : F.DegreeCap 1 c) : Valid S ⟨1,c⟩ := by
  intro n m X d
  have h := F.marked (p := 1) (by decide) (zero_relation_line F) cap (by decide +kernel)
    (by decide +kernel) (by decide +kernel) d
  change (0/(1 : Q)^2+(1-0)*1^(2*1-2))*m-(0/(1 : Q)^3+c*(1-0)*1^(2*1-2))*n ≤ X at h
  change 1*m-c*n ≤ X
  rw [show (0/(1 : Q)^2+(1-0)*1^(2*1-2))=1 by decide +kernel,
    show (0/(1 : Q)^3)=0 by decide +kernel,show (1-0 : Q)=1 by decide +kernel,
    show (1 : Q)^(2*1-2)=1 by decide +kernel] at h
  grind

theorem two_caps_seed {S c₀ c₁} (F : DrawingSemantics S) (cap₀ : F.DegreeCap 1 c₀)
    (cap₁ : F.DegreeCap 2 c₁) : Valid S ⟨2,c₀+c₁⟩ := by
  intro n m X d
  have h := F.marked (p := 1) (by decide) (cap_to_seed F cap₀) cap₁ (by decide +kernel)
    (by decide +kernel) (show (1 : Q) ≤ (2 : Nat) by decide +kernel) d
  change (1/(1 : Q)^2+(2-1)*1^(2*2-2))*m-(c₀/(1 : Q)^3+c₁*(2-1)*1^(2*2-2))*n ≤ X at h
  change 2*m-(c₀+c₁)*n ≤ X
  rw [show (1/(1 : Q)^2+(2-1)*1^(2*2-2))=2 by decide +kernel,
    show (1 : Q)^3=1 by decide +kernel,show (2-1 : Q)=1 by decide +kernel,
    show (1 : Q)^(2*2-2)=1 by decide +kernel] at h
  have E := Rat.div_mul_cancel (a := c₀) (b := 1) (by decide +kernel)
  grind

/-- Derive the weak high-density bound from literal subdrawing closure and the
bipartite empty-relation Euler cap. Bipartite cut membership is constructed. -/
theorem weak_from_bipartite_cap {family} (closed : Hereditary family)
    (cap : (hereditary_semantics (bipartite_hereditary closed)).DegreeCap 1 2) :
    CubicClaim (CountsOf family) 100 (7813/200) := by
  let F := hereditary_semantics closed
  let FB := hereditary_semantics (bipartite_hereditary closed)
  have seed : Valid (CountsOf (bipartiteFamily family)) cutSeed := cap_to_seed FB cap
  intro n m X mem hn hm; exact row_odd_100 F FB (canonical_cuts closed) seed mem hn hm

theorem triangle_from_caps {S} (F : DrawingSemantics S) (planar : F.DegreeCap 1 2)
    (onePlane : F.DegreeCap 2 3) : CubicClaim S 100 (18369/1000) := by
  have seed : Valid S triSeed := by
    intro n m X mem; have h := two_caps_seed F planar onePlane mem
    change 2*m-(2+3)*n ≤ X at h; change 2*m-5*n ≤ X; grind
  intro n m X mem hn hm; exact row_tri_100 F seed mem hn hm
end CrossingVariants
