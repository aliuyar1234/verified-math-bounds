module

public import HerzogSchonheim.PrimeEdge

/-! # Involutions meeting at a single moved letter -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm Finset
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem single_commutator (f g : Perm X) (hf : f*f = 1) (hg : g*g = 1)
    (hi : (f.support ∩ g.support).card = 1) : IsThreeCycle (f*g*f*g) := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hi
  have hh (y : X) : (f y ≠ y ∧ g y ≠ y) ↔ y = x := by
    simpa [mem_support] using (Finset.ext_iff.mp hx y)
  obtain ⟨h1,h2⟩ := (hh x).mpr rfl
  have hff (y : X) : f (f y) = y := congrArg (fun σ : Perm X => σ y) hf
  have hgg (y : X) : g (g y) = y := congrArg (fun σ : Perm X => σ y) hg
  have hfg : f (g x) = g x := by
    by_contra ht
    exact h2 ((hh (g x)).mp ⟨ht,by rw [hgg];exact h2.symm⟩)
  have hgf : g (f x) = f x := by
    by_contra ht
    exact h1 ((hh (f x)).mp ⟨by rw [hff];exact h1.symm,ht⟩)
  have hne : f x ≠ g x := fun e => h2 (f.injective (e.trans hfg.symm) |>.symm)
  have he : (f*g*f*g).support = {x,f x,g x} := by
    ext y
    simp only [mem_support,Perm.mul_apply,mem_insert,mem_singleton]
    by_cases h : y = x
    · subst y;simp [hfg,hgg,h1]
    by_cases k : y = f x
    · subst y;simp [hgf,hff,hfg,hne.symm]
    by_cases l : y = g x
    · subst y;simp [hgg,hgf,hff,h2.symm]
    simp only [h,k,l,or_self,iff_false,not_not]
    by_cases hu : g y = y
    · have hft : g (f y) = f y := by
        by_contra hn
        have h1' : f y ≠ y := by rintro ht;rw [ht,hu] at hn;contradiction
        have h2' := (hh (f y)).mp ⟨by rw [hff];exact h1'.symm,hn⟩
        exact k (by rw [← h2',hff])
      rw [hu,hft,hff]
    have hgt : f (g y) = g y := by
      by_contra hn
      have h2' := (hh (g y)).mp ⟨hn,by rw [hgg];exact Ne.symm hu⟩
      exact l (by rw [← h2',hgg])
    have hfy : f y = y := by_contradiction fun hn => h ((hh y).mp ⟨hn,hu⟩)
    rw [hgt,hgg,hfy]
  apply card_support_eq_three_iff.mp
  rw [he,Finset.card_insert_of_notMem (by simp [h1.symm,h2.symm]),Finset.card_pair hne]

end HerzogSchonheim

