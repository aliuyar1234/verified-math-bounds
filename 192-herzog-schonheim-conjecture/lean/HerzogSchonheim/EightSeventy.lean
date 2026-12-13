module

public import HerzogSchonheim.FiveSection
import all HerzogSchonheim.SevenMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An extra factor of five in the presence of indices eight and seventy -/

@[expose] public section
namespace HerzogSchonheim
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}


theorem HasSevenFactor.no_five (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {A : Subgroup G} (ha : A.index = 8) (hf : HasSevenFactor A) : ¬5 ∣ A.normalCore.index := by
  obtain ⟨U,hu,h7,h5⟩ := hf
  let R := U.normalCore
  have hk : A.normalCore ≤ R := normal_le_normalCore.mpr hu
  intro hd
  have he : A ⊔ R = ⊤ := by
    have hl := index_dvd_of_le (le_sup_left : A ≤ A ⊔ R)
    rw [ha] at hl
    by_contra hn
    have h8 : (A ⊔ R).index = 8 := (by decide : ∀ d ∈ Icc 7 8, d ∣ 8 → d = 8)
      _ (mem_Icc.mpr ⟨hG _ hn,Nat.le_of_dvd (by decide) hl⟩) hl
    have ht : A ⊔ R ≤ A := by
      by_contra hh
      have := index_strictAnti (lt_of_le_not_ge le_sup_left hh)
      omega
    exact h5 (hd.trans (index_dvd_of_le (normal_le_normalCore.mpr (le_sup_right.trans ht))))
  have h8 : (A.subgroupOf R).index = 8 := by
    have hh := normal_index_split A R
    rw [he,index_top,mul_one,ha] at hh
    exact hh
  have hh : (A.subgroupOf R).normalCore = A.normalCore.subgroupOf R := by
    apply le_antisymm
    · intro z hz g
      obtain ⟨a,ha',r,hr,rfl⟩ := mem_sup_of_normal_right.mp (show g ∈ A ⊔ R by rw [he];trivial)
      have hh : r*z.val*r⁻¹ ∈ A := hz (⟨r,hr⟩ : R)
      change a*r*z.val*(a*r)⁻¹ ∈ A
      rw [mul_inv_rev]
      simpa only [mul_assoc] using A.mul_mem (A.mul_mem ha' hh) (A.inv_mem ha')
    exact normal_le_normalCore.mpr (fun z hz => A.normalCore_le hz)
  have heq : (A.subgroupOf R).normalCore.index * R.index = A.normalCore.index := by
    rw [hh]
    exact relIndex_mul_index hk
  rw [← heq] at hd
  have h5' := ((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_right h5
  have h7' := active_image_interval (by decide : Nat.Prime 5) h5' (by omega) (by omega)
    (by decide : 5 ≤ 7) (by omega)
  have hh' : 7 ∣ R.index := h7 ▸ index_dvd_of_le U.normalCore_le
  have h49 := (Nat.mul_dvd_mul h7' hh').trans (dvd_of_eq heq)
  have hh := A.index_normalCore_dvd_factorial_index
  rw [ha] at hh
  exact (by decide : ¬7*7 ∣ Nat.factorial 8) (h49.trans hh)

def Further (V : Subgroup G) : Prop := Enriched V ∨ 200 ∣ V.index

theorem eight_seventy (P : IsPartition H g)
    (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {i k : ι} (hi : (H i).index = 8) (hk : (H k).index = 70) (hf : HasSevenFactor (H i)) :
    1/2 ≤ mass H (univ.filter fun j => Further (H j)) := by
  let N := (H i).normalCore
  let B := H k ⊔ N
  have hik : i ≠ k := fun e => by subst k;omega
  have hd := project_disjoint (P.disjoint hik)
  have h8 := eight_active hG hi
  have hh : 8 ∣ B.index ∨ 14 ∣ B.index := eight_partner hi h8 hd
  have hp := hf.no_five hG hi
  have hb : B.index = 14 := by
    have hb : B.index ∣ 70 := hk ▸ index_dvd_of_le le_sup_left
    have hn : ¬5 ∣ B.index := fun h => hp (h.trans (index_dvd_of_le le_sup_right))
    exact (by decide : ∀ d ∈ Icc 1 70, d ∣ 70 → ¬5 ∣ d → 8 ∣ d ∨ 14 ∣ d → d = 14) _
      (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hb (by decide),Nat.le_of_dvd (by decide) hb⟩) hb hn hh
  have hm := Mark.of_disjoint hG hi hb hd
  refine projected_half P hG hb hm (g k) Further (fun _ h => .inl (.inl h)) ?_
  intro j hj
  by_cases hmj : Mark (H j)
  · exact .inl (.inl hmj)
  right
  have hjk : k ≠ j := by
    intro e
    subst j
    obtain ⟨U,hu,h7,h5⟩ := hm
    exact hmj ⟨U,le_sup_left.trans hu,h7,h5⟩
  obtain ⟨b,hb'⟩ := hj
  have ht : Touch H g N (g k*b.val) k := by
    rw [touch_iff,inv_mul_cancel_left]
    exact b.property
  have ht' : Touch H g N (g k*b.val) j := ⟨1,by simpa using hb'⟩
  have he : (H k).relIndex N = 5 := by
    have hh := normal_index_split (H k) N
    change (H k).relIndex N * B.index = _ at hh
    rw [hb,hk] at hh
    omega
  have hn : ¬7 ∣ (H j ⊔ N).index := by
    have hu := (H i).index_normalCore_dvd_factorial_index
    rw [hi] at hu
    exact fun h => hmj (hf.mark hG (fun h => (by decide : ¬49 ∣ Nat.factorial 8) (h.trans hu)) h)
  have h8' : 8 ∣ (H j ⊔ N).index := by
    by_cases hij : i = j
    · subst j
      rw [sup_of_le_left (H i).normalCore_le,hi]
    have hh := eight_partner hi h8 (project_disjoint (P.disjoint hij))
    exact hh.resolve_right (fun h => hn ((by decide : 7 ∣ 14).trans h))
  obtain ⟨r,hr⟩ := P.slice N (g k*b.val)
  have hdis := hr.disjoint (i := ⟨k,ht⟩) (j := ⟨j,ht'⟩) (fun e => hjk (congrArg Subtype.val e))
  have h25 := section_five (A := H k) (B := H j) hG hp he hb hn hdis
  rw [← normal_index_split (H j) N]
  exact Nat.mul_dvd_mul h25 h8'

end HerzogSchonheim
