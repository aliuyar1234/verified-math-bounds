module

public import HerzogSchonheim.Matching

/-! # The binary action inside blocks of size two -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical
variable {G : Type*} [Group G] {A C : Subgroup G}

theorem flip_cocycle (h : A ≤ C) (h2 : A.relIndex C = 2) :
    ∃ v : G → G ⧸ C → ZMod 2,
      (∀ g k : G, ∀ x, v (g*k) x = v g (k • x) + v k x) ∧
      (∀ x, ∃ u : G, u • x = x ∧ v u x ≠ 0) ∧
      ∀ g ∈ A.normalCore, ∀ x, v g x = 0 := by
  let X := G ⧸ C
  let a : X := QuotientGroup.mk (1:G)
  have he : stabilizer G a = C := stabilizer_quotient _
  choose r hr using fun x : X => exists_smul_eq G a x
  let t (g : G) (x : X) := (r (g • x))⁻¹ * g * r x
  have ht (g : G) (x : X) : t g x ∈ C := by
    rw [← he,mem_stabilizer_iff]
    unfold t
    rw [mul_smul,mul_smul,hr]
    exact inv_smul_eq_iff.mpr (hr _).symm
  let v (g : G) (x : X) : ZMod 2 := if t g x ∈ A then 0 else 1
  refine ⟨v,?_,?_,?_⟩
  · intro g k x
    have hu : t (g*k) x = t g (k • x) * t k x := by
      unfold t
      rw [mul_smul]
      group
    have hh : t g (k • x) * t k x ∈ A ↔ (t g (k • x) ∈ A ↔ t k x ∈ A) :=
      mul_mem_iff_of_index_two (H := A.subgroupOf C) h2
        (a := ⟨_,ht g (k • x)⟩) (b := ⟨_,ht k x⟩)
    unfold v
    rw [hu]
    by_cases h1 : t g (k • x) ∈ A <;> by_cases h2 : t k x ∈ A <;>
      simp only [hh,h1,h2,iff_true,iff_false,
        ite_true,ite_false] <;> decide
  · intro x
    obtain ⟨u,hu,hn⟩ : ∃ u ∈ C, u ∉ A := by
      by_contra! hle
      have hh := relIndex_eq_one.mpr (show C ≤ A from fun u hu => hle u hu)
      omega
    let k := r x * u * (r x)⁻¹
    have hk : k • x = x := by
      have hu' := mem_stabilizer_iff.mp (he.symm ▸ hu : u ∈ stabilizer G a)
      have hr' : (r x)⁻¹ • x = a := inv_smul_eq_iff.mpr (hr x).symm
      unfold k
      rw [mul_smul,hr',mul_smul,hu',hr]
    have ht' : t k x = u := by unfold t;rw [hk];unfold k;group
    exact ⟨k,hk,by simp [v,ht',hn]⟩
  intro g hg x
  have hc : g ∈ C.normalCore := normalCore_mono h hg
  rw [C.normalCore_eq_ker] at hc
  have hx : g • x = x := Equiv.congr_fun (MonoidHom.mem_ker.mp hc) x
  have hh : t g x ∈ A := by
    unfold t
    rw [hx]
    simpa using hg (r x)⁻¹
  simp [v,hh]

end HerzogSchonheim
