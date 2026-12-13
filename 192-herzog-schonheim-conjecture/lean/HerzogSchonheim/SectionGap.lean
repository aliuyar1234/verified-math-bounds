module

public import HerzogSchonheim.ThirteenPrimitive

/-! # A single exchanged letter forces an exchange of two -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite X] [MulAction G X]

omit [Finite X] in
theorem move_two {u v : X} (hu : ∃ a : G, a • u ≠ u) (hv : ∃ b : G, b • v ≠ v) :
    ∃ c : G, c • u ≠ u ∧ c • v ≠ v := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  by_cases h : a • v = v
  swap
  · exact ⟨a,ha,h⟩
  by_cases k : b • u = u
  swap
  · exact ⟨b,k,hb⟩
  exact ⟨a*b,by rw [mul_smul,k];exact ha,by rw [mul_smul];exact fun e => hb ((MulAction.injective a) (e.trans h.symm))⟩

omit [Finite X] in
theorem smul_diff (a : G) (s t : Set X) : a • (s \ t) = a • s \ a • t := by
  rw [Set.sdiff_eq,Set.smul_set_inter,Set.smul_set_compl,Set.sdiff_eq]

theorem single_move {s t : Set X} {B : Subgroup G} (hs : B ≤ stabilizer G s)
    (ht : s.ncard = t.ncard) (h : (s \ t).ncard = 1)
    (hm : ∀ x : X, ∃ a : B, a • x ≠ x) :
    ∃ a : G, (t \ a • t).ncard = 2 := by
  have hh : (t \ s).ncard = 1 := by
    have hu := Set.ncard_inter_add_ncard_sdiff_eq_ncard s t
    have hv := Set.ncard_inter_add_ncard_sdiff_eq_ncard t s
    rw [Set.inter_comm] at hv
    omega
  obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp h
  obtain ⟨v,hv⟩ := Set.ncard_eq_one.mp hh
  obtain ⟨a,ha,hb⟩ := move_two (hm u) (hm v)
  have he : a.val • s = s := mem_stabilizer_iff.mp (hs a.property)
  have hu' := congrArg (a.val • ·) hu
  have hv' := congrArg (a.val • ·) hv
  rw [smul_diff,he,Set.smul_set_singleton] at hu' hv'
  have hu'' : a.val • u ≠ u := ha
  have hv'' : a.val • v ≠ v := hb
  have hd : a.val • u ≠ v := by
    have hx : a.val • u ∈ s := (show a.val • u ∈ s \ a.val • t by rw [hu'];simp).1
    have hy : v ∉ s := (show v ∈ t \ s by rw [hv];simp).2
    exact fun e => hy (e ▸ hx)
  refine ⟨a.val,?_⟩
  have hset : t \ a.val • t = {a.val • u,v} := by
    ext z
    have hu1 := Set.ext_iff.mp hu z
    have hv1 := Set.ext_iff.mp hv z
    have hu2 := Set.ext_iff.mp hu' z
    have hv2 := Set.ext_iff.mp hv' z
    simp only [Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff] at *
    grind
  rw [hset,Set.ncard_pair hd]

theorem gap_two {s : Set X} {B : Subgroup G} (hs : B ≤ stabilizer G s)
    (hn : Nat.card X = 2*s.ncard) (hm : ∀ x : X, ∃ a : B, a • x ≠ x)
    (ht : ∀ g : G, (s \ g • s).ncard ≠ 2) (g : G) :
    (s \ g • s).ncard ≠ 1 ∧ (s ∩ g • s).ncard ≠ 1 := by
  have he (a : G) : (g • s \ a • (g • s)).ncard ≠ 2 := by
    rw [← Set.ncard_smul_set g⁻¹,smul_diff,inv_smul_smul,← mul_smul,← mul_smul]
    exact ht _
  constructor
  · intro h
    obtain ⟨a,ha⟩ := single_move hs (Set.ncard_smul_set g s).symm h hm
    exact he a ha
  intro h
  obtain ⟨a,ha⟩ := single_move (t := (g • s)ᶜ) hs (by
    rw [Set.ncard_compl,Set.ncard_smul_set,hn];omega) (by rwa [Set.sdiff_eq,compl_compl]) hm
  rw [Set.smul_set_compl,Set.sdiff_eq,compl_compl,Set.inter_comm,← Set.sdiff_eq] at ha
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (g • s) (a • (g • s))
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (a • (g • s)) (g • s)
  rw [Set.inter_comm,Set.ncard_smul_set a] at h2
  exact he a (by omega)

end HerzogSchonheim

