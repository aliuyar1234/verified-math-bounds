module

public import HerzogSchonheim.LongOrbit
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-! # Binomial divisibility for a disjoint partner of small degree (Lemma 2) -/

public section
namespace HerzogSchonheim
open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

private theorem embedding_of_set {s : Set X} {k : ℕ} (h : s.ncard = k) :
    ∃ f : Fin k ↪ X, Set.range f = s := by
  have he : Nat.card s = k := (Nat.card_coe_set_eq _).trans h
  subst k
  let e := (Finite.equivFin s).symm
  refine ⟨⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

omit [Finite G] in
theorem index_of_set {s : Set X} (h : IsMultiplyPretransitive G X s.ncard) :
    (stabilizer G s).index = (Nat.card X).choose s.ncard := by
  have eq : orbit G s = {t : Set X | t ⊆ Set.univ ∧ t.ncard = s.ncard} := by
    ext t
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨Set.subset_univ _,Set.ncard_smul_set a s⟩
    · rintro ⟨_,ht⟩
      obtain ⟨f,hf⟩ := embedding_of_set (rfl : s.ncard = s.ncard)
      obtain ⟨g,hg⟩ := embedding_of_set ht
      obtain ⟨a,ha⟩ := exists_smul_eq G f g
      refine ⟨a,?_⟩
      calc
        a • s = a • Set.range f := congrArg (a • ·) hf.symm
        _ = Set.range (a • f) := Set.smul_set_range a f
        _ = t := by rw [ha,hg]
  rw [index_stabilizer,eq,Set.ncard_powerset_ncard (Set.finite_univ (α := X)),Set.ncard_univ]

variable {A B : Subgroup G}

omit [Finite G] in
theorem intransitive_of_disjoint {a b : G}
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) (x : G ⧸ A) :
    orbit B x ≠ Set.univ := by
  intro h
  let y : G ⧸ A := QuotientGroup.mk (1:G)
  have he : orbit B y = orbit B x := orbit_eq_iff.mpr (h.ge (Set.mem_univ _))
  have hm : (QuotientGroup.mk (b⁻¹ * a) : G ⧸ A) ∈ orbit B y := (he.trans h).ge (Set.mem_univ _)
  obtain ⟨k,hk⟩ := hm
  change (QuotientGroup.mk (k.val * 1) : G ⧸ A) = _ at hk
  have hmem := QuotientGroup.eq.mp hk.symm
  rw [mul_inv_rev, inv_inv, mul_one, mul_assoc] at hmem
  exact Set.disjoint_left.mp hd ((mem_leftCoset_iff a).mpr hmem) ⟨k.val,k.property,rfl⟩

theorem primitive_of_active (hp : p.Prime) (ha : p ∣ A.normalCore.index)
    (hl : p < A.index) (hm : A.index < 2*p) : IsPreprimitive G (G ⧸ A) := by
  let L := primeKernel p G
  have hn : A ≠ ⊤ := by intro h;rw [h,Subgroup.index_top] at hl;exact hp.one_lt.not_ge hl.le
  have hcard : 1 < Nat.card (G ⧸ A) := hp.one_lt.trans hl
  have : Nontrivial (G ⧸ A) := Finite.one_lt_card_iff_nontrivial.mp hcard
  rw [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ A),
    stabilizer_quotient]
  refine ⟨hn,fun U h => by_contradiction fun hu => ?_⟩
  have he := Subgroup.relIndex_mul_index h.le
  have hu2 := Subgroup.one_lt_index_of_ne_top hu
  have ha2 : 2 ≤ A.relIndex U := by
    have hh := Subgroup.index_strictAnti h
    by_contra! hlt
    have := Nat.mul_le_mul_right U.index (show A.relIndex U ≤ 1 by omega)
    rw [one_mul,he] at this
    omega
  have hlt : U.index < p := by
    have := Nat.mul_le_mul_right U.index ha2
    rw [he] at this
    omega
  have hU : L ≤ U := by
    by_contra hh
    have hk : U.subgroupOf L ≠ ⊤ := fun e => hh
      (Subgroup.relIndex_eq_one.mp (Subgroup.index_eq_one.mpr e))
    exact hlt.not_ge ((primeKernel_min hp _ hk).trans
      ((Subgroup.relIndex_le_of_le_right (H := U) (show L ≤ ⊤ from le_top)
        (by rw [Subgroup.relIndex_top_right];exact Subgroup.index_ne_zero_of_finite)).trans_eq
          (Subgroup.relIndex_top_right U)))
  have ht : A.subgroupOf L ≠ ⊤ := by
    intro ht
    have hle : L ≤ A := Subgroup.relIndex_eq_one.mp (Subgroup.index_eq_one.mpr ht)
    exact primeKernel_index (G := G) hp (ha.trans
      (Subgroup.index_dvd_of_le (Subgroup.normal_le_normalCore.mpr hle)))
  have hp' : p ≤ A.relIndex U := (primeKernel_min hp _ ht).trans
    (Subgroup.relIndex_le_of_le_right (H := A) hU (by omega))
  exact hm.not_ge ((mul_comm 2 p).le.trans ((Nat.mul_le_mul hp' hu2).trans_eq he))

theorem active_partner (hp : p.Prime)
    (ha : p ∣ A.normalCore.index) (hl : p < A.index) (hm : A.index < 2*p)
    {a b : G} (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) (hb : ¬p ∣ B.index) :
    ∃ j ∈ Finset.Icc 1 (A.index-p), A.index.choose j ∣ B.index := by
  obtain ⟨P,hP,hg,x,hx⟩ := moving_subgroup hp ha hb
  have hpr := primitive_of_active hp ha hl hm
  have ht := long_transitive hp hpr P hg x hx hl hm
  let s := (orbit B x)ᶜ
  have he : s.ncard = A.index - (orbit B x).ncard := Set.ncard_compl _
  have hs : P ≤ B := hP
  have hu : orbit P x ⊆ orbit B x := by
    rintro _ ⟨g,rfl⟩
    exact ⟨⟨g.val,hs g.property⟩,rfl⟩
  have hc : p ≤ (orbit B x).ncard := (moving_orbit hp P hg x hx hm).symm.le.trans
    (Set.ncard_le_ncard hu)
  have hh : (orbit B x).ncard < A.index := Set.ncard_lt_card (intransitive_of_disjoint hd x)
  have hp2 := hp.two_le
  have hv : Nat.card (G ⧸ A) = A.index := rfl
  refine ⟨s.ncard,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  have htr : IsMultiplyPretransitive G (G ⧸ A) s.ncard :=
    isMultiplyPretransitive_of_le (n := Nat.card (G ⧸ A)-p+1) (by omega) (by omega)
  have hb' : B ≤ stabilizer G s := by
    intro g hg
    apply mem_stabilizer_iff.mpr
    rw [show s = (orbit B x)ᶜ from rfl,Set.smul_set_compl]
    exact congrArg (fun t : Set (G ⧸ A) => tᶜ) (show g • orbit B x = orbit B x from smul_orbit (⟨g,hg⟩ : B) x)
  have hu' := Subgroup.index_dvd_of_le hb'
  rw [index_of_set htr] at hu'
  exact hu'

/-- All integers in the interval from p through the degree divide the order. -/
theorem active_image_interval (hp : p.Prime)
    (ha : p ∣ A.normalCore.index) (hl : p < A.index) (hm : A.index < 2*p)
    {k : ℕ} (hpk : p ≤ k) (hkm : k ≤ A.index) : k ∣ A.normalCore.index := by
  obtain ⟨P,_,hg,x,hx⟩ := moving_subgroup hp ha (B := ⊤) (by simp [hp.not_dvd_one])
  have ht := long_transitive hp (primitive_of_active hp ha hl hm) P hg x hx hl hm
  let j := A.index-p+1
  have hj : j ≤ A.index := by have := hp.two_le; unfold j; omega
  obtain ⟨s,_,hs⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set (G ⧸ A)))
    (by rw [Set.ncard_univ];exact hj : j ≤ (Set.univ : Set (G ⧸ A)).ncard)
  have he : (fixingSubgroup G s).index * (A.index-j).factorial = A.index.factorial :=
    ht.index_of_fixingSubgroup_mul hs
  have hv : (fixingSubgroup G s).index = A.index.descFactorial j := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (A.index-j))
    rw [he,mul_comm,Nat.factorial_mul_descFactorial hj]
  have hh : A.normalCore ≤ fixingSubgroup G s := by
    rw [A.normalCore_eq_ker]
    intro g hg
    exact (mem_fixingSubgroup_iff G).mpr fun y _ => Equiv.congr_fun (MonoidHom.mem_ker.mp hg) y
  refine dvd_trans ?_ (Subgroup.index_dvd_of_le hh)
  rw [hv,Nat.descFactorial_eq_prod_range]
  have hi : A.index-k ∈ Finset.range j := Finset.mem_range.mpr (by unfold j; omega)
  simpa only [Nat.sub_sub_self hkm] using
    Finset.dvd_prod_of_mem (fun i => A.index-i) hi

theorem active_interval (hp : p.Prime)
    (ha : p ∣ A.normalCore.index) (hl : p < A.index) (hm : A.index < 2*p)
    {k : ℕ} (hpk : p ≤ k) (hkm : k ≤ A.index) : k ∣ Nat.card G :=
  (active_image_interval hp ha hl hm hpk hkm).trans A.normalCore.index_dvd_card

theorem near_partner (hp : p.Prime) (_hG : ∀ U : Subgroup G, U ≠ ⊤ → p ≤ U.index)
    (ha : p ∣ A.normalCore.index) (hl : p < A.index) (hm : A.index < 2*p)
    {a b : G} (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) (hb : ¬p ∣ B.index) :
    ∃ j ∈ Finset.Icc 1 (A.index-p), A.index.choose j ∣ B.index :=
  active_partner hp ha hl hm hd hb

theorem near_interval (hp : p.Prime) (_hG : ∀ U : Subgroup G, U ≠ ⊤ → p ≤ U.index)
    (ha : p ∣ A.normalCore.index) (hl : p < A.index) (hm : A.index < 2*p)
    {k : ℕ} (hpk : p ≤ k) (hkm : k ≤ A.index) : k ∣ Nat.card G :=
  active_interval hp ha hl hm hpk hkm

end HerzogSchonheim
