module

public import HerzogSchonheim.NormalFive

/-! # A single prime factor forces invariance of the kernel of a prime-degree partner -/

public section
namespace HerzogSchonheim
open Subgroup MulAction Finset
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B N : Subgroup G} {a b : G} {q : ℕ}

theorem fix_prime_kernel (hq : q.Prime) (ha : A.index = q)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) (hb : ¬q*q ∣ B.index)
    (f : MulAut G) (hf : B.map f.toMonoidHom = B) : A.normalCore.map f.toMonoidHom = A.normalCore := by
  let D := A.normalCore.map f.toMonoidHom
  have hn : D.Normal := Normal.map (inferInstance : A.normalCore.Normal) f.toMonoidHom f.surjective
  have he : D ≤ A := by
    by_contra ht
    have hu : A ⊔ D = ⊤ := (isCoatom_of_index_prime (by rwa [ha] : A.index.Prime)).2 _
      (lt_of_le_not_ge le_sup_left (fun h => ht (le_sup_right.trans h)))
    have hh := normal_index_split A D
    rw [hu,index_top,mul_one,ha] at hh
    have hl : A.relIndex B < q := by
      let x : G ⧸ A := QuotientGroup.mk (1:G)
      have hh := Set.ncard_lt_card (intransitive_of_disjoint hd x)
      rw [← index_stabilizer,← stabilizer_subgroupOf,show stabilizer G x = A from
        stabilizer_quotient A] at hh
      exact hh.trans_eq ha
    have ht := relIndex_dvd_of_le_left D (inf_le_left : A ⊓ B ≤ A)
    rw [← relIndex_inf_mul_relIndex,hh] at ht
    have hq1 : q ∣ B.relIndex D := (hq.dvd_mul.mp ht).resolve_left (fun h =>
      hl.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) h).trans
        (relIndex_le_of_le_right inf_le_left index_ne_zero_of_finite)))
    have hq2 : q ∣ (B ⊔ D).index := by
      have ht := not_coprime_of_disjoint (project_disjoint hd)
      rw [ha] at ht
      have hm : (B ⊔ D).index = (B ⊔ A.normalCore).index := by
        rw [← index_map_equiv (B ⊔ A.normalCore) f,Subgroup.map_sup]
        change (B ⊔ D).index = (B.map f.toMonoidHom ⊔ D).index
        rw [hf]
      rw [hm]
      exact not_not.mp (hq.coprime_iff_not_dvd.not.mp ht)
    apply hb
    rw [← normal_index_split B D]
    exact Nat.mul_dvd_mul hq1 hq2
  exact eq_of_le_of_card_ge (normal_le_normalCore.mpr he) (by
    rw [card_map_of_injective (f := f.toMonoidHom) f.injective])

variable [N.Normal]

omit [Finite G] in
theorem conj_inter {X : Subgroup G} {g : G} (hg : g ∈ X) :
    (X.subgroupOf N).map (MulAut.conjNormal (H := N) g).toMonoidHom = X.subgroupOf N := by
  ext z
  rw [Subgroup.mem_map_equiv]
  change g⁻¹ * z.val * (g⁻¹)⁻¹ ∈ X ↔ z.val ∈ X
  rw [inv_inv,X.mul_mem_cancel_right hg,X.mul_mem_cancel_left (X.inv_mem hg)]

omit [Finite G] in
private theorem normalized_section {D : Subgroup N} {g : G}
    (h : D.map (MulAut.conjNormal (H := N) g).toMonoidHom = D) :
    g ∈ normalizer (D.map N.subtype : Set G) := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  have hh := congrArg (fun U : Subgroup N => U.map N.subtype) h
  rw [Subgroup.map_map] at hh ⊢
  exact hh

theorem invariant_section (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hq : q.Prime) (ha : A.relIndex N = q)
    (hg : Nat.gcd (A ⊔ N).index (B ⊔ N).index < 7) {x y : N}
    (hd : Disjoint (x • (A.subgroupOf N : Set N)) (y • (B.subgroupOf N : Set N)))
    (hn : ¬q*q ∣ B.relIndex N) : ((A.subgroupOf N).normalCore.map N.subtype).Normal := by
  let D := (A.subgroupOf N).normalCore
  let T := normalizer (D.map N.subtype : Set G)
  have hu : A ≤ T := by
    intro g hg
    apply normalized_section
    let f := MulAut.conjNormal (H := N) g
    change D.map f.toMonoidHom = D
    have h : (D.map f.toMonoidHom).Normal := Normal.map (inferInstance : D.Normal) f.toMonoidHom f.surjective
    have he : D.map f.toMonoidHom ≤ A.subgroupOf N := (map_mono (A.subgroupOf N).normalCore_le).trans
      (conj_inter hg).le
    exact eq_of_le_of_card_ge (normal_le_normalCore.mpr he)
      (by rw [card_map_of_injective (f := f.toMonoidHom) f.injective])
  have hv : B ≤ T := by
    intro g hg
    exact normalized_section (fix_prime_kernel hq ha hd hn
      (MulAut.conjNormal (H := N) g) (conj_inter hg))
  have hw : N ≤ T := by
    intro g hg
    apply normalized_section
    exact Normal.map_conj_eq (H := D) (⟨g,hg⟩ : N)
  apply normalizer_eq_top_iff.mp
  change T = ⊤
  by_contra ht
  have hh : T.index ∣ Nat.gcd (A ⊔ N).index (B ⊔ N).index :=
    Nat.dvd_gcd (index_dvd_of_le (sup_le hu hw)) (index_dvd_of_le (sup_le hv hw))
  exact hg.not_ge ((hG T ht).trans (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero index_ne_zero_of_finite)) hh))

theorem section_five (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h5 : ¬5 ∣ N.index) (ha : A.relIndex N = 5) (ha' : (A ⊔ N).index = 14)
    (hb : ¬7 ∣ (B ⊔ N).index) {x y : N}
    (hd : Disjoint (x • (A.subgroupOf N : Set N)) (y • (B.subgroupOf N : Set N))) :
    25 ∣ B.relIndex N := by
  by_contra hn
  have hg : Nat.gcd (A ⊔ N).index (B ⊔ N).index < 7 := by
    let d := Nat.gcd (A ⊔ N).index (B ⊔ N).index
    have hh : d ∣ 14 := ha' ▸ Nat.gcd_dvd_left _ _
    have hk : ¬7 ∣ d := fun h => hb (h.trans (Nat.gcd_dvd_right _ _))
    exact (by decide : ∀ t ∈ Icc 1 14, t ∣ 14 → ¬7 ∣ t → t < 7) _
      (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hh (by decide),Nat.le_of_dvd (by decide) hh⟩) hh hk
  exact no_five_section (A := A.subgroupOf N) hG h5 ha
    (invariant_section (A := A) (B := B) hG (by decide : Nat.Prime 5) ha hg hd hn)

end HerzogSchonheim
