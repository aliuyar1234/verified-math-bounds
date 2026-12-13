module

public import HerzogSchonheim.Quadrants
public import HerzogSchonheim.BlockCount

/-! # Odd prime divisors and the action on pairs -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G] {A B C : Subgroup G} {a b : G}

theorem two_block_odd {p : ℕ} (hp : p.Prime) (hl : 2 < p)
    (h : B ≤ C) (hi : 2*C.index = B.index) :
    ¬p ∣ B.normalCore.relIndex C.normalCore := by
  let : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p C.normalCore := Classical.arbitrary _
  let P := (Q : Subgroup C.normalCore).map C.normalCore.subtype
  let x : G ⧸ B := QuotientGroup.mk (1:G)
  let y : G ⧸ C := QuotientGroup.mk (1:G)
  have he : stabilizer G x = B := stabilizer_quotient _
  have hf : stabilizer G y = C := stabilizer_quotient _
  have hg : IsPGroup p P := Q.isPGroup'.map _
  have hP : P ≤ B.normalCore := by
    rw [B.normalCore_eq_ker]
    intro k hk
    apply MonoidHom.mem_ker.mpr
    ext z
    obtain ⟨g,rfl⟩ := exists_smul_eq G x z
    have hc : P ≤ stabilizer G (g • y) := by
      have hh : P ≤ C.normalCore := map_subtype_le _
      rw [C.normalCore_eq_ker] at hh
      exact fun _ hu => mem_stabilizer_iff.mpr (Equiv.congr_fun (MonoidHom.mem_ker.mp (hh hu)) (g • y))
    exact mem_stabilizer_iff.mp (lift_pair_fix hp hl he.ge (h.trans hf.ge) (by rwa [hf,eq_comm]) hg g hc hk)
  have hq : (Q : Subgroup C.normalCore) ≤ B.normalCore.subgroupOf C.normalCore :=
    fun u hu => hP ⟨u,hu,rfl⟩
  exact fun h => Q.not_dvd_index (h.trans (index_dvd_of_le hq))

theorem active_pair_blocks (h : B ≤ C) (hi : 2*C.index = B.index)
    (h7 : 7 ∣ B.normalCore.index) : 7 ∣ C.normalCore.index := by
  rw [← relIndex_mul_index (normalCore_mono h)] at h7
  exact ((by decide : Nat.Prime 7).dvd_mul.mp h7).resolve_left
    (two_block_odd (by decide) (by decide) h hi)

theorem active_both (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hA : 7 ∣ A.normalCore.index) (hl : A.index < 49)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : 7 ∣ B.normalCore.index := by
  by_contra hn
  let L := A ⊔ B.normalCore
  have ht : L ≠ ⊤ := by
    intro ht
    apply Set.disjoint_left.mp (project_disjoint hd.symm) (show b ∈ b • (B : Set G) from
      ⟨1,B.one_mem,mul_one _⟩)
    change b ∈ a • (L : Set G)
    rw [ht,mem_leftCoset_iff]
    trivial
  have hp : Nat.Prime 7 := by decide
  let : Fact (Nat.Prime 7) := ⟨hp⟩
  have hc : primeKernel 7 G ≤ B.normalCore := by
    apply iSup_le
    intro P
    obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
    have ho : Nat.Coprime (Nat.card P) B.normalCore.index := by
      rw [hk]
      exact (hp.coprime_iff_not_dvd.mpr hn).pow_left k
    exact relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes ho (relIndex_dvd_card _ _)
      (relIndex_dvd_index_of_normal _ _))
  have hs : A.subgroupOf (primeKernel 7 G) ≠ ⊤ := by
    intro ht
    have hle : primeKernel 7 G ≤ A := relIndex_eq_one.mp (index_eq_one.mpr ht)
    exact primeKernel_index (G := G) hp (hA.trans (index_dvd_of_le (normal_le_normalCore.mpr hle)))
  have ha : 7 ≤ A.relIndex L := (primeKernel_min hp _ hs).trans
    (relIndex_le_of_le_right (hc.trans le_sup_right) index_ne_zero_of_finite)
  exact hl.not_ge ((Nat.mul_le_mul ha (hG L ht)).trans_eq (relIndex_mul_index le_sup_left))

theorem eighteen_fifty (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 18) (hb : B.index = 50) (h7 : 7 ∣ A.normalCore.index)
    (h : A ≤ C) (hi : 2*C.index = A.index)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : False := by
  let D := B ⊔ A.normalCore
  have hd' := project_disjoint hd
  have hD : 7 ∣ D.normalCore.index := active_both hG h7 (by omega) hd'
  have hn : D ≠ ⊤ := by
    intro e
    apply Set.disjoint_left.mp hd' (show a ∈ a • (A : Set G) from ⟨1,A.one_mem,mul_one _⟩)
    change a ∈ b • (D : Set G)
    rw [e,mem_leftCoset_iff]
    trivial
  have h50 : D.index ∣ 50 := hb ▸ (index_dvd_of_le le_sup_left : D.index ∣ B.index)
  have h25 : ¬25 ∣ D.index := by
    intro h25
    have hc := h25.trans (index_dvd_of_le (show A.normalCore ≤ D from le_sup_right))
    rw [← relIndex_mul_index (normalCore_mono h)] at hc
    have he := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
      (two_block_odd (by decide) (by decide) h hi)
    have h' := (he.pow_left 2).dvd_of_dvd_mul_left hc
    have hh := C.index_normalCore_dvd_factorial_index
    rw [show C.index = 9 by omega] at hh
    exact (by decide : ¬5^2 ∣ Nat.factorial 9) (h'.trans hh)
  have he : D.index = 10 := (by decide : ∀ d ∈ Icc 7 50, d ∣ 50 → ¬25 ∣ d → d = 10) _
    (mem_Icc.mpr ⟨hG _ hn,Nat.le_of_dvd (by decide) h50⟩) h50 h25
  have hh := ten_partner he hD hd'.symm
  omega

end HerzogSchonheim
