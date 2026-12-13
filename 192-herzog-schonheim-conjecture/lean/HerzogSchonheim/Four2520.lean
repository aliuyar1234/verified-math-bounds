module

public import HerzogSchonheim.Triple2520
import all HerzogSchonheim.Clean
import all HerzogSchonheim.ThreeFour
import all HerzogSchonheim.Contacts

/-! # A shared subgroup of order three restricts contacts at five and seven -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup Piece
open scoped Classical Pointwise
variable {A B C D : Piece Alt7}

private theorem normalizer_three (L : Subgroup Alt7) (hc : Nat.card L = 3) :
    ¬5 ∣ Nat.card (normalizer (L : Set Alt7)) ∧ ¬7 ∣ Nat.card (normalizer (L : Set Alt7)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := central_bound L hc
  rw [inf_of_le_left (centralizer_le_normalizer _)] at h
  have h5 := no_pair (q := 5) (p := 3) (by decide)
    (fun g : Alt7 => (seven_orders g).2.1) L hc
  have h7 := no_pair (q := 7) (p := 3) (by decide)
    (fun g : Alt7 => (seven_orders g).2.2) L hc
  exact ⟨fun hd => h5 (by have := hd.trans h; omega),fun hd => h7 (by have := hd.trans h; omega)⟩

theorem limit_contact (ha : A.size = 6) (hb : B.size = 9) (he : A.meet B = 3)
    (hd : D.size = 5 ∨ D.size = 7 ∨ D.size = 10) :
    (D.set ∩ (A.set ∪ B.set)).ncard ≤ D.size/5 := by
  have hab : 0 < A.meet B := by omega
  have hba : B.meet A = A.meet B := by rw [meet,meet,Set.inter_comm]
  let L := A.group ⊓ B.group
  let K := Subgroup.normalizer (L : Set Alt7)
  have hA : A.group ≤ K := by
    unfold K L
    rw [inf_comm,← Subgroup.normal_subgroupOf_iff_le_normalizer_inf]
    apply Subgroup.normal_of_index_eq_two
    rw [index_meet hab,ha,he]
  have hB : B.group ≤ K := by
    apply Subgroup.normal_subgroupOf_iff_le_normalizer_inf.mp
    apply Subgroup.normal_of_index_eq_minFac_card
    change _ = B.size.minFac
    rw [index_meet (by omega : 0 < B.meet A),hba,hb,he]
    decide +kernel
  obtain ⟨h5,h7⟩ := normalizer_three L ((meet_eq hab).symm.trans he)
  obtain ⟨x,hx,hy⟩ := Set.nonempty_of_ncard_ne_zero hab.ne'
  let Q : Piece Alt7 := ⟨K,x⟩
  have hu : A.set ∪ B.set ⊆ Q.set := by
    rw [translate hx,translate hy]
    exact Set.union_subset (fun _ ⟨a,ha,he⟩ => ⟨a,hA ha,he⟩) (fun _ ⟨b,hb,he⟩ => ⟨b,hB hb,he⟩)
  refine (Set.ncard_le_ncard (Set.inter_subset_inter_right D.set hu)).trans
    ((meet_le D Q).trans ?_)
  have ha := Nat.gcd_dvd_left D.size Q.size
  have hu : ¬5 ∣ D.size.gcd Q.size := fun h => h5 (h.trans (Nat.gcd_dvd_right _ _))
  have hv : ¬7 ∣ D.size.gcd Q.size := fun h => h7 (h.trans (Nat.gcd_dvd_right _ _))
  have hl := Nat.le_of_dvd (by omega : 0 < D.size) ha
  have ht : ∀ t ∈ [5,7,10], ∀ u ∈ List.range (t+1), u ∣ t → ¬5 ∣ u → ¬7 ∣ u → u ≤ t/5 := by
    decide +kernel
  exact ht _ (by simpa using hd) _ (List.mem_range.mpr (by omega)) ha hu hv

theorem four_bound {l : List ℕ} {c d n : ℕ}
    (hm : 6 ∈ l ∧ 9 ∈ l ∧ c ∈ l ∧ d ∈ l)
    (hs : 2 ≤ Nat.gcd 6 c ∧ (6/Nat.gcd 6 c).Coprime 2 ∧
      (d = 5 ∨ d = 7 ∨ d = 10) ∧ Nat.gcd 6 d + Nat.gcd 9 d ≤ d/5 + 1)
    (hn : n + 3 + Nat.gcd 6 c + Nat.gcd 9 c + d/5 + d.gcd c ≤ 6 + 9 + c + d + 1) :
    Enough l n := by
  intro F hf
  let A := F 6
  let B := F 9
  let C := F c
  let D := F d
  obtain ⟨h6,h9,hc,hd⟩ := hm
  have ha : A.size = 6 := hf _ h6
  have hb : B.size = 9 := hf _ h9
  have hC : C.size = c := hf _ hc
  have hD : D.size = d := hf _ hd
  have ht : Trio A B C ∪ D.set ⊆ pile F l := by
    rintro x (((hx | hx) | hx) | hx)
    · exact ⟨6,h6,hx⟩
    · exact ⟨9,h9,hx⟩
    · exact ⟨c,hc,hx⟩
    exact ⟨d,hd,hx⟩
  have h := three_identity A B C
  have h1 := meet_le A B
  have h2 := meet_le A C
  have h3 := meet_le B C
  have h4 := meet_le D C
  rw [ha,hb,hC] at h
  rw [ha,hb,show Nat.gcd 6 9 = 3 by decide] at h1
  rw [ha,hC] at h2
  rw [hb,hC] at h3
  rw [hD,hC] at h4
  have he := Set.ncard_union_add_ncard_inter (Trio A B C) D.set
  rw [size_set,hD,Set.inter_comm] at he
  have hy : (D.set ∩ Trio A B C).ncard ≤ (D.set ∩ (A.set ∪ B.set)).ncard + D.meet C := by
    rw [Trio,Set.inter_union_distrib_left]
    exact Set.ncard_union_le _ _
  refine le_trans ?_ (Set.ncard_le_ncard ht)
  by_cases hu : A.meet B = 3
  · have hs' := limit_contact (D := D) ha hb hu (by rw [hD];exact hs.2.2.1)
    rw [hD] at hs'
    by_cases hv : A.meet C = Nat.gcd 6 c
    · have hh := triple (A := A) (B := B) (C := C) (by omega) (by omega)
        (by rw [ha,hu,hv];exact hs.2.1.symm)
      omega
    omega
  have hv := meet_gap (A := A) (B := B) (m := 3) (by rw [ha,hb];decide) (by omega)
  have hx : (D.set ∩ (A.set ∪ B.set)).ncard ≤ A.meet D + B.meet D := by
    rw [Set.inter_comm,Set.union_inter_distrib_right]
    exact Set.ncard_union_le _ _
  have h5 := meet_le A D
  have h6' := meet_le B D
  rw [ha,hD] at h5
  rw [hb,hD] at h6'
  omega

end HerzogSchonheim.Exponents.Alt7

