import ReedConjecture.Witnesses
namespace Reed
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def highIntervals : List Witness := [witness0,witness1,witness2,witness3,witness4,witness5,witness6,witness7,witness8,witness9,witness10,witness11,witness12,witness13,witness14,witness15,witness16,witness17,witness18,witness19,witness20,witness21,witness22,witness23,witness24,witness25,witness26,witness27,witness28,witness29,witness30]

def chain (last : Rat) : List Witness → Bool
  | [] => last == 1
  | w::ws => last == w.lo && w.lo < w.hi && w.z == 41/250 && chain w.hi ws

theorem chain_covered {lo a : Rat} {ws : List Witness} (ok : chain lo ws = true)
    (low : lo ≤ a) (high : a ≤ 1) (hne : ws ≠ []) :
    ∃ w ∈ ws, w.lo ≤ a ∧ a ≤ w.hi ∧ w.z = 41/250 := by
  induction ws generalizing lo with
  | nil => contradiction
  | cons w ws ih =>
    simp [chain] at ok
    obtain ⟨⟨⟨start,lt⟩,z⟩,tail⟩ := ok
    by_cases inside : a ≤ w.hi
    · exact ⟨w,.head _,start ▸ low,inside,z⟩
    · have lo' : w.hi ≤ a := by grind
      have nonempty : ws ≠ [] := by
        intro h
        rw [h] at tail
        simp [chain] at tail
        grind
      obtain ⟨v,hv,b,c,d⟩ := ih tail lo' nonempty
      exact ⟨v,.tail _ hv,b,c,d⟩

theorem closedCover : highIntervals.length = 31 ∧ chain (3/5) highIntervals = true := by decide +kernel

theorem allMargins : ∀ w ∈ highIntervals, checksReed orbitSizes w = true := by
  intro w hw
  simp only [highIntervals,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness0_verified
  · exact witness1_verified
  · exact witness2_verified
  · exact witness3_verified
  · exact witness4_verified
  · exact witness5_verified
  · exact witness6_verified
  · exact witness7_verified
  · exact witness8_verified
  · exact witness9_verified
  · exact witness10_verified
  · exact witness11_verified
  · exact witness12_verified
  · exact witness13_verified
  · exact witness14_verified
  · exact witness15_verified
  · exact witness16_verified
  · exact witness17_verified
  · exact witness18_verified
  · exact witness19_verified
  · exact witness20_verified
  · exact witness21_verified
  · exact witness22_verified
  · exact witness23_verified
  · exact witness24_verified
  · exact witness25_verified
  · exact witness26_verified
  · exact witness27_verified
  · exact witness28_verified
  · exact witness29_verified
  · exact witness30_verified

theorem finiteReedCover (a : Rat) (low : 3/5 ≤ a) (high : a ≤ 1) :
    ∃ w ∈ highIntervals, w.lo ≤ a ∧ a ≤ w.hi ∧ w.z = 41/250 ∧ checksReed orbitSizes w = true := by
  obtain ⟨w,hw,hlo,hhi,hz⟩ := chain_covered closedCover.2 low high (by intro h; have := closedCover.1; rw [h] at this; contradiction)
  exact ⟨w,hw,hlo,hhi,hz,allMargins w hw⟩

theorem sparse_seven_twentyfifths :
    checksMinimum orbitSizes witness31 (22767117397/175000000000) = true ∧
    (1300975/10000000 : Rat) < 22767117397/175000000000 :=
  ⟨witness31_verified,by decide +kernel⟩

theorem sparse_half :
    checksMinimum orbitSizes witness32 (2181080783653/10^13) = true ∧
    (218108/1000000 : Rat) < 2181080783653/10^13 :=
  ⟨witness32_verified,by decide +kernel⟩
end Reed
