import CoveringSystems.Frozen
import CoveringSystems.FinalTail

namespace CoveringSystems.R4
open PrimeStage DivisorModel

def finiteStages (N H : Nat) := (List.range (N+1)).filterMap (Schedule.entry H caps)

theorem entry_info {H p : Nat} {b : PrimeStage} (h : Schedule.entry H caps p = some b) :
    b.prime = p ∧ PrimeIndex.IsPrime p ∧ b.δ = ((caps p).val : Rat)/10000 := by
  unfold Schedule.entry at h
  split at h
  · rename_i hq; cases h; exact ⟨rfl,(Schedule.primeTest_spec _).mp hq,rfl⟩
  · contradiction

theorem finiteStages_sorted (N H : Nat) :
    (finiteStages N H).Pairwise (fun b c => b.prime < c.prime) := by
  apply List.pairwise_filterMap.mpr
  apply List.pairwise_lt_range.imp
  intro p q hp b hb c hc
  simpa [(entry_info hb).1,(entry_info hc).1] using hp

private theorem finiteStages_pos {N : Nat} (hN : 2 ≤ N) (H : Nat) : 0 < (finiteStages N H).length := by
  let b : PrimeStage := ⟨2,by decide,H,((caps 2).val : Rat)/10000,by decide +kernel,by decide +kernel⟩
  have he : Schedule.entry H caps 2 = some b := by simp [Schedule.entry,show Schedule.primeTest 2=true by decide,b]
  have h : b ∈ finiteStages N H := List.mem_filterMap.mpr ⟨2,List.mem_range.mpr (by omega),he⟩
  exact List.length_pos_of_mem h

/-- Uniform cubic upper bound beyond the last finite prime. -/
def remainder (N H : Nat) : Rat :=
  ((finiteStages N H).map momentFactor).prod / (Tail.chargeScale*((finiteStages N H).length : Rat)^2)

theorem scheduled_cut {N H : Nat} (hN : 300000000 ≤ N) (hH : N ≤ H) :
    jointCost 13225 (Schedule.stages H caps) [1] ≤ jointCost 13225 (finiteStages N H) [1]+remainder N H := by
  let tail := ((List.range (H-N)).map ((N+1) + ·)).filterMap (Schedule.entry H caps)
  have he : Schedule.stages H caps = finiteStages N H ++ tail := by
    unfold Schedule.stages finiteStages tail
    conv => lhs; rw [show H+1 = (N+1)+(H-N) by omega,List.range_add,List.filterMap_append]
  have hs : (Schedule.stages H caps).Pairwise (fun b c => b.prime < c.prime) := finiteStages_sorted H H
  have hpr : ∀ b ∈ Schedule.stages H caps, PrimeIndex.IsPrime b.prime := by
    intro b hb
    obtain ⟨p,_,hd⟩ := List.mem_filterMap.mp hb
    simpa [(entry_info hd).1] using (entry_info hd).2.1
  have hx : ∀ b ∈ tail, 300000000 < b.prime ∧ b.δ = 1/2 := by
    intro b hb
    obtain ⟨p,hp,hd⟩ := List.mem_filterMap.mp hb
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hh,_,hc⟩ := entry_info hd
    refine ⟨by omega,?_⟩
    rw [hc]
    have h1 : ¬N+1+n=2 := by omega
    have h2 : ¬N+1+n≤100003 := by omega
    have h3 : ¬N+1+n≤300000000 := by omega
    simp only [caps,numerator,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
    decide +kernel
  have hcount := Rat.natCast_pos.mpr (finiteStages_pos (by omega : 2 ≤ N) H)
  have hp := Rat.mul_pos (by decide +kernel : 0 < Tail.chargeScale) (Rat.pow_pos (n := 2) hcount)
  have hr := Rat.div_mul_cancel (a := ((finiteStages N H).map momentFactor).prod) (Rat.ne_of_gt hp)
  rw [he] at hs hpr ⊢
  apply finite_prefix_bound 13225 _ tail hs hpr (fun b h => Nat.le_of_lt (hx b h).1) (fun b h => (hx b h).2)
  · unfold remainder; rw [Rat.div_def]; exact Rat.mul_nonneg (product_nonneg _) (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  · unfold remainder; grind only

/-- Every counterexample forces the finite, frozen R4 bound including the explicit remainder to reach one. -/
theorem finite_obstruction {S : List (Nat × Int)} (hm : ∀ p ∈ S, 1 < p.1)
    (hd : (S.map Prod.fst).Nodup) (hc : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n-p.2)
    (hk : ∀ p ∈ S, 13225 ≤ p.1) {H : Nat} (hH : period S ≤ H) (hl : 300000000 ≤ H) :
    1 ≤ jointCost 13225 (finiteStages 300000000 H) [1]+remainder 300000000 H :=
  Rat.le_trans (necessary_at_13225 hm hd hc hk hH) (scheduled_cut (Nat.le_refl _) hl)

end CoveringSystems.R4
