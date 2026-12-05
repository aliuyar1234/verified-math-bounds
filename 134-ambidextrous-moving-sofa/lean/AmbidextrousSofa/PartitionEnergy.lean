import Mathlib.Data.List.Induction
import AmbidextrousSofa.Routing

namespace AmbidextrousSofa.Ordered
open Set

private theorem peakSum_le {α : Type*} (ls : List α) (old new cost : α → ℝ)
    (h : ∀ i ∈ ls, old i-cost i/2 ≤ new i) :
    (ls.map old).sum-(ls.map cost).sum/2 ≤ (ls.map new).sum := by
  induction ls with
  | nil => simp
  | cons i ls ih =>
    have he := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons]
    linarith

private theorem switchSum_eq {α : Type*} (ls : List α) (old new cost : α → α → ℝ)
    (rel : α → α → Prop) (ord : ls.Pairwise rel)
    (h : ∀ i j, rel i j → new i j=old i j+cost i j/2) :
    switchCosts new ls = switchCosts old ls+switchCosts cost ls/2 := by
  induction ls using List.twoStepInduction with
  | nil => simp [switchCosts]
  | singleton a => simp [switchCosts]
  | cons_cons i j xs _ ih =>
    have ho := List.pairwise_cons.mp ord
    have hh := h i j (ho.1 j (by simp))
    have ht := ih j ho.2
    change new i j+switchCosts new (j::xs) = old i j+switchCosts old (j::xs) +
      (cost i j+switchCosts cost (j::xs))/2
    linarith

/-- Compensation inequality for a whole decreasing sequence of active labels.
The new cuts follow the affine intersections of the neighbouring arms.
Only the new peaks need to be chosen, and they may lie at the endpoints. -/
theorem compensate_partition {α : Type*} (node change : ℕ → ℝ) (N : ℕ)
    (neg pos : α → ℕ) (separated : ∀ i j, neg i < pos j)
    (bounded : ∀ i, pos i ≤ N) (ordered : ∀ i j, i < j → j ≤ N → node i < node j)
    (B C : α → ℝ) (l r : ℝ) (oldCut : α → α → ℝ)
    (stationary : ∀ i j, pos j < pos i →
      -(node (neg i))*(1-oldCut i j)-C i = node (pos j)*oldCut i j-B j)
    (newPeak : α → ℝ) (newPeak_inside : ∀ i, newPeak i ∈ Icc l r)
    (i : α) (xs : List α) (ord : (i::xs).Pairwise (fun i j => pos j < pos i)) :
    let labels := i::xs
    let t := fun j => node (pos j)
    let n := fun j => -node (neg j)
    let b := fun j => B j+change (pos j)
    let c := fun j => C j+change (neg j)
    let refPeak := fun j => clippedPeak (t j) (n j) (B j) (C j) l r
    let peak := fun j x => peakEnergy (t j) (n j) (b j) (c j) x
    let cut := fun i j x => cutEnergy (n i) (t j) (c i) (b j) x
    let shifted := fun i j => oldCut i j + (change (pos j)-change (neg i))/(n i+t j)
    (labels.map (fun j => peak j (refPeak j))).sum
        + switchCosts (fun k j => cut k j (oldCut k j)) labels ≤
      prefixEnergy node change N/2 + (labels.map (fun j => peak j (newPeak j))).sum
        + switchCosts (fun k j => cut k j (shifted k j)) labels := by
  dsimp only
  let edge := fun a b => (change b-change a)^2/(node b-node a)
  let ref' := fun j => clippedPeak (node (pos j)) (-node (neg j)) (B j) (C j) l r
  let peak := fun j x => peakEnergy (node (pos j)) (-node (neg j))
    (B j+change (pos j)) (C j+change (neg j)) x
  let cut := fun i j x => cutEnergy (-node (neg i)) (node (pos j))
    (C i+change (neg i)) (B j+change (pos j)) x
  let shifted := fun i j => oldCut i j+(change (pos j)-change (neg i))/(-node (neg i)+node (pos j))
  have hh (j) : peak j (ref' j)-edge (neg j) (pos j)/2 ≤ peak j (newPeak j) := by
    have hp : 0 < node (pos j)+ -node (neg j) := by linarith [ordered _ _ (separated j j) (bounded j)]
    have he := peak_perturbation (b:=B j+change (pos j)) (c:=C j+change (neg j))
      (B:=B j) (C:=C j) hp (newPeak_inside j)
    dsimp only at he
    dsimp only [peak,edge,ref']
    rw [show B j+change (pos j)-B j=change (pos j) by ring,
      show C j+change (neg j)-C j=change (neg j) by ring,
      mul_comm (2:ℝ),div_mul_eq_div_div] at he
    simpa only [sub_eq_add_neg] using he
  have hc (i j) (hji : pos j < pos i) :
      cut i j (shifted i j) = cut i j (oldCut i j) + edge (neg i) (pos j)/2 := by
    have hp : 0 < -node (neg i)+node (pos j) := by linarith [ordered _ _ (separated i j) (bounded j)]
    have he := free_cut_perturbation (c:=C i+change (neg i)) (b:=B j+change (pos j))
      hp (stationary i j hji)
    dsimp only at he
    dsimp only [cut,shifted,edge]
    rw [show B j+change (pos j)-B j=change (pos j) by ring,
      show C i+change (neg i)-C i=change (neg i) by ring,
      mul_comm (2:ℝ),div_mul_eq_div_div] at he
    simpa only [sub_eq_add_neg,add_comm (node (pos j))] using he
  have hp := peakSum_le (i::xs) (fun j => peak j (ref' j)) (fun j => peak j (newPeak j))
    (fun j => edge (neg j) (pos j)) (fun j _ => hh j)
  have hc' := switchSum_eq (i::xs) (fun i j => cut i j (oldCut i j))
    (fun i j => cut i j (shifted i j)) (fun i j => edge (neg i) (pos j))
    (fun i j => pos j < pos i) ord hc
  have route := ordered_peak_costs node change N neg pos separated bounded ordered i xs ord
  change ((i::xs).map (fun j => edge (neg j) (pos j))).sum ≤
    switchCosts (fun i j => edge (neg i) (pos j)) (i::xs) + prefixEnergy node change N at route
  change ((i::xs).map (fun j => peak j (ref' j))).sum
      + switchCosts (fun i j => cut i j (oldCut i j)) (i::xs) ≤
    prefixEnergy node change N/2+((i::xs).map (fun j => peak j (newPeak j))).sum+
      switchCosts (fun i j => cut i j (shifted i j)) (i::xs)
  linarith only [hp,hc',route]

end AmbidextrousSofa.Ordered
