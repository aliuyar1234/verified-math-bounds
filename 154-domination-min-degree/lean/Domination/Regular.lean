import Domination.Accounting

namespace Domination.Regular

private theorem complementary (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun v => !p v)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

/-- Count closed-neighborhood incidences by sites and by uncovered vertices. -/
theorem incidence_average (sites : List α) (white : List β) (hit : α → β → Bool)
    (k : Nat) (hs : sites ≠ [])
    (hr : ∀ u ∈ white, (sites.filter (hit · u)).length = k+1) :
    ∃ c ∈ sites, ((k+1)*white.length+sites.length-1)/sites.length ≤
      (white.filter (hit c)).length := by
  let count (c : α) := (white.filter (hit c)).length
  let weight (c : α) (v : β) := if hit c v then 1 else 0
  have hw (c : α) : sumOver white (weight c) = count c := by simp [weight, count, sumOver_indicator]
  have hv (v : β) (hm : v ∈ white) : sumOver sites (weight · v) = k+1 := by
    change sumOver sites (fun c => if hit c v then 1 else 0) = _
    rw [sumOver_indicator, Nat.mul_one, hr v hm]
  have he : sumOver sites count = (k+1)*white.length := by
    rw [← sumOver_const white (k+1), ← sumOver_congr sites (fun c _ => hw c), sumOver_swap]
    exact sumOver_congr white hv
  have hm := List.length_pos_iff.mpr hs
  apply Classical.byContradiction
  intro hn
  have hb (c) (hc : c ∈ sites) : sites.length*count c+1 ≤ (k+1)*white.length := by
    apply Classical.byContradiction
    intro ht
    apply hn
    refine ⟨c,hc,(Nat.div_le_iff_le_mul hm).mpr ?_⟩
    change _ ≤ count c*sites.length+sites.length-1
    rw [Nat.mul_comm (count c)]
    omega
  have con := sumOver_le sites hb
  rw [sumOver_add, sumOver_mul, he, sumOver_const, sumOver_const, Nat.one_mul,
      Nat.mul_comm sites.length] at con
  omega

private theorem covers_pair (sites : List α) (white : List β) (hit : α → β → Bool)
    (hne : white ≠ [])
    (hp : ∀ u ∈ white, ∀ v ∈ white, ∃ c ∈ sites, hit c u = true ∧ hit c v = true) :
    ∃ c ∈ sites, min 2 white.length ≤ (white.filter (hit c)).length := by
  cases white with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil =>
      obtain ⟨c,hc,hx,_⟩ := hp x (by simp) x (by simp)
      exact ⟨c,hc,by simp [hx]⟩
    | cons y ys =>
      obtain ⟨c,hc,hx,hy⟩ := hp x (by simp) y (by simp)
      exact ⟨c,hc,by simp [hx,hy]⟩

/-- Repeatedly choose a site meeting the larger of the pair and average
    quotas. Already covered vertices may be retained so that the recursive
    input has exactly the order used by the numerical recurrence. -/
theorem greedy_cover (sites : List α) (white : List β) (hit : α → β → Bool)
    (k : Nat) (hs : sites ≠ [])
    (hr : ∀ u ∈ white, (sites.filter (hit · u)).length = k+1)
    (hp : ∀ u ∈ white, ∀ v ∈ white, ∃ c ∈ sites, hit c u = true ∧ hit c v = true) :
    ∃ C : List α, C ⊆ sites ∧ C.length ≤ coverSteps k sites.length white.length ∧
      ∀ v ∈ white, ∃ c ∈ C, hit c v = true := by
  induction horder : white.length using Nat.strongRecOn generalizing white with
  | ind z ih =>
    cases z with
    | zero =>
      have := List.length_eq_zero_iff.mp horder
      subst white
      exact ⟨[],by simp,by simp [coverSteps],by simp⟩
    | succ z =>
      have hlen : white.length = z+1 := by assumption
      have hne : white ≠ [] := List.length_pos_iff.mp (by omega)
      let avg := ((k+1)*white.length+sites.length-1)/sites.length
      let rem := uncoveredAfter k sites.length white.length
      obtain ⟨c,hc,good⟩ : ∃ c ∈ sites, (white.filter (fun v => !(hit c v))).length ≤ rem := by
        by_cases small : avg ≤ 2
        · obtain ⟨c,hc,h⟩ := covers_pair sites white hit hne hp
          have ht := complementary white (hit c)
          change _ ≤ _ at h
          refine ⟨c,hc,?_⟩
          change _ ≤ white.length - max 2 avg
          omega
        · obtain ⟨c,hc,h⟩ := incidence_average sites white hit k hs hr
          change avg ≤ _ at h
          have ht := complementary white (hit c)
          refine ⟨c,hc,?_⟩
          change _ ≤ white.length - max 2 avg
          omega
      let missed := white.filter fun v => !(hit c v)
      let next := missed ++ white.take (rem-missed.length)
      have hrle : rem < white.length := by unfold rem uncoveredAfter; omega
      have hnext : next.length = rem := by
        change missed.length ≤ rem at good
        simp only [next, List.length_append, List.length_take]
        omega
      have hsub : next ⊆ white := by
        intro v hv
        obtain h | h := List.mem_append.mp hv
        · exact (List.mem_filter.mp h).1
        · exact List.mem_of_mem_take h
      obtain ⟨C,hC,hsize,cover⟩ := ih rem (by omega) next
        (fun u hu => hr u (hsub hu)) (fun u hu v hv => hp u (hsub hu) v (hsub hv)) hnext
      refine ⟨c::C,?_,?_,?_⟩
      · intro x hx
        obtain rfl | hx := List.mem_cons.mp hx
        · exact hc
        · exact hC hx
      · change C.length+1 ≤ coverSteps k sites.length (z+1)
        rw [coverSteps]
        have he : rem = uncoveredAfter k sites.length (z+1) := by simp [rem, hlen]
        rw [he] at hsize
        omega
      · intro v hv
        cases hh : hit c v with
        | true => exact ⟨c,by simp,hh⟩
        | false =>
          have hm : v ∈ missed := List.mem_filter.mpr ⟨hv,by simp [hh]⟩
          obtain ⟨b,hb,hv⟩ := cover v (List.mem_append_left _ hm)
          exact ⟨b,List.mem_cons_of_mem _ hb,hv⟩

end Domination.Regular
