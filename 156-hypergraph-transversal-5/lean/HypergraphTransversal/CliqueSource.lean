import HypergraphTransversal.CliqueData
import HypergraphTransversal.CliqueHit

namespace HypergraphTransversal.CliqueSource

variable {α : Type} [DecidableEq α]

local notation "excess" => Clique.pairExcess
local notation "doubled" => sourcePairCost

private theorem excess_symm (E : List (List α)) (u v : α) : excess E u v = excess E v u := by
  by_cases h : u = v
  · subst v
    rfl
  · simp [Clique.pairExcess,Clique.codeg,h,Ne.symm h, and_comm]

theorem doubled_even (E : List (List α)) (F : List α) : ∃ p, doubled E F = 2*p := by
  induction F with
  | nil => exact ⟨0,rfl⟩
  | cons u F ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨mass F (excess E u) + p,?_⟩
    change mass (u::F) (fun x => mass (u::F) (excess E x)) = _
    simp only [mass_cons, mass_add]
    have h := mass_congr F (fun v _ => excess_symm E v u)
    change mass F (fun x => mass F (excess E x)) = 2*p at hp
    rw [h,hp]
    simp [Clique.pairExcess]
    omega

private theorem mass_filter (xs : List β) (p : β → Bool) (f : β → Nat) :
    mass (xs.filter p) f = mass xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem restrict_mass {F C : List α} (hf : F.Nodup) (hc : C.Nodup) (hs : F ⊆ C)
    (w : α → Nat) : mass F w = mass C (fun u => if u ∈ F then w u else 0) := by
  have hp : F.Perm (C.filter (fun u => decide (u ∈ F))) := by
    apply (List.perm_ext_iff_of_nodup hf (hc.filter _)).mpr
    intro u
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨hs h,h⟩,And.right⟩
  have he : mass F w = mass (C.filter (fun u => decide (u ∈ F))) w := (hp.map w).sum_nat
  simpa only [mass_filter,decide_eq_true_eq] using he

private theorem restrict_le {F C : List α} (hf : F.Nodup) (hc : C.Nodup) (hs : F ⊆ C)
    (w : α → Nat) : mass F w ≤ mass C w := by
  rw [restrict_mass hf hc hs]
  apply mass_mono
  intro u _
  split <;> simp_all

private theorem cost_rectangle (E : List (List α)) {F C : List α}
    (hf : F.Nodup) (hc : C.Nodup) (hs : F ⊆ C) :
    doubled E F = mass C (fun u => mass C (fun v =>
      if u ∈ F ∧ v ∈ F then excess E u v else 0)) := by
  change mass F (fun u => mass F (excess E u)) = _
  rw [restrict_mass hf hc hs]
  apply mass_congr
  intro u _
  by_cases h : u ∈ F
  · simpa [h] using restrict_mass hf hc hs (excess E u)
  · simp [h, mass_const]

omit [DecidableEq α] in
private theorem interchange3 (X : List α) (Y : List β) (Z : List γ) (f : α → β → γ → Nat) :
    mass Z (fun z => mass X (fun x => mass Y (fun y => f x y z))) =
      mass X (fun x => mass Y (fun y => mass Z (f x y))) := by
  rw [mass_swap]
  exact mass_congr _ fun x _ => mass_swap _ _ _

private theorem weighted_occurrences (E : List (List α)) (u v : α) (w : Nat) :
    mass E (fun F => if u ∈ F ∧ v ∈ F then w else 0) =
      w * E.countP (fun F => decide (u ∈ F ∧ v ∈ F)) := by
  induction E with
  | nil => simp
  | cons F E ih =>
    by_cases h : u ∈ F ∧ v ∈ F <;> simp_all [Nat.mul_add,Nat.add_comm]

omit [DecidableEq α] in
private theorem term_le_sum {x : α} {xs : List α} (h : x ∈ xs) (w : α → Nat) :
    w x ≤ mass xs w := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [mass_cons]
    rcases List.mem_cons.mp h with eq | tail
    · subst x
      omega
    · have := ih tail
      omega

theorem doubled_all_le (E : List (List α)) (C : List α) {B R : Nat}
    (hc : C.Nodup) (hn : ∀ F ∈ E, F.Nodup) (hs : ∀ F ∈ E, F ⊆ C)
    (hB : ∀ u ∈ C, mass C (excess E u) ≤ B)
    (hR : mass C (fun u => mass C (excess E u)) ≤ R) :
    mass E (doubled E) ≤ (B+1)*R := by
  rw [mass_congr E (fun F hF => cost_rectangle E (hn F hF) hc (hs F hF))]
  rw [interchange3]
  calc
    _ ≤ mass C (fun u => mass C (fun v => (B+1)*excess E u v)) := by
      apply mass_mono
      intro u hu
      apply mass_mono
      intro v hv
      rw [weighted_occurrences]
      by_cases h : u = v
      · simp [h,Clique.pairExcess]
      · have hb := Nat.le_trans (term_le_sum hv (excess E u)) (hB u hu)
        have hcap : E.countP (fun F => decide (u ∈ F ∧ v ∈ F)) ≤ B+1 := by
          simp only [Clique.pairExcess,ite_eq_left h,Clique.codeg] at hb
          omega
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ hcap
    _ = (B+1)*mass C (fun u => mass C (excess E u)) := by
      simp only [mass_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ hR

private theorem exists_minimum {xs : List β} (hn : xs ≠ []) (f : β → Nat) :
    ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs
      exact ⟨x,by simp,by simp⟩
    · obtain ⟨v,hv,hm⟩ := ih he
      by_cases h : f x ≤ f v
      · refine ⟨x,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans h (hm y hy)
      · refine ⟨v,by simp [hv],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hm _ hy

theorem pair_source (E : List (List α)) (C : List α) {j B R : Nat}
    (hC : C.Nodup) (hn : ∀ F ∈ E, F.Nodup) (hs : ∀ F ∈ E, F ⊆ C)
    (hB : ∀ u ∈ C, mass C (excess E u) ≤ B)
    (hR : mass C (fun u => mass C (excess E u)) ≤ R)
    (hc : 0 < E.countP (fun e => decide (e.length = j))) :
    ∃ F ∈ E, F.length = j ∧
      doubled E F ≤ 2*min (j*B/2) ((B+1)*R/(2*E.countP (fun e => decide (e.length = j)))) := by
  let row := E.filter (fun e => decide (e.length = j))
  have hr : row.length = E.countP (fun e => decide (e.length = j)) :=
    List.countP_eq_length_filter.symm
  have hrp : 0 < row.length := by omega
  have hrne : row ≠ [] := by intro h; simp [h] at hrp
  obtain ⟨F,hF,hmin⟩ := exists_minimum hrne (doubled E)
  obtain ⟨hFE,hj⟩ := List.mem_filter.mp hF
  have hlen : F.length = j := by simpa using hj
  obtain ⟨p,hp⟩ := doubled_even E F
  refine ⟨F,hFE,hlen,?_⟩
  have localBound : doubled E F ≤ B*F.length := by
    rw [← mass_const]
    apply mass_mono
    intro u hu
    exact Nat.le_trans (restrict_le (hn _ hFE) hC (hs _ hFE) _) (hB u (hs _ hFE hu))
  have allBound := doubled_all_le E C hC hn hs hB hR
  have leastBound : doubled E F * row.length ≤ mass row (doubled E) := by
    rw [← mass_const]
    exact mass_mono _ hmin
  have countBound : mass row (doubled E) ≤ mass E (doubled E) := by
    unfold row
    rw [mass_filter]
    apply mass_mono
    intro x _
    split <;> simp
  have total := Nat.le_trans leastBound (Nat.le_trans countBound allBound)
  rw [hp, hlen, Nat.mul_comm B] at localBound
  rw [hp,hr, Nat.mul_comm 2 p, Nat.mul_assoc] at total
  have havg := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hc)).mpr total
  rw [hp]
  exact Nat.mul_le_mul_left _ (Nat.le_min.mpr ⟨by omega,havg⟩)

theorem source_hits (E : List (List α)) (C : List α) {j D B R : Nat}
    (hC : C.Nodup) (hn : ∀ F ∈ E, F.Nodup) (hsub : ∀ F ∈ E, F ⊆ C)
    (hD : ∀ u ∈ C, E.countP (fun e => decide (u ∈ e)) = D)
    (hB : ∀ u ∈ C, mass C (Clique.pairExcess E u) ≤ B)
    (hR : mass C (fun u => mass C (Clique.pairExcess E u)) ≤ R)
    (hj : 0 < j) (hc : 0 < E.countP (fun e => decide (e.length = j))) :
    ∃ F ∈ E, F.length = j ∧
      max 1 (j*(D-1)+1-min (j*B/2) ((B+1)*R/(2*E.countP (fun e => decide (e.length = j))))) ≤
        E.countP (fun e => F.any (fun u => decide (u ∈ e))) := by
  obtain ⟨F,hF,hlen,hp⟩ := pair_source E C hC hn hsub hB hR hc
  refine ⟨F,hF,hlen,?_⟩
  have hit := source_hit_bound E F hF (hn F hF) (hlen ▸ hj)
    (fun u hu => hD u (hsub _ hF hu)) hp
  simpa only [hlen] using hit

end HypergraphTransversal.CliqueSource

