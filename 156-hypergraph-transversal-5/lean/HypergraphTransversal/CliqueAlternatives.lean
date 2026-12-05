import HypergraphTransversal.Profiles
import HypergraphTransversal.Counting
import HypergraphTransversal.GreedyPrefix
import HypergraphTransversal.Greedy

namespace HypergraphTransversal.Clique

open Profiles

def CoverWithin (C : List α) (E : List (List α)) (b : Nat) : Prop :=
  ∃ T : List α, T.Nodup ∧ T ⊆ C ∧ (∀ e ∈ E, ∃ v ∈ T, v ∈ e) ∧ T.length ≤ b

private theorem covers_min {C : List α} {E : List (List α)} {a b : Nat}
    (ha : CoverWithin C E a) (hb : CoverWithin C E b) : CoverWithin C E (min a b) := by
  by_cases h : a ≤ b
  · simpa [Nat.min_eq_left h] using ha
  · simpa [Nat.min_eq_right (by omega : b ≤ a)] using hb

private theorem greedy_start [DecidableEq α]
    (A : List Nat) (C : List α) (E : List (List α))
    (hC : C.Nodup) (he : ∀ e ∈ E, e.Nodup ∧ e ≠ [] ∧ e ⊆ C)
    (hA : A.Pairwise (· ≤ ·)) (perm : (E.map List.length).Perm A) :
    CoverWithin C E (greedy A C.length A.length) := by
  have hn : E.length = A.length := by simpa using perm.length_eq
  apply greedy_cover _ _ _ _ hC he (by omega)
  intro F hF
  simpa only [List.length_map] using prefix_sum_le hA perm (hF.map List.length)

private theorem greedy_after [DecidableEq α]
    (A : List Nat) (C : List α) (E : List (List α))
    (hC : C.Nodup) (he : ∀ e ∈ E, e.Nodup ∧ e ≠ [] ∧ e ⊆ C)
    (hA : A.Pairwise (· ≤ ·)) (perm : (E.map List.length).Perm A)
    (F : List α) (hF : F ∈ E) (hits : Nat)
    (paid : hits ≤ E.countP (fun e => F.any (fun x => decide (x ∈ e)))) :
    let rest := (A.erase F.length).take (A.length-hits)
    CoverWithin C E (F.length + greedy rest (C.length-F.length) rest.length) := by
  let miss := fun (e : List α) => !(F.any fun x => decide (x ∈ e))
  let rem := E.filter miss
  let V := C.filter fun x => decide (x ∉ F)
  let rest := (A.erase F.length).take (A.length-hits)
  have fdata := he _ hF
  have hn : E.length = A.length := by simpa using perm.length_eq
  have hpart := List.length_eq_countP_add_countP (fun e : List α => F.any (fun x => decide (x ∈ e))) (l := E)
  have part : E.length = E.countP (fun e => F.any (fun x => decide (x ∈ e))) + rem.length := by
    rw [hpart]
    congr 1
    rw [List.countP_eq_length_filter]
    dsimp [rem,miss]
    congr 2
    funext e
    cases F.any (fun x => decide (x ∈ e)) <;> decide
  have fmiss : F ∉ rem := by
    intro haf
    have hh := (List.mem_filter.mp haf).2
    have ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ fdata.2.1
    have hy : F.any (fun x => decide (x ∈ F)) = true := List.any_eq_true.mpr ⟨x,hx,by simpa using hx⟩
    simp [miss,hy] at hh
  have sub : rem.Sublist (E.erase F) := by
    have a : rem.Sublist E := List.filter_sublist
    simpa [List.erase_of_not_mem fmiss] using a.erase F
  have hl : rem.length ≤ (A.erase F.length).length := by
    have hm : F.length ∈ A := perm.mem_iff.mp (List.mem_map.mpr ⟨F,hF,rfl⟩)
    rw [List.length_erase_of_mem hm, ← hn]
    have h := sub.length_le
    rwa [List.length_erase_of_mem hF] at h
  have hsize : rem.length ≤ rest.length := by
    simp only [rest,List.length_take]
    omega
  have hV : V.length = C.length - F.length := by
    have partV := List.length_eq_countP_add_countP (fun v => decide (v ∈ F)) (l := C)
    have hmass := indicator_size hC fdata.1 fdata.2.2
    have hcount := mass_indicator C (fun v => decide (v ∈ F))
    have hi : C.countP (fun v => decide (v ∈ F)) = F.length := by simpa using hcount.symm.trans (by simpa using hmass)
    rw [hi] at partV
    have hh : C.length = F.length + V.length := by
      simpa [V,List.countP_eq_length_filter] using partV
    omega
  have hrem : ∀ e ∈ rem, e.Nodup ∧ e ≠ [] ∧ e ⊆ V := by
    intro e hh
    obtain ⟨he',hnm⟩ := List.mem_filter.mp hh
    have ed := he _ he'
    refine ⟨ed.1,ed.2.1,?_⟩
    intro v hv
    refine List.mem_filter.mpr ⟨ed.2.2 hv,?_⟩
    simp only [decide_eq_true_eq]
    intro h
    have ha : F.any (fun x => decide (x ∈ e)) = true := List.any_eq_true.mpr ⟨v,h,by simpa using hv⟩
    simp [miss,ha] at hnm
  have low : ∀ P : List (List α), P.Sublist rem → (rest.take P.length).sum ≤ (P.map List.length).sum := by
    intro P hP
    have hp := hP.length_le
    apply Profiles.prefix_after_source List.length miss hF _ hA perm hP (by omega)
    have hh := fun h => fmiss (List.mem_filter.mpr ⟨hF,h⟩)
    cases hm : miss F <;> simp_all
  obtain ⟨U,hu,hsub,hcov,hub⟩ := greedy_cover rest V rem rest.length (hC.filter _) hrem hsize low
  refine ⟨F ++ U, List.nodup_append.mpr ⟨fdata.1,hu,?_⟩, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    subst b
    have hh := (List.mem_filter.mp (hsub hb)).2
    simp [ha] at hh
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact fdata.2.2 hx
    · exact (List.mem_filter.mp (hsub hx)).1
  · intro e he'
    by_cases h : ∃ v ∈ F, v ∈ e
    · obtain ⟨v,hv,hev⟩ := h
      exact ⟨v,List.mem_append_left _ hv,hev⟩
    · have hh : e ∈ rem := List.mem_filter.mpr ⟨he',by simpa [miss] using h⟩
      obtain ⟨v,hv,hev⟩ := hcov e hh
      exact ⟨v,List.mem_append_right _ hv,hev⟩
  · rw [hV] at hub
    simpa only [List.length_append] using Nat.add_le_add_left hub F.length

theorem alternatives [DecidableEq α]
    (k D : Nat) (C : List α) (E : List (List α)) (p : Profile)
    (hC : C.Nodup) (he : ∀ e ∈ E, e.Nodup ∧ e ≠ [] ∧ e ⊆ C)
    (hA : (expand p).Pairwise (· ≤ ·)) (perm : (E.map List.length).Perm (expand p))
    (source : ∀ j z, (j,z) ∈ p → 0 < z →
      ∃ F ∈ E, F.length = j ∧
        max 1 (j*(D-1)+1-min (j*((D*(k-1)+1-C.length)/2)/2)
          ((((D*(k-1)+1-C.length)/2)+1)*repeatBound k D C.length p/(2*z))) ≤
          E.countP (fun e => F.any (fun x => decide (x ∈ e)))) :
    CoverWithin C E (coverCost k D C.length p) := by
  let A := expand p
  let B := (D*(k-1)+1-C.length)/2
  let R := repeatBound k D C.length p
  let step := fun (best : Nat) (q : Nat × Nat) =>
    if q.2 = 0 then best else
    let hits := max 1 (q.1*(D-1)+1-min (q.1*B/2) ((B+1)*R/(2*q.2)))
    let rest := (A.erase q.1).take (A.length-hits)
    min best (q.1 + greedy rest (C.length-q.1) rest.length)
  have next (q : Nat × Nat) (hq : q ∈ p) (b : Nat) (h : CoverWithin C E b) :
      CoverWithin C E (step b q) := by
    obtain ⟨j,z⟩ := q
    by_cases hz : z = 0
    · simpa [step,hz] using h
    obtain ⟨F,hF,rfl,paid⟩ := source _ _ hq (by omega)
    simp only [step,hz,ite_false]
    exact covers_min h (greedy_after _ _ _ hC he hA perm F hF _ paid)
  have fold (qs : Profile) (sub : qs ⊆ p) (b : Nat) (hb : CoverWithin C E b) :
      CoverWithin C E (qs.foldl step b) := by
    induction qs generalizing b with
    | nil => exact hb
    | cons q qs ih =>
      apply ih (fun {_} h => sub (List.mem_cons_of_mem _ h))
      exact next q (sub (by simp)) b hb
  exact fold p (fun {_} h => h) _ (greedy_start _ _ _ hC he hA perm)

end HypergraphTransversal.Clique

