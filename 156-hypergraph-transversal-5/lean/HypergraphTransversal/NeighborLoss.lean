import HypergraphTransversal.SelectedIncidences
import HypergraphTransversal.LiftData

namespace HypergraphTransversal

theorem loss_single_eq_codeg (H : Hypergraph n) (x v : Fin n) :
    loss H [x] v = H.edges.countP (fun e => decide (x ∈ e ∧ v ∈ e)) := by
  let contains := fun w : Fin n => fun e : List (Fin n) => decide (w ∈ e)
  have hc := H.edges.countP_eq_countP_filter_add (contains v) (contains x)
  have hboth : (H.edges.filter (contains x)).countP (contains v) =
      H.edges.countP (fun e => decide (x ∈ e ∧ v ∈ e)) := by
    rw [List.countP_filter]
    apply List.countP_congr
    simp [contains, and_comm]
  rw [hboth] at hc
  change H.edges.countP (contains v) - (residual H [x]).edges.countP (contains v) = _
  have he : (residual H [x]).edges = H.edges.filter (fun e => !(contains x e)) := by
    simp [residual, contains]
  rw [he]
  omega

theorem positive_loss_single (H : Hypergraph n) (x v : Fin n) :
    0 < loss H [x] v ↔ ∃ e ∈ H.edges, x ∈ e ∧ v ∈ e := by
  simp [loss_single_eq_codeg, List.countP_pos_iff]

def cheapSites (H : Hypergraph n) (D : Nat) (S : List (Fin n)) : Nat :=
  (List.finRange n).countP (fun v => decide (v ∉ S ∧ degree H v = D ∧ 0 < loss H S v))

theorem cheapSites_single_le_neighbors (H : Hypergraph n) (D : Nat) (x : Fin n) :
    cheapSites H D [x] ≤ neighborCount H x := by
  unfold cheapSites neighborCount
  rw [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro v _ hv
  obtain ⟨hne,_,hp⟩ := of_decide_eq_true hv
  exact share_eq_true.mpr ⟨fun h => hne (by simp [h]),(positive_loss_single H x v).mp hp⟩

theorem cheapSites_le_high_sub {H : Hypergraph n} {D : Nat} {S : List (Fin n)}
    (hs : S.Nodup) (hd : ∀ v ∈ S, degree H v = D) :
    cheapSites H D S ≤ (highList H D).length - S.length := by
  let V := List.finRange n
  let cheap := fun v : Fin n => decide (v ∉ S ∧ degree H v = D ∧ 0 < loss H S v)
  have hslen : mass V (fun v => if v ∈ S then 1 else 0) = S.length :=
    indicator_size (List.nodup_finRange _) hs (fun {_} _ => List.mem_finRange _)
  have hclen : mass V (fun v => if cheap v then 1 else 0) = cheapSites H D S :=
    mass_indicator _ _
  have hhigh : mass V (fun v => if degree H v == D then 1 else 0) = (highList H D).length := by
    rw [mass_indicator,List.countP_eq_length_filter]
    rfl
  have hp : S.length + cheapSites H D S ≤ (highList H D).length := by
    rw [← hslen, ← hclen, ← hhigh, ← mass_add]
    apply mass_mono
    intro v _
    by_cases h : v ∈ S
    · simp [h,hd v h,cheap]
    · by_cases h' : degree H v = D <;> simp [h,h',cheap]
      split <;> omega
  omega

theorem neighborCount_eq_loss_sites (H : Hypergraph n) (x : Fin n) :
    neighborCount H x = mass (List.finRange n)
      (fun v => if x ≠ v ∧ 0 < loss H [x] v then 1 else 0) := by
  unfold neighborCount
  rw [← List.countP_eq_length_filter, ← mass_indicator]
  apply mass_congr
  intro v _
  simp [share_eq_true, positive_loss_single]

theorem outsideLoss_single_decomposition (H : Hypergraph n) (x : Fin n) :
    mass (List.finRange n) (fun v => if x ≠ v then loss H [x] v - 1 else 0) +
      neighborCount H x = outsideLoss H [x] := by
  rw [neighborCount_eq_loss_sites, ← mass_add]
  apply mass_congr
  intro v _
  by_cases he : x = v
  · simp [he]
  · have hn := Ne.symm he
    by_cases hp : 0 < loss H [x] v <;> simp [he, hn, hp] <;> omega

theorem neighborCount_le_slots {H : Hypergraph n} {k} (hu : Uniform H k) (x : Fin n) :
    neighborCount H x ≤ degree H x * (k-1) := by
  have hc := outsideLoss_single_decomposition H x
  rw [outsideLoss_singleton hu] at hc
  omega

theorem global_repeats_eq {H : Hypergraph n} {k D : Nat} {x : Fin n}
    (hu : Uniform H k) (hx : degree H x = D) :
    mass (List.finRange n) (fun v => if x ≠ v then loss H [x] v - 1 else 0) =
      repeats H k D x := by
  have hc := outsideLoss_single_decomposition H x
  rw [outsideLoss_singleton hu, hx] at hc
  unfold repeats
  omega

end HypergraphTransversal
