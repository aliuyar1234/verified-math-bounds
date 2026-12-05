import HypergraphTransversal.Counting
import HypergraphTransversal.Profiles

namespace HypergraphTransversal.Clique

open Profiles

def tprofile (k : Nat) (F : List (List α)) : Profile :=
  (List.range' 1 k).map (fun j => (j, F.countP (fun e => e.length == j)))

theorem tprofile_fst (k : Nat) (F : List (List α)) :
    (tprofile k F).map Prod.fst = List.range' 1 k := by
  simp [tprofile, List.map_map, Function.comp_def]

theorem tprofile_count {F : List (List α)} (hj : (j,z) ∈ tprofile k F) :
    z = F.countP (fun e => e.length == j) := by
  obtain ⟨i,_,h⟩ := List.mem_map.mp hj
  cases h
  rfl

theorem tprofile_positive_iff {F : List (List α)} (hj : (j,z) ∈ tprofile k F) :
    0 < z ↔ ∃ e ∈ F, e.length = j := by
  rw [tprofile_count hj]
  simp

theorem tprofile_witness {F : List (List α)} (hj : (j,z) ∈ tprofile k F) (hz : 0 < z) :
    ∃ e ∈ F, e.length = j := (tprofile_positive_iff hj).mp hz

private theorem histogram_count (js : List Nat) (f : Nat → Nat) (i : Nat) :
    ((js.map (fun j => if j == i then f j else 0)).sum) = js.count i * f i := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [beq_iff_eq] at ih
    by_cases h : j = i
    · subst j
      simp [ih, Nat.add_mul, Nat.add_comm]
    · simp [h, ih]

theorem tprofile_expand_perm {F : List (List α)}
    (h : ∀ e ∈ F, 0 < e.length ∧ e.length ≤ k) :
    (expand (tprofile k F)).Perm (F.map List.length) := by
  apply List.perm_iff_count.mpr
  intro i
  simp only [expand, tprofile, List.count_flatMap, List.map_map, Function.comp_def,
    List.count_replicate]
  rw [histogram_count, (List.nodup_range' 1).count]
  by_cases hi : i ∈ List.range' 1 k
  · simp [hi, List.count_eq_countP, Function.comp_def]
  · have hn : i ∉ F.map List.length := by
      intro hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hpos,hle⟩ := h e he
      apply hi
      apply List.mem_range'_1.mpr
      omega
    simp [hi, List.count_eq_zero_of_not_mem hn]

theorem tprofile_expand_sorted (k : Nat) (F : List (List α)) :
    (expand (tprofile k F)).Pairwise (· ≤ ·) := by
  simp only [expand, tprofile, List.flatMap_map, List.pairwise_flatMap]
  constructor
  · intro j _
    simp
  · apply (List.pairwise_le_range' 1).imp
    intro i j hij x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact hij

theorem expand_mass (p : Profile) (g : Nat → Nat) :
    mass (expand p) g = mass p (fun q => g q.1*q.2) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    obtain ⟨j,z⟩ := q
    change mass (List.replicate z j ++ expand p) g = g j*z + mass p _
    change (List.map g (List.replicate z j ++ expand p)).sum = _
    rw [List.map_append, List.sum_append_nat, List.map_replicate, List.sum_replicate_nat]
    change z * g j + mass (expand p) g = _
    rw [ih, Nat.mul_comm z]

theorem tprofile_mass {F : List (List α)} (g : Nat → Nat)
    (h : ∀ e ∈ F, 0 < e.length ∧ e.length ≤ k) :
    mass (tprofile k F) (fun q => g q.1*q.2) = mass F (fun e => g e.length) := by
  rw [← expand_mass]
  simpa [mass, List.map_map, Function.comp_def] using ((tprofile_expand_perm h).map g).sum_nat

end HypergraphTransversal.Clique
