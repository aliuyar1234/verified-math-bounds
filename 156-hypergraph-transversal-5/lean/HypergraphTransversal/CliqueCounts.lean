import HypergraphTransversal.CliqueLocal
import HypergraphTransversal.CliqueAggregate
import HypergraphTransversal.CliqueProfile

namespace HypergraphTransversal.Clique

open Profiles

theorem trace_sizes {H : Hypergraph n} {C : List (Fin n)} (hu : Uniform H k) (hc : C.Nodup) :
    ∀ f ∈ traces H C, 0 < f.length ∧ f.length ≤ k := by
  intro f hf
  exact ⟨List.length_pos_iff.mpr (trace_properties hc hf).2.2,trace_size_le hu hc hf⟩

private theorem slot_identity {H : Hypergraph n} {C : List (Fin n)} (hu : Uniform H k)
    (hc : C.Nodup) (ht : C.length = t) (hd : ∀ u ∈ C, degree H u = D)
    (cl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < codeg H.edges u v) (u : Fin n) (hum : u ∈ C) :
    reps (traces H C) C u + holes k (traces H C) u = D*(k-1)+1-t := by
  have h := local_identity hu hc hum (hd _ hum) (cl _ hum)
  omega

theorem feasible {H : Hypergraph n} {C : List (Fin n)} (hu : Uniform H k)
    (hc : C.Nodup) (ht : C.length = t) (hd : ∀ u ∈ C, degree H u = D)
    (cl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < codeg H.edges u v) :
    Feasible k (D*(k-1)+1-t) (D*t) (t*(D*(k-1)+1-t)) (List.range' 1 k)
      (tprofile k (traces H C)) := by
  let E := traces H C
  have he : ∀ f ∈ E, f.Nodup ∧ f ⊆ C := fun _ h =>
    ⟨(trace_properties hc h).1,(trace_properties hc h).2.1⟩
  have hde : ∀ u ∈ C, E.countP (fun e => decide (u ∈ e)) = D :=
    fun u hum => (degree_traces hum).trans (hd u hum)
  have he' : ∀ f ∈ E, f ⊆ C ∧ f ≠ [] := fun _ h => (trace_properties hc h).2
  have hs := trace_sizes hu hc
  have hi := slot_identity hu hc ht hd cl
  refine ⟨tprofile_fst ..,?_,?_,?_⟩
  · change mass (tprofile k E) (fun q => q.1*q.2) = D*t
    rw [tprofile_mass (fun j => j) hs, sum_trace_lengths C E hc he hde,ht]
  · have h := repeat_slot_identity C E hc he hi
    change mass (tprofile k E) (fun q => (q.1*(k-q.1))*q.2) ≤ _
    rw [tprofile_mass (fun j => j*(k-j)) hs]
    simpa only [ht] using Nat.le_of_add_left_le (Nat.le_of_eq h)
  · intro j z hj hz
    obtain ⟨e,hm,rfl⟩ := tprofile_witness hj hz
    exact minimum_trace_size C E he' hi hm

theorem total_repeats_le {H : Hypergraph n} {C : List (Fin n)} (hu : Uniform H k)
    (hc : C.Nodup) (ht : C.length = t) (hd : ∀ u ∈ C, degree H u = D)
    (cl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < codeg H.edges u v)
    (low : ∀ u ∈ C, reps (traces H C) C u ≤ (D*(k-1)+1-t)/2) :
    mass C (reps (traces H C) C) ≤ repeatBound k D t (tprofile k (traces H C)) := by
  let E := traces H C
  let L := D*(k-1)+1-t
  let B := L/2
  let p := tprofile k E
  have he : ∀ f ∈ E, f.Nodup ∧ f ⊆ C := fun _ h =>
    ⟨(trace_properties hc h).1,(trace_properties hc h).2.1⟩
  have hs := trace_sizes hu hc
  have hi := slot_identity hu hc ht hd cl
  have ha := repeat_slot_identity C E hc he hi
  have hb := repeat_penalty C E hc he hi low (show B ≤ L from Nat.div_le_self ..)
  change mass C (reps E C) ≤ min (t*L-slots k p)
    (t*B - mass p (fun q => (q.1*q.2)*((k-q.1)+B-L)))
  apply Nat.le_min.mpr
  constructor
  · change mass C (reps E C) ≤ t*L - mass p (fun q => (q.1*(k-q.1))*q.2)
    rw [tprofile_mass (fun j => j*(k-j)) hs]
    change mass C (reps E C) + mass E (fun f => f.length*(k-f.length)) = C.length*L at ha
    rw [ht] at ha
    exact Nat.le_sub_of_add_le (Nat.le_of_eq ha)
  · change mass C (reps E C) ≤ t*B - mass p (fun q => (q.1*q.2)*((k-q.1)+B-L))
    rw [mass_congr p (g := fun q => (q.1*((k-q.1)+B-L))*q.2)
      (fun q _ => by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]),
      tprofile_mass (fun j => j*((k-j)+B-L)) hs]
    change mass C (reps E C) + mass E (fun f => f.length*((k-f.length)+B-L)) ≤ C.length*B at hb
    rw [ht] at hb
    exact Nat.le_sub_of_add_le hb

end HypergraphTransversal.Clique

