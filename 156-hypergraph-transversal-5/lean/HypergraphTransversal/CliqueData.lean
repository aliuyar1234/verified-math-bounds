import HypergraphTransversal.Counting

namespace HypergraphTransversal.Clique

variable {α : Type} [DecidableEq α]

def trace (C e : List α) := C.filter fun v => decide (v ∈ e)

def traces (H : Hypergraph n) (C : List (Fin n)) :=
  (H.edges.map (trace C)).filter fun f => !f.isEmpty

def codeg (E : List (List α)) (u v : α) := E.countP fun e => decide (u ∈ e ∧ v ∈ e)

def pairExcess (E : List (List α)) (u v : α) :=
  if u ≠ v then codeg E u v - 1 else 0

def reps (E : List (List α)) (C : List α) (u : α) := mass C (pairExcess E u)

def holes (k : Nat) (E : List (List α)) (u : α) :=
  mass E (fun e => if u ∈ e then k-e.length else 0)

@[simp] theorem mem_trace {C e : List α} {x : α} : x ∈ trace C e ↔ x ∈ C ∧ x ∈ e := by
  simp [trace]

theorem mem_traces {H : Hypergraph n} {C f : List (Fin n)} :
    f ∈ traces H C ↔ (∃ e ∈ H.edges, trace C e = f) ∧ f ≠ [] := by
  simp [traces]

theorem trace_properties {H : Hypergraph n} {C f : List (Fin n)} (hc : C.Nodup)
    (hf : f ∈ traces H C) : f.Nodup ∧ f ⊆ C ∧ f ≠ [] := by
  obtain ⟨⟨e,_,rfl⟩,hne⟩ := mem_traces.mp hf
  exact ⟨hc.filter _,fun {_} hx => (mem_trace.mp hx).1,hne⟩

theorem trace_size_le {H : Hypergraph n} {C f : List (Fin n)} (hu : Uniform H k)
    (hc : C.Nodup) (hf : f ∈ traces H C) : f.length ≤ k := by
  obtain ⟨⟨e,he,rfl⟩,_⟩ := mem_traces.mp hf
  rw [← hu _ he]
  exact List.Nodup.length_le_of_subset (hc.filter _) fun {_} hx => (mem_trace.mp hx).2

theorem mass_traces {H : Hypergraph n} (C : List (Fin n)) (g : List (Fin n) → Nat)
    (h0 : g [] = 0) : mass (traces H C) g = mass H.edges (fun e => g (trace C e)) := by
  unfold traces
  induction H.edges with
  | nil => simp
  | cons e E ih =>
    cases h : trace C e with
    | nil => simp [h,ih,h0]
    | cons a t => simp [h,ih]

theorem codeg_traces {H : Hypergraph n} {C : List (Fin n)} {u v : Fin n}
    (hu : u ∈ C) (hv : v ∈ C) : codeg (traces H C) u v = codeg H.edges u v := by
  unfold codeg
  rw [← mass_indicator, ← mass_indicator, mass_traces]
  · simp [hu,hv]
  · simp

theorem degree_traces {H : Hypergraph n} {C : List (Fin n)} {u : Fin n}
    (hu : u ∈ C) : (traces H C).countP (fun e => decide (u ∈ e)) = degree H u := by
  rw [← mass_indicator, mass_traces, degree_mass]
  · simp [hu]
  · simp

theorem mass_incidence (C : List α) (F : List (List α)) (g : List α → Nat)
    (hc : C.Nodup) (hf : ∀ f ∈ F, f.Nodup ∧ f ⊆ C) :
    mass C (fun v => mass F (fun f => if v ∈ f then g f else 0)) =
    mass F (fun f => f.length * g f) := by
  rw [mass_swap]
  apply mass_congr
  intro f h
  have heq : (fun v => if v ∈ f then g f else 0) =
      (fun v => g f * (if v ∈ f then 1 else 0)) := by
    funext v
    split <;> simp
  simp only [heq,mass_mul,indicator_size hc (hf f h).1 (hf f h).2,Nat.mul_comm]

end HypergraphTransversal.Clique

