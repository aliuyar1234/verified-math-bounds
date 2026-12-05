import HypergraphTransversal.Defs

namespace HypergraphTransversal

def translates (n : Nat) [NeZero n] (base : List (Fin n)) : List (List (Fin n)) :=
  (List.finRange n).map fun i => base.map (fun v => i + v)

def z11 : Hypergraph 11 :=
  ⟨translates 11 [1,3,4,5,9], by decide⟩

def z13 : Hypergraph 13 :=
  ⟨translates 13 [1,3,4,9,10,12], by decide⟩

def ehy : Hypergraph 8 :=
  ⟨[[0,1,2,3,4],[0,1,2,5,6],[3,4,5,6,7]], by decide⟩

def sb : Hypergraph 9 :=
  ⟨[[0,1,2,3,4,5],[0,1,2,6,7,8],[3,4,5,6,7,8]], by decide⟩

theorem z11_balanced : Uniform z11 5 ∧ z11.edges.length = 11 := by unfold Uniform; decide
theorem z13_balanced : Uniform z13 6 ∧ z13.edges.length = 13 := by unfold Uniform; decide

theorem ehy_degrees : (List.finRange 8).map (degree ehy) = [2,2,2,2,2,2,2,1] := by decide
theorem sb_degrees : (List.finRange 9).map (degree sb) = List.replicate 9 2 := by decide

/-- Branch on a vertex of the first edge, and discard all edges it meets. -/
def noCover [DecidableEq α] : Nat → List (List α) → Bool
  | 0, E => !E.isEmpty
  | _+1, [] => false
  | b+1, e :: E => e.all fun x => noCover b (E.filter fun f => x ∉ f)

theorem noCover_sound [DecidableEq α] (b : Nat) (E : List (List α)) (T : List α)
    (test : noCover b E = true) (cover : ∀ e ∈ E, ∃ v ∈ T, v ∈ e) : b < T.length := by
  induction b generalizing T E with
  | zero =>
    cases E with
    | nil => simp [noCover] at test
    | cons e E =>
      obtain ⟨v,hv,_⟩ := cover e (by simp)
      cases T <;> simp_all
  | succ b ih =>
    cases E with
    | nil => simp [noCover] at test
    | cons e E =>
      obtain ⟨v,hv,hev⟩ := cover e (by simp)
      have branch := List.all_eq_true.mp test v hev
      have h := ih _ (T.erase v) branch (by
        intro f hf
        obtain ⟨hf,hn⟩ := List.mem_filter.mp hf
        obtain ⟨u,hu,hu'⟩ := cover f (by simp [hf])
        have huv : u ≠ v := by
          intro h
          subst u
          simp [hu'] at hn
        exact ⟨u,(List.mem_erase_of_ne huv).mpr hu,hu'⟩)
      rw [List.length_erase_of_mem hv] at h
      omega

theorem z11_tau : HasTau z11 4 := by
  refine ⟨⟨[0,1,2,3], by decide, ?_, rfl⟩, fun T => noCover_sound 3 z11.edges T (by decide +kernel)⟩
  unfold IsTransversal
  decide

theorem z13_tau : HasTau z13 4 := by
  refine ⟨⟨[0,1,2,4], by decide, ?_, rfl⟩, fun T => noCover_sound 3 z13.edges T (by decide +kernel)⟩
  unfold IsTransversal
  decide

theorem ehy_tau : HasTau ehy 2 := by
  refine ⟨⟨[0,3], by decide, ?_, rfl⟩, fun T => noCover_sound 1 ehy.edges T (by decide)⟩
  unfold IsTransversal
  decide

theorem sb_tau : HasTau sb 2 := by
  refine ⟨⟨[0,3], by decide, ?_, rfl⟩, fun T => noCover_sound 1 sb.edges T (by decide)⟩
  unfold IsTransversal
  decide

theorem ehy_weight : potential ehy (fun i => [0,1365,1755,2100,2366][i]?.getD 0) = 2 * 6825 := by decide
theorem sb_weight : potential sb (fun i => [0,45,56,64,72][i]?.getD 0) = 2 * 252 := by decide

end HypergraphTransversal

