import HypergraphTransversal.CliqueData

namespace HypergraphTransversal.Clique

theorem trace_empty_iff (C e : List (Fin n)) :
    trace C e = [] ↔ C.any (fun x => x ∈ e) = false := by simp [trace]

theorem traces_length (H : Hypergraph n) (C : List (Fin n)) :
    (traces H C).length = H.edges.length - (residual H C).edges.length := by
  suffices h : (traces H C).length + (residual H C).edges.length = H.edges.length by omega
  change ((H.edges.map (trace C)).filter (fun f => !f.isEmpty)).length +
    (H.edges.filter (fun e => !(C.any (fun x => x ∈ e)))).length = H.edges.length
  induction H.edges with
  | nil => simp
  | cons e E ih =>
    cases h : C.any (fun x => x ∈ e) with
    | false =>
      have he := (trace_empty_iff C e).mpr h
      simpa only [List.map_cons, List.filter_cons, h,he,List.isEmpty_nil,Bool.not_true,
        Bool.not_false,Bool.false_eq_true, ite_false, ite_true,List.length_cons,Nat.add_succ] using
        congrArg Nat.succ ih
    | true =>
      have hn : trace C e ≠ [] := fun he => by
        have := (trace_empty_iff C e).mp he
        simp [h] at this
      have he : (trace C e).isEmpty = false := List.isEmpty_eq_false_iff.mpr hn
      simpa only [List.map_cons, List.filter_cons, h,he,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons,Nat.succ_add] using congrArg Nat.succ ih

end HypergraphTransversal.Clique
