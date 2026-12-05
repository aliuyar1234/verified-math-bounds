import ShortestCycleCover.CleanCenters

namespace ShortestCycleCover.Cubic

/-- Count actual endpoint incidences, giving a loop two incidences. -/
def endpointUses [DecidableEq V] (links : List (V×V)) (v : V) :=
  nsum links (fun e => (decide (e.1=v)).toNat+(decide (e.2=v)).toNat)

def outerUsers [DecidableEq V] (ps : List P) (ports : P → List V) (v : V) :=
  ps.filter (fun p => decide (v ∈ ports p))

def spoiledBuckets [DecidableEq V] (ps : List P) (ports : P → List V)
    (between : List (P×P)) (outer : List (V×V)) : List (List P) :=
  between.map (fun e => [e.1,e.2]) ++ outer.map (fun e => outerUsers ps ports e.1 ++ outerUsers ps ports e.2)

theorem clean_center_selection {P V : Type} [DecidableEq V] [DecidableEq P]
    (ps : List P) (nd : ps.Nodup) (ports : P → List V) (between : List (P×P)) (outer : List (V×V))
    (capacity : ∀ v, (outerUsers ps ports v).length+endpointUses outer v ≤ 3)
    (five : ∀ p ∈ ps, (∀ bin ∈ spoiledBuckets ps ports between outer, p ∉ bin) → (ports p).length=5) :
    ∃ ys : List P, ys.Sublist ps ∧
      (∀ p ∈ ys, ∀ bin ∈ spoiledBuckets ps ports between outer, p ∉ bin) ∧
      ys.Pairwise (fun a b => ∀ v ∈ ports a, v ∉ ports b) ∧
      ps.length ≤ 2*between.length+4*outer.length+11*ys.length := by
  let bins := spoiledBuckets ps ports between outer
  let bad := fun p => bins.any (fun bin => decide (p ∈ bin))
  let dirty := ps.filter bad
  let clean := ps.filter (fun p => !bad p)
  have no (p : P) (hp : p ∈ clean) : ∀ bin ∈ bins, p ∉ bin := by
    have h := (List.mem_filter.mp hp).2
    simpa [bad,List.any_eq_false] using h
  have good (p : P) (hp : p ∈ clean) : (ports p).length=5 := five p (List.mem_filter.mp hp).1 (no p hp)
  have cap (v : V) : (clean.filter (fun p => decide (v ∈ ports p))).length ≤ 3 := by
    have sub : (clean.filter (fun p => decide (v ∈ ports p))).Sublist (outerUsers ps ports v) :=
      List.filter_sublist.filter _
    have := sub.length_le; have := capacity v; omega
  obtain ⟨ys,inc,apart,size⟩ := incidence_centers clean (List.filter_sublist.nodup nd) ports good cap
  have spoiled := witness_count dirty (List.filter_sublist.nodup nd) bins (by
    intro p hp; have h := (List.mem_filter.mp hp).2
    simpa [bad,List.any_eq_true] using h)
  have cost : nsum bins List.length ≤ 2*between.length+4*outer.length := by
    have one (e : V×V) (he : e ∈ outer) :
        (outerUsers ps ports e.1 ++ outerUsers ps ports e.2).length ≤ 4 := by
      have l := nsum_member he (fun z : V×V => (decide (z.1=e.1)).toNat+(decide (z.2=e.1)).toNat)
      have r := nsum_member he (fun z : V×V => (decide (z.1=e.2)).toNat+(decide (z.2=e.2)).toNat)
      change _ ≤ endpointUses outer e.1 at l; change _ ≤ endpointUses outer e.2 at r
      simp only [decide_true,Bool.toNat_true,List.length_append] at *
      have := capacity e.1; have := capacity e.2; omega
    have bound := nsum_mono (g:=fun _ => 4) one
    rw [nsum_const] at bound
    have eq : nsum bins List.length=nsum between (fun _ => 2)+nsum outer (fun e =>
          (outerUsers ps ports e.1 ++ outerUsers ps ports e.2).length) := by
      simp [bins,spoiledBuckets,nsum,List.map_append,List.map_map,List.sum_append,Function.comp_def]
    rw [eq,nsum_const]; omega
  have part : dirty.length+clean.length=ps.length := by
    unfold dirty clean; simp only [← nsum_bool,← nsum_add]
    have eq (p : P) : (bad p).toNat+(!bad p).toNat=1 := by cases bad p <;> rfl
    simp [eq,nsum_const]
  exact ⟨ys,inc.trans List.filter_sublist,fun p hp => no p (inc.subset hp),apart,by omega⟩

end ShortestCycleCover.Cubic
