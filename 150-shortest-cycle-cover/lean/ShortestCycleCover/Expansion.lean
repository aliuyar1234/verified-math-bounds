import ShortestCycleCover.Subdivision

namespace ShortestCycleCover.Graph

/-- A split chooses half-edges, so the two ends of a loop can move separately. -/
structure Split (G : Graph) where
  vertex : G.Vertex
  moveTail : G.Mask
  moveHead : G.Mask
  tailAt : ∀ e, moveTail e=true → G.tail e=vertex
  headAt : ∀ e, moveHead e=true → G.head e=vertex

@[reducible] def Split.graph {G : Graph} (s : G.Split) : Graph where
  n := G.n+1
  m := G.m+1
  tail := Fin.lastCases s.vertex.castSucc (fun e => if s.moveTail e then Fin.last G.n else (G.tail e).castSucc)
  head := Fin.lastCases (Fin.last G.n) (fun e => if s.moveHead e then Fin.last G.n else (G.head e).castSucc)

def Split.moved {G : Graph} (s : G.Split) (f : G.Mask) : Nat :=
  nsum G.edges (fun e => if f e then (s.moveTail e).toNat+(s.moveHead e).toNat else 0)

def splitLabels {G : Graph} (s : G.Split) (f : G.Mask) (b : Bool) : s.graph.Mask := Fin.lastCases b f

theorem Split.cross_old {G : Graph} (s : G.Split) (S : s.graph.Vertex → Bool)
    (link : s.graph.cut S (Fin.last G.m)=false) (e : G.Edge) :
    s.graph.cut S e.castSucc=G.cut (fun v => S v.castSucc) e := by
  have eq : S s.vertex.castSucc=S (Fin.last G.n) := by
    simp only [cut,Fin.lastCases_last] at link
    cases a : S s.vertex.castSucc <;> cases b : S (Fin.last G.n) <;> simp_all
  unfold cut
  simp only [Fin.lastCases_castSucc]
  cases t : s.moveTail e <;> cases h : s.moveHead e <;> simp_all [s.tailAt,s.headAt]

theorem Split.crossing_old {G : Graph} (s : G.Split) (S : s.graph.Vertex → Bool)
    (link : s.graph.cut S (Fin.last G.m)=false) (f : G.Mask) (b : Bool) :
    s.graph.crossing (splitLabels s f b) S=G.crossing f (fun v => S v.castSucc) := by
  unfold crossing size
  simp only [← nsum_bool]
  change nsum (List.finRange (G.m+1)) _=_
  rw [nsum_last]
  simp only [splitLabels,Fin.lastCases_last,Fin.lastCases_castSucc,s.cross_old S link,link,Bool.and_false,
    Bool.toNat_false,Nat.add_zero]

theorem Split.new_degree {G : Graph} (s : G.Split) (g : s.graph.Mask) :
    s.graph.degree g (Fin.last G.n)=s.moved (fun e => g e.castSucc)+(g (Fin.last G.m)).toNat := by
  have ne (v : G.Vertex) : v.castSucc≠Fin.last G.n := by intro h; have := congrArg Fin.val h; change v.val=G.n at this; omega
  unfold degree
  change nsum (List.finRange (G.m+1)) _=_
  rw [nsum_last]
  have term (e : G.Edge) :
      (if g e.castSucc then (decide (s.graph.tail e.castSucc=Fin.last G.n)).toNat+
        (decide (s.graph.head e.castSucc=Fin.last G.n)).toNat else 0) =
      (if g e.castSucc then (s.moveTail e).toNat+(s.moveHead e).toNat else 0) := by
    cases t : s.moveTail e <;> cases h : s.moveHead e <;> simp [graph,t,h,ne]
  simp only [term,Fin.lastCases_last]
  change s.moved _ + (if g (Fin.last G.m) then (decide (s.vertex.castSucc=Fin.last G.n)).toNat+1 else 0)=_
  cases h : g (Fin.last G.m) <;> simp [ne]

theorem Split.even_witness {G : Graph} (s : G.Split) (f : G.Mask) (even : G.Even f) (odd : s.moved f%2=1) :
    ∃ t : s.graph.Mask, s.graph.Even t ∧ t (Fin.last G.m)=true := by
  let fresh := fun i : s.graph.Edge => decide (i=Fin.last G.m)
  obtain ⟨t,evenT,agree⟩ := s.graph.binary_lift fresh (splitLabels s f false) (by
    intro S closed
    have link := closed (Fin.last G.m) (by simp [fresh])
    rw [s.crossing_old S link]; exact G.even_balanced f even _)
  have old (e : G.Edge) : t e.castSucc=f e := by
    have ne : e.castSucc≠Fin.last G.m := by intro h; have := congrArg Fin.val h; change e.val=G.m at this; omega
    simpa [splitLabels] using agree e.castSucc (by simp [fresh,ne])
  have deg := s.new_degree t
  rw [funext old] at deg
  have p := (even_iff_degree ..).mp evenT (Fin.last G.n)
  refine ⟨t,evenT,?_⟩
  cases h : t (Fin.last G.m) <;> simp_all <;> omega

theorem Split.bridgeless {G : Graph} (s : G.Split) (br : G.Bridgeless)
    (f : G.Mask) (even : G.Even f) (odd : s.moved f%2=1) : s.graph.Bridgeless := by
  obtain ⟨t,evenT,hit⟩ := s.even_witness f even odd
  intro S one
  cases link : s.graph.cut S (Fin.last G.m) with
  | false =>
    have eq := s.crossing_old S link (fun _ => true) true
    have alltrue : splitLabels s (fun _ => true) true=fun _ => true :=
      funext (Fin.lastCases (by simp [splitLabels]) (fun e => by simp [splitLabels]))
    rw [alltrue] at eq
    simp only [crossing,Bool.true_and] at eq
    exact br _ (eq ▸ one)
  | true =>
    have single (xs : List (Fin (G.m+1))) (w : Fin (G.m+1)) (hw : xs=[w]) :
        (xs.filter t).length=(t w).toNat := by rw [hw]; cases h : t w <;> simp [h]
    let cross := s.graph.edges.filter (s.graph.cut S)
    have mem : Fin.last G.m ∈ cross := List.mem_filter.mpr ⟨List.mem_finRange _,link⟩
    have size : cross.length=1 := one
    have singleton : cross=[Fin.last G.m] := by
      cases h : cross with
      | nil => simp [h] at mem
      | cons a xs =>
        cases xs with
        | nil => have := List.mem_cons.mp (h ▸ mem); simp_all
        | cons b ys => simp [h] at size
    have selected : s.graph.crossing t S=1 := by
      unfold crossing Graph.size
      have rearrange : (s.graph.edges.filter fun e => t e && s.graph.cut S e)=cross.filter t := by
        unfold cross; rw [List.filter_filter]
      rw [rearrange,single cross _ singleton,hit]; rfl
    have parity := s.graph.even_balanced t evenT S
    omega

end ShortestCycleCover.Graph
