import ShortestCycleCover.IsolatedPentagons

namespace ShortestCycleCover.Graph

/-- Count a disjoint union of Boolean masks, point by point. -/
theorem disjoint_any (xs : List α) (nd : xs.Nodup) (f : α → Bool)
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, a≠b → f a=true → f b=false) :
    (xs.any f).toNat=nsum xs (fun x => (f x).toNat) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have rest := ih tail (fun p hp q hq => apart p (by simp [hp]) q (by simp [hq]))
    cases h : f a with
    | false => simpa [h] using rest
    | true =>
      have zero (x : _) (hx : x ∈ xs) : f x=false :=
        apart a (by simp) x (by simp [hx]) (fun eq => fresh (eq ▸ hx)) h
      have empty := nsum_zero xs (fun x => (f x).toNat) (fun x hx => by rw [zero x hx]; rfl)
      simp [h,empty]

def pentagonRegion (G : Graph) (ps : List G.Mask) : G.Vertex → Bool :=
  fun v => ps.any (fun P => G.verticesOf P v)

theorem pentagon_region_size {G : Graph} (c : G.Cubic) (ps : List G.Mask) (nd : ps.Nodup)
    (valid : ∀ P ∈ ps, G.IsolatedPentagon P) :
    (G.vertices.filter (G.pentagonRegion ps)).length=5*ps.length := by
  rw [← nsum_bool]
  have h (v : G.Vertex) : (G.pentagonRegion ps v).toNat=nsum ps (fun P => (G.verticesOf P v).toNat) :=
    disjoint_any ps nd _ (fun P hp Q hq ne => isolated_vertices c (valid P hp) (valid Q hq) ne v)
  simp only [h,nsum_swap G.vertices ps]
  have five (P : G.Mask) (hp : P ∈ ps) : nsum G.vertices (fun v => (G.verticesOf P v).toNat)=5 := by
    rw [nsum_bool,G.circuit_order P (valid P hp).1.1,(valid P hp).1.2]
  rw [nsum_congr ps five,nsum_const]

theorem pentagon_rims_inside {G : Graph} (ps : List G.Mask) (nd : ps.Nodup)
    (valid : ∀ P ∈ ps, G.IsolatedPentagon P) :
    5*ps.length ≤ G.internal (fun _ => true) (G.pentagonRegion ps) := by
  let region := G.pentagonRegion ps
  have count (e : G.Edge) : (ps.any (fun P => P e)).toNat=nsum ps (fun P => (P e).toNat) :=
    disjoint_any ps nd _ (fun P hp Q hq ne => (valid P hp).2 Q (valid Q hq).1 ne e)
  have incl (e : G.Edge) : (ps.any (fun P => P e)).toNat ≤ (region (G.tail e) && region (G.head e)).toNat := by
    cases b : ps.any (fun P => P e) with
    | false => exact Nat.zero_le _
    | true =>
      obtain ⟨P,hp,he⟩ := List.any_eq_true.mp b
      have hits := G.internal_edges P e he
      have ht : region (G.tail e)=true := List.any_eq_true.mpr ⟨P,hp,hits.1⟩
      have hh : region (G.head e)=true := List.any_eq_true.mpr ⟨P,hp,hits.2⟩
      simp [ht,hh]
  have h := nsum_mono (xs:=G.edges) (fun e _ => incl e)
  simp only [count,nsum_swap G.edges ps] at h
  have five (P : G.Mask) (hp : P ∈ ps) : nsum G.edges (fun e => (P e).toNat)=5 := by
    rw [nsum_bool]; exact (valid P hp).1.2
  rw [nsum_congr ps five,nsum_const,nsum_bool] at h
  simpa only [internal,size,Bool.true_and] using h

/-- The extra interior edges include chords if present. For chordless
    pentagons each extra interior edge joins two different pentagons. -/
theorem pentagon_double_count {G : Graph} (c : G.Cubic) (ps : List G.Mask) (nd : ps.Nodup)
    (valid : ∀ P ∈ ps, G.IsolatedPentagon P) :
    let A := G.pentagonRegion ps
    let a := G.internal (fun _ => true) A-5*ps.length
    let b := G.internal (fun _ => true) (fun v => !A v)
    20*ps.length+2*b=3*G.n+2*a := by
  let A := G.pentagonRegion ps
  have inside := pentagon_region_size c ps nd valid
  have extra := pentagon_rims_inside ps nd valid
  have left := cubic_cut c A
  have right := cubic_cut c (fun v => !A v)
  have split : (G.vertices.filter A).length+(G.vertices.filter (fun v => !A v)).length=G.n := by
    simp only [← nsum_bool,← nsum_add]
    have eq (v : G.Vertex) : (A v).toNat+(!A v).toNat=1 := by cases A v <;> rfl
    simp [eq,nsum_const,vertices]
  have cutEq : G.cut (fun v => !A v)=G.cut A := by
    funext e; change ((!A (G.tail e)) ^^ (!A (G.head e)))=(A (G.tail e) ^^ A (G.head e))
    cases A (G.tail e) <;> cases A (G.head e) <;> rfl
  rw [cutEq] at right
  change (G.vertices.filter A).length=_ at inside
  change _ ≤ G.internal _ A at extra
  change 20*ps.length+2*G.internal _ (fun v => !A v)=3*G.n+2*(G.internal _ A-5*ps.length)
  omega

end ShortestCycleCover.Graph
