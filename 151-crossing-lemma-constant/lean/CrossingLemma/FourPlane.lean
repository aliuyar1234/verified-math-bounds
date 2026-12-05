import CrossingLemma.DrawingModel
namespace CrossingLemma

theorem size_le_dimension (n) (w : Mask n) : size n w ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => obtain ⟨b,w⟩ := w; have := ih w; cases b <;> simp [size] <;> omega

theorem full_support_unique (n) (v w : Mask n) (hv : size n v = n) (hw : size n w = n) : v = w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,v⟩ := v; obtain ⟨b,w⟩ := w
    have := size_le_dimension n v; have := size_le_dimension n w
    cases a <;> cases b <;> simp only [size,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] at hv hw <;>
      first | omega | exact congrArg (fun z => (true,z)) (ih v w (by omega) (by omega))

theorem small_order_edges (P : DrawingPresentation) (ys : List Nat) (nd : ys.Nodup)
    (sub : ∀ i ∈ ys, i ∈ P.edges) (small : P.dimension ≤ 2) : ys.length ≤ P.dimension := by
  cases ys with
  | nil => exact Nat.zero_le _
  | cons i rest =>
    have mi := sub i (by simp)
    have hdim := size_le_dimension P.dimension (P.endpoints i)
    rw [P.two i mi] at hdim
    have dim : P.dimension = 2 := by omega
    have empty : rest = [] := by
      cases rest with
      | nil => rfl
      | cons j js =>
        have mj := sub j (by simp)
        have eq := P.simple i mi j mj (full_support_unique _ _ _ ((P.two i mi).trans dim.symm) ((P.two j mj).trans dim.symm))
        have := (List.nodup_cons.mp nd).1; simp [eq] at this
    simp [empty,dim]

/-- Delete a high-degree vertex of the finite conflict graph at each step.
The remaining edge set may have fewer crossings than before the deletions. -/
theorem trim_crossing_edges (R : Nat → Nat → Bool) (loopless : ∀ i, R i i = false)
    (sym : ∀ i j, R i j = R j i) (k : Nat) (xs : List Nat) (nd : xs.Nodup) :
    ∃ ys : List Nat, ys.Nodup ∧ (∀ i ∈ ys, i ∈ xs) ∧ (∀ i ∈ ys, (ys.filter (R i)).length < k) ∧
      numberX R ys+(k : Q)*((xs.length : Q)-ys.length) ≤ numberX R xs := by
  generalize he : xs.length = len
  induction len using Nat.strongRecOn generalizing xs with
  | ind len ih =>
    cases h : xs.find? (fun i => decide (k ≤ xs.countP (R i))) with
    | none =>
      refine ⟨xs,nd,(fun i hi => hi),?_,?_⟩
      · intro i hi; have u := List.find?_eq_none.mp h i hi
        rw [← List.countP_eq_length_filter]; simp only [decide_eq_true_eq] at u; omega
      · grind
    | some e =>
      have mem := List.mem_of_find?_eq_some h
      have selected : decide (k ≤ xs.countP (R e)) = true := List.find?_some (p := fun i : Nat => decide (k ≤ xs.countP (R i))) h
      have degree := of_decide_eq_true selected
      let rest := xs.erase e
      have perm := List.perm_cons_erase mem
      have shorter : rest.length < len := by dsimp [rest]; rw [List.length_erase_of_mem mem]; have := List.length_pos_of_mem mem; omega
      obtain ⟨ys,dist,subset,low,cost⟩ := ih rest.length shorter rest (nd.erase _) rfl
      refine ⟨ys,dist,(fun i hi => List.mem_of_mem_erase (subset i hi)),low,?_⟩
      have eq := numberX_perm perm sym
      rw [numberX_cons] at eq
      have cnt := perm.countP_eq (R e)
      rw [List.countP_cons,loopless] at cnt
      have deg : (k : Q) ≤ rest.countP (R e) := Rat.natCast_le_natCast.mpr (by simpa [cnt,rest] using degree)
      have ln := perm.length_eq
      have lr : (xs.length : Q) = (rest.length : Q)+1 := by exact_mod_cast ln
      change numberX R xs = (rest.countP (R e) : Q)+numberX R rest at eq
      have lenCast : (len : Q) = (rest.length : Q)+1 := by rw [← he]; exact lr
      have step : numberX R ys+(k : Q)*((len : Q)-ys.length) =
          numberX R ys+(k : Q)*((rest.length : Q)-ys.length)+k := by rw [lenCast]; grind only
      rw [step,eq]; grind only

/-- External data only at orders at least three. The four-plane cap is the
published cap, and the sparse data are the BK auxiliary drawing and local geometry. -/
structure SparseGeometry {S} (F : DrawingSemantics S) where
  sparse : ∀ {n m X} (d : S n m X), 3 ≤ n →
    let P := F.presentation d
    ∀ ys : List Nat, ys.Nodup → (∀ e ∈ ys, e ∈ P.edges) → SparseDrawingInput n ys.length (numberX P.crosses ys)
  four : ∀ {n m X} (d : S n m X), 3 ≤ n →
    let P := F.presentation d
    ∀ ys : List Nat, ys.Nodup → (∀ e ∈ ys, e ∈ P.edges) →
      (∀ e ∈ ys, (ys.filter (P.crosses e)).length ≤ 4) → (ys.length : Q) ≤ 6*(n-2)

theorem sparse_input {S} (F : DrawingSemantics S) (G : SparseGeometry F)
    {n m X} (d : S n m X) : SparseTopology n m X := by
  let P := F.presentation d
  have em : (P.edges.length : Q) = m := F.edgeCount d
  have exactX : numberX P.crosses P.edges = X := F.crossingCount d
  by_cases large : 3 ≤ n
  · obtain ⟨ys,nd,sub,low,cost⟩ := trim_crossing_edges P.crosses P.loopless P.symmetric 5 P.edges P.distinct
    apply SparseTopology.deletion (ys.length : Q) (numberX P.crosses ys) (G.sparse d large ys nd sub)
      (G.four d large ys nd sub (fun i hi => Nat.le_of_lt_succ (low i hi)))
    rw [em,exactX] at cost; exact cost
  · have vn : (P.dimension : Q) = n := F.vertexCount d
    have small : P.dimension ≤ 2 := by
      by_cases h : 3 ≤ P.dimension
      · have rr : (3 : Q) ≤ P.dimension := by exact_mod_cast h
        grind
      · omega
    apply SparseTopology.small
    · have h : (0 : Q) ≤ numberX P.crosses P.edges := by unfold numberX; exact_mod_cast Nat.zero_le _
      rw [exactX] at h; exact h
    · have h := Rat.natCast_le_natCast.mpr (small_order_edges P P.edges P.distinct (fun _ h => h) small)
      rw [em,vn] at h; exact h
    · rw [← vn]; exact_mod_cast Nat.zero_le _

end CrossingLemma
