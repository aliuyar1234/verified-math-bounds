import MinimumOverlap.PackedMatch

namespace MinimumOverlap.Certificate.Forms.CutPacking
open MinimumOverlap.Certificate.Dual
open GramRows

def body (m : Model) : Form := m.diagForm ++ m.wrapForm ++ m.traceForm ++
  [⟨m.square,hTerms m.n,hTerms m.n⟩,⟨-m.linear,unitTerm,hTerms m.n⟩,⟨1,sumZ m.n,m.balance⟩] ++ scaleForm (-1) m.offset

private theorem scaleEntry (w : ℤ) (p : Form) (a b : ℕ) : entry (scaleForm w p) a b = w*entry p a b := by
  simp [scaleForm,entry,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]

private theorem residual_entry (m : Model) (a b : ℕ) :
    entry m.remainder a b = entry m.objective a b + entry (body m) a b - entry m.cutForm a b := by
  simp only [Model.remainder,body,entry_append,scaleEntry]; ring

private theorem supported_append (p q : Form) (n : ℕ) : supported (p++q) n ↔ supported p n ∧ supported q n := by
  simp [supported,or_imp,forall_and]; tauto

private theorem supported_scale (p : Form) (w : ℤ) (n : ℕ) : supported (scaleForm w p) n ↔ supported p n := by
  simp [supported,scaleForm]

private theorem tree_shape (t : Tree) (n : ℕ) (h : t.valid n=true) :
    supported (t.cuts.map (Cut.form n)).flatten (n+3) := by
  induction t with
  | leaf b c =>
    simp only [Tree.valid,Bool.and_eq_true] at h
    simpa [Tree.cuts] using shape_sound (c.form n) (n+3) h.2
  | node b l r il ir =>
    simp only [Tree.valid,Bool.and_eq_true] at h
    simpa only [Tree.cuts,List.map_append,List.flatten_append,supported_append] using And.intro (il h.1.2) (ir h.2)

private theorem objective_fits (m : Model) : supported m.objective (m.n+3) := by
  have C (i : Fin (m.n+1)) (b : Bool) : (cellForm m.n i b).fits (m.n+3) := by
    intro p hp
    simp only [cellForm,List.mem_append] at hp
    rcases hp with h|h
    · unfold twiceCap at h; split_ifs at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;>
        (rcases h with rfl|rfl <;> simp)
    · simpa [coord] using (show p.1<m.n+3 by simp [coord] at h; subst p; dsimp; omega)
  intro t ht; obtain ⟨row,hr,ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨C i false,C k true⟩

private theorem residual_fits (m : Model) (t : Tree) (h : m.cuts=t.cuts) (hv : t.valid m.n=true)
    (hs : shape (body m) (m.n+3)=true) : supported m.remainder (m.n+3) := by
  have core := shape_sound _ _ hs
  have cut : supported m.cutForm (m.n+3) := by rw [Model.cutForm,h]; exact tree_shape t _ hv
  have obj := objective_fits m
  simp only [body,supported_append,supported_scale] at core
  simp only [Model.remainder,supported_append,supported_scale]
  exact ⟨⟨⟨⟨⟨⟨obj,core.1.1.1.1⟩,core.1.1.1.2⟩,core.1.1.2⟩,core.1.2⟩,cut⟩,core.2⟩

/-- Test the sparse coordinate before evaluating its source weight. -/
def projectQuick (dim a : ℕ) : Form → Stats
  | [] => Stats.zero
  | t::ts =>
    let c := t.left.coeff a
    if c=0 then projectQuick dim a ts else
    let w := t.weight*c
    if w=0 then projectQuick dim a ts else ((inspect dim t.right).smul w).add (projectQuick dim a ts)

private theorem quick_eq (dim a : ℕ) (p : Form) : projectQuick dim a p=projectStats dim a p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.left.coeff a=0
    · simp [projectQuick,projectStats,h,ih]
    · simp only [projectQuick,projectStats,h,ite_false,ih,Stats.smul]

def rowStats (m : Model) (t : Tree) (cached : Bool → ℕ → Stats) (i : ℕ) : Stats :=
  (((gridOuter m i false cached).add (gridOuter m i true cached)).add
    (projectQuick (m.n+3) i (symForm (body m)))).add ((t.stats m.n (m.n+3) i).smul (-1))

theorem row_denotes (m : Model) (t : Tree) (h : m.cuts=t.cuts) (hv : t.valid m.n=true)
    (cached : Bool → ℕ → Stats) (hc : ∀ b i, i≤m.n → cached b i=gridInner m (m.n+3) i b) (i : ℕ) :
    Denotes (m.n+3) (rowStats m t cached i) (fun j => entry m.remainder i j + entry m.remainder j i) := by
  have G := (((grid_outer m (m.n+3) i false cached hc).add (grid_outer m (m.n+3) i true cached hc)).add
    (project_denotes (m.n+3) i (body m))).add ((tree_denotes t m.n (m.n+3) i hv).smul (-1))
  unfold rowStats; rw [quick_eq]
  convert G using 1
  funext j
  simp only [residual_entry,Model.cutForm,h,Bool.false_eq_true,ite_true,ite_false]; ring

theorem large_residual (m : Model) (t : Tree) (h : m.cuts=t.cuts) (hv : t.valid m.n=true)
    (cached : Bool → ℕ → Stats) (hc : ∀ b i, i≤m.n → cached b i=gridInner m (m.n+3) i b)
    (cfg : Config) (dim : cfg.n=m.n+3) (rows : ℕ → Row) (w : ℕ)
    (ps : (toReal (matrix cfg (fun i => rows i))).PosSemidef) (hs : shape (body m) (m.n+3)=true)
    (cert : consecutive (fun i => packedMatch (rowStats m t cached i) (m.n+3) cfg.wa (rows i).entries (2*w)=true) cfg.n 0)
    (x : ℕ → ℝ) : 0 ≤ value m.remainder x := by
  apply nonneg_of_matrix m.remainder (matrix cfg (fun i => rows i)) w (by positivity) ps (dim ▸ residual_fits m t h hv hs) _ x
  have P (i j : Fin cfg.n) (ij : i≤j) : entry m.remainder i j + entry m.remainder j i =
      (w:ℤ)*(matrix cfg (fun i => rows i) i j + matrix cfg (fun i => rows i) j i) := by
    have chk := consecutive_sound _ cfg.n 0 cert i i.isLt
    simp only [Nat.zero_add] at chk
    have Q := packed_match_sound (row_denotes m t h hv cached hc i) chk (⟨j.val,dim ▸ j.isLt⟩ : Fin (m.n+3))
    have hn : i.val≤j.val := ij
    simp only [matrix,min_eq_left ij,max_eq_right hn,min_eq_right ij,max_eq_left hn]
    push_cast at Q; linarith only [Q]
  intro i j
  rcases le_total i j with ij|ji
  · exact P i j ij
  · simpa only [add_comm] using P j i ji

end MinimumOverlap.Certificate.Forms.CutPacking
