import MinimumOverlap.LargeResidual

namespace MinimumOverlap.Certificate.Forms.CutPacking
open GramRows

def neutralTree : Tree := .leaf 1 (.clique 0 (.single 0 false) [])

private theorem neutral_valid (n : ℕ) : neutralTree.valid n=true := by
  simp [neutralTree,Tree.valid,Cut.form,scaleForm,pairs,symForm,mirror,shape,unitTerm,coord]

theorem no_cut_residual (m : Model) (empty : m.cuts=[]) (cached : Bool → ℕ → Stats)
    (hc : ∀ b i, i≤m.n → cached b i=gridInner m (m.n+3) i b)
    (cfg : Config) (dim : cfg.n=m.n+3) (rows : ℕ → Row) (w : ℕ)
    (ps : (toReal (matrix cfg (fun i => rows i))).PosSemidef) (hs : shape (body m) (m.n+3)=true)
    (cert : consecutive (fun i => packedMatch (rowStats m neutralTree cached i) (m.n+3) cfg.wa (rows i).entries (2*w)=true) cfg.n 0)
    (x : ℕ → ℝ) : 0 ≤ value m.remainder x := by
  let m' := {m with cuts := neutralTree.cuts}
  have T := large_residual m' neutralTree rfl (neutral_valid m.n) cached hc cfg dim rows w ps hs cert x
  have E : value m'.cutForm x = value m.cutForm x := by
    simp [m',Model.cutForm,empty,neutralTree,Tree.cuts,Cut.form,scaleForm,pairs,value]
  simp only [Model.remainder,value_append,scale_value,E] at T
  simpa only [Model.remainder,value_append,scale_value,m',Model.objective,Model.diagForm,Model.wrapForm,Model.traceForm,Model.offset] using T

end MinimumOverlap.Certificate.Forms.CutPacking
