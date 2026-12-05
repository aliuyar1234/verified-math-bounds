import MinimumOverlap.BoundaryRows
import MinimumOverlap.PhaseGrid

namespace MinimumOverlap.Certificate.Forms.CutPacking

def Tree.endStats (t : Tree) (n i : ℕ) : Stats :=
  if i<2 then t.phaseStats n i else t.boundaryStats n i

def mixed (b i : ℕ) (s z : Stats) : Stats :=
  if b.testBit i then s.add z else Stats.zero

theorem join_end {l r : Tree} {n i : ℕ} (b : ℕ) {s z : Stats}
    (hl : l.endStats n i=s) (hr : r.endStats n i=z) :
    (Tree.node b l r).endStats n i=mixed b i s z := by
  by_cases h : i<2
  · simp only [Tree.endStats,h,ite_true] at hl hr ⊢
    simp [Tree.phaseStats,mixed,hl,hr]
  · simp only [Tree.endStats,h,ite_false] at hl hr ⊢
    simp [Tree.boundaryStats,mixed,hl,hr]

def givenRow (m : Model) (W : Bool → ℕ → Window) (C : Bool → ℕ → Stats) (i : ℕ) (s : Stats) : Stats :=
  let g b := if i=0 then zeroGrid m b W C else if i=1 then firstPhase m b C else gridOuter m i b C
  (((g false).add (g true)).add (projectQuick (m.n+3) i (symForm (body m)))).add (s.smul (-1))

theorem given_checked (m : Model) (t : Tree) (W : Bool → ℕ → Window) (C : Bool → ℕ → Stats)
    (i : ℕ) (hn : 0 < m.n)
    (hw : ∀ b k, k≤m.n → W b k=window m.n (lagAt m b k))
    (hc : ∀ b k, k≤m.n → C b k=gridInner m (m.n+3) k b) (hf : ∀ b k, (C b k).fits=true)
    {s : Stats} (hs : t.endStats m.n i=s) (test : Stats → Bool)
    (ok : test (givenRow m W C i s)=true) : test (rowStats m t C i)=true := by
  have E : rowStats m t C i=givenRow m W C i s := by
    rcases i with _|i
    · rw [zero_row m t W C hn hw hc]
      simp only [zeroRow,givenRow,ite_true,← hs,Tree.endStats,show 0<2 by decide]
    · rcases i with _|i
      · rw [phase_row m t C 1 (by decide) hn hf]
        simp [phaseRow,givenRow,← hs,Tree.endStats]
      · rw [boundary_row m t C (i+2) (by omega)]
        simp [boundaryRow,givenRow,← hs,Tree.endStats]
  exact (congrArg test E).trans ok

end MinimumOverlap.Certificate.Forms.CutPacking
