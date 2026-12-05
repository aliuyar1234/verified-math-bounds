import MinimumOverlap.CutTotals

namespace MinimumOverlap.Certificate.Forms.CutPacking

def segment (g : ℕ → Stats) (start len : ℕ) := total ((List.range' start len).map g)

private theorem add_assoc_stats (a b c : Stats) : (a.add b).add c=a.add (b.add c) := by
  simp [Stats.add,add_assoc,Bool.and_assoc]

private theorem sum_append (s t : List Stats) : total (s++t) = (total s).add (total t) := by
  induction s with
  | nil => simp [total,Stats.add,Stats.zero]
  | cons a s ih => change a.add (total (s++t))=(a.add (total s)).add (total t); rw [ih,add_assoc_stats]

theorem join_segment {g : ℕ → Stats} {a l r : ℕ} {u v : Stats} (h : segment g a l=u)
    (k : segment g (a+l) r=v) : segment g a (l+r)=u.add v := by
  unfold segment at *; rw [← List.range'_append_1,List.map_append,sum_append,h,k]

private theorem ofFn_total (g : ℕ → Stats) (a len : ℕ) :
    total (List.ofFn (fun i : Fin len => g (a+i))) = segment g a len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
    rw [List.ofFn_succ]
    change (g (a+0)).add (total (List.ofFn (fun i : Fin len => g (a+(i.val+1)))))=
      (g a).add (segment g (a+1) len)
    rw [Nat.add_zero]
    apply congrArg (Stats.add (g a))
    calc
      _ = total (List.ofFn (fun i : Fin len => g ((a+1)+i))) := by
        apply congrArg total
        apply congrArg List.ofFn
        funext i
        exact congrArg g (by omega)
      _ = _ := ih (a+1)

def gridZeroTerm (m : Model) (C : Bool → ℕ → Stats) (b : Bool) (i : ℕ) : Stats :=
  (C b i).smul ((cellForm m.n i b).coeff 0)

theorem grid_segments (m : Model) (C : Bool → ℕ → Stats) (b : Bool) :
    gridOuter m 0 b C=segment (gridZeroTerm m C b) 0 (m.n+1) := by
  unfold gridOuter visit
  simp only [show 0<2 by decide,ite_true,List.map_ofFn]
  simpa only [Nat.zero_add,Function.comp_def,gridZeroTerm] using ofFn_total (gridZeroTerm m C b) 0 (m.n+1)

theorem zero_segments_checked (m : Model) (t : Tree) (C : Bool → ℕ → Stats) {u v s : Stats}
    (hu : segment (gridZeroTerm m C false) 0 (m.n+1)=u)
    (hv : segment (gridZeroTerm m C true) 0 (m.n+1)=v)
    (hs : t.endStats m.n 0=s) (test : Stats → Bool)
    (h : test (((u.add v).add (projectQuick (m.n+3) 0 (symForm (body m)))).add (s.smul (-1)))=true) :
    test (rowStats m t C 0)=true := by
  have E : rowStats m t C 0=((u.add v).add (projectQuick (m.n+3) 0 (symForm (body m)))).add (s.smul (-1)) := by
    unfold rowStats
    rw [grid_segments,grid_segments,hu,hv,phase_stats t m.n 0 (by decide)]
    rw [← hs]; rfl
  exact (congrArg test E).trans h

end MinimumOverlap.Certificate.Forms.CutPacking
