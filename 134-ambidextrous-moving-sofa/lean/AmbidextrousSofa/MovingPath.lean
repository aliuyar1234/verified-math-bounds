import AmbidextrousSofa.OrderedPath
import AmbidextrousSofa.NodeGrid

namespace AmbidextrousSofa.Ordered
open Set

private theorem split_sum {α : Type*} (ls : List α) (f g : α → ℝ) :
    (ls.map (fun x => f x+g x)).sum = (ls.map f).sum+(ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons i ls ih => simp only [List.map_cons,List.sum_cons,ih]; ring

noncomputable def freeCut (ni tj ci bj : ℝ) := (ni-ci+bj)/(ni+tj)

private theorem freeCut_stationary {ni tj : ℝ} (ci bj : ℝ) (hp : 0 < ni+tj) :
    ni*(1-freeCut ni tj ci bj)-ci=tj*freeCut ni tj ci bj-bj := by
  unfold freeCut
  field_simp
  ring

/-- Telescoping the end-arm primitives on both partitions leaves precisely
the change of peak and switch energies in the compensation inequality. -/
theorem moving_path_bound {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (ok : ScheduleOK T n)
    (l r : ℝ) (F : ℝ → ℝ) (fl : F l=l) (fr : F r=r)
    (ss : List (Span (Fin (N+1)))) (s : Span (Fin (N+1)))
    (seq : adjacent r l (s::ss)) (ord : ((s::ss).map Span.label).Pairwise (fun i j => j < i))
    (qnew : Fin (N+1) → ℝ) (qmem : ∀ i, qnew i ∈ Icc l r)
    (cuts : ∀ u v, u ∈ s::ss → v ∈ s::ss → u.hi=v.lo →
      u.hi = freeCut (n u.label) (T v.label) (C u.label) (B v.label) ∧
      F u.hi = u.hi+(db v.label-dc u.label)/(n u.label+T v.label)) :
    let b := fun i => B i+db i
    let c := fun i => C i+dc i
    let qref := fun i => clippedPeak (T i) (n i) (B i) (C i) l r
    ((s::ss).map (fun v => armIntegral (T v.label) (n v.label) (b v.label) (c v.label)
      v.lo v.hi (qref v.label))).sum ≤ D T n db dc +
      ((s::ss).map (fun v => armIntegral (T v.label) (n v.label) (b v.label) (c v.label)
      (F v.lo) (F v.hi) (qnew v.label))).sum := by
  dsimp only
  let b := fun i => B i+db i
  let c := fun i => C i+dc i
  let qref := fun i => clippedPeak (T i) (n i) (B i) (C i) l r
  let old := fun i j => freeCut (n i) (T j) (C i) (B j)
  let new' := fun i j => old i j+(db j-dc i)/(n i+T j)
  let pres := fun i x => risePrimitive (T i) (b i) x
  let pfal := fun i x => fallPrimitive (n i) (c i) x
  let pk := fun i x => peakEnergy (T i) (n i) (b i) (c i) x
  let oldC := fun i j => cutEnergy (n i) (T j) (c i) (b j) (old i j)
  let newC := fun i j => cutEnergy (n i) (T j) (c i) (b j) (new' i j)
  let neg := fun i : Fin (N+1) => i.val
  let pos := fun i : Fin (N+1) => N+1+i.val
  let ns := nodeFn (fun k => -n k) T
  let v := nodeFn dc db
  have stationary (i j) (_ : pos j < pos i) :
      -ns (neg i)*(1-old i j)-C i = ns (pos j)*old i j - B j := by
    simpa [ns,pos,neg,nodeFn,old] using freeCut_stationary (C i) (B j)
      (add_pos (ok.positiveRight i) (ok.positiveLeft j))
  have hd : ((s::ss).map Span.label).Pairwise (fun i j => pos j < pos i) :=
    ord.imp (fun h => by dsimp [pos]; omega)
  have he := compensate_partition ns v (2*N+1) neg pos
    (fun i j => by dsimp [neg,pos]; omega) (fun i => by dsimp [pos]; omega)
    (node_strict ok) B C l r old stationary qnew qmem s.label (ss.map Span.label) hd
  dsimp only at he
  simp only [ns,v,pos,neg,nodeFn,nodeTag_neg,nodeTag_pos,Sum.elim_inr,Sum.elim_inl,neg_neg] at he
  have he' : (((s::ss).map Span.label).map (fun i => pk i (qref i))).sum +
      switchCosts oldC ((s::ss).map Span.label) ≤ D T n db dc +
      (((s::ss).map Span.label).map (fun i => pk i (qnew i))).sum +
      switchCosts newC ((s::ss).map Span.label) := by
    rw [D_eq_prefix]
    exact he
  have hold := boundary_sum pres pfal oldC s ss l r seq (by
    intro u v hu hv huv
    have hh := (cuts u v hu hv huv).1
    change u.hi=old u.label v.label at hh
    change pfal u.label (old u.label v.label)-pres v.label (old u.label v.label) = _
    rw [← hh,huv])
  have hnew := boundary_sum (fun i x => pres i (F x)) (fun i x => pfal i (F x)) newC s ss l r seq (by
    intro u v hu hv huv
    obtain ⟨h₁,h₂⟩ := cuts u v hu hv huv
    have hh : new' u.label v.label = F u.hi := by dsimp [new',old]; rw [h₂,← h₁]
    change pfal u.label (new' u.label v.label)-pres v.label (new' u.label v.label) = _
    rw [hh,huv])
  simp only [fl,fr] at hnew
  have expand (G : ℝ → ℝ) (q : Fin (N+1) → ℝ) :
      ((s::ss).map (fun w => armIntegral (T w.label) (n w.label) (b w.label) (c w.label)
        (G w.lo) (G w.hi) (q w.label))).sum =
      (((s::ss).map Span.label).map (fun j => pk j (q j))).sum +
        ((s::ss).map (fun w => pfal w.label (G w.hi)-pres w.label (G w.lo))).sum := by
    rw [List.map_map,← split_sum]
    congr 1
    apply List.map_congr_left
    intro w _
    rw [arm_decomposition]
    dsimp [pk,pfal,pres]
    ring
  change _ ≤ D T n db dc + _
  have ho := expand id qref
  simp only [id_eq] at ho
  have hn := expand F qnew
  change ((s::ss).map (fun w => armIntegral _ _ (b w.label) (c w.label) w.lo w.hi (qref w.label))).sum ≤ _
  rw [ho,hn,hold,hnew]
  linarith only [he']

end AmbidextrousSofa.Ordered
