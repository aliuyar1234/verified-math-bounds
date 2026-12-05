import AmbidextrousSofa.MovingPath
import AmbidextrousSofa.CutSpeed
import AmbidextrousSofa.Ray

namespace AmbidextrousSofa.Ordered
open Set Filter MeasureTheory
open scoped Topology

noncomputable def spanValue {N : ℕ} (T n b c : Fin (N+1) → ℝ)
    (F : ℝ → ℝ) (w : Span (Fin (N+1))) : ℝ :=
  armIntegral (T w.label) (n w.label) (b w.label) (c w.label) (F w.lo) (F w.hi)
    (clippedPeak (T w.label) (n w.label) (b w.label) (c w.label) (F w.lo) (F w.hi))

theorem active_eval {N : ℕ} (T n b c : Fin (N+1) → ℝ) {l r : ℝ} {p : Fin (N+2) → ℝ}
    (hp : p ∈ partitions N l r) (F : ℝ → ℝ) :
    ((activeSpans p).map (spanValue T n b c F)).sum = partitionValue T n b c (fun i => F (p i)) := by
  apply sum_activeSpans hp
  intro i w
  unfold spanValue
  dsimp only
  rw [clippedPeak,max_eq_left (min_le_left ..)]
  simp [armIntegral]

noncomputable def segmentDerivative {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ)
    (l r : ℝ) (w : Span (Fin (N+1))) : ℝ :=
  let q := clippedPeak (T w.label) (n w.label) (B w.label) (C w.label) l r
  (-(db w.label)*(q-w.lo)-dc w.label*(w.hi-q))

noncomputable def tangentSlope {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ)
    (l r : ℝ) (p : Fin (N+2) → ℝ) : ℝ :=
  D T n (fun i => B i+db i) (fun i => C i+dc i)-D T n B C-D T n db dc+
    ((activeSpans p).map (segmentDerivative T n B C db dc l r)).sum

theorem maximizing_local_plane {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (ok : ScheduleOK T n)
    {l r : ℝ} (hlr : l<r) {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (opt : partitionValue T n B C p=orderedIntegral T n B C l r) :
    ∀ᶠ h : ℝ in 𝓝 0, totalEnergy T n B C l r+h*tangentSlope T n B C db dc l r p ≤
      totalEnergy T n (fun i => B i+h*db i) (fun i => C i+h*dc i) l r := by
  let speed := cutSpeed p T n db dc
  obtain ⟨hL,hR⟩ := cutSpeed_fixed hp T n db dc
  have hc := cuts_eventually_feasible hp speed hL hR
  filter_upwards [hc] with h hgood
  let F := fun x => x+h*speed x
  let p' := fun i => F (p i)
  have hp' : p' ∈ partitions N l r := hgood.1
  let b := fun i => B i+h*db i
  let c := fun i => C i+h*dc i
  let qr := fun i => clippedPeak (T i) (n i) (B i) (C i) l r
  let q := fun i : Fin (N+1) => clippedPeak (T i) (n i) (b i) (c i)
    (p' i.rev.castSucc) (p' i.rev.succ)
  have qmem (i) : q i ∈ Icc l r := by
    have hh := clippedPeak_mem (t:=T i) (n:=n i) (b:=b i) (c:=c i) (hp'.2.2 (Fin.castSucc_le_succ i.rev))
    exact ⟨(hp'.1 ▸ hp'.2.2 (Fin.zero_le i.rev.castSucc)).trans hh.1,hh.2.trans (hp'.2.1 ▸ hp'.2.2 (Fin.le_last i.rev.succ))⟩
  let fixed := fun (w : Span (Fin (N+1))) => armIntegral (T w.label) (n w.label) (b w.label) (c w.label)
    w.lo w.hi (qr w.label)
  let moved := fun (w : Span (Fin (N+1))) => armIntegral (T w.label) (n w.label) (b w.label) (c w.label)
    (F w.lo) (F w.hi) (q w.label)
  have cut (u v) (hu : u ∈ activeSpans p) (hv : v ∈ activeSpans p) (he : u.hi=v.lo) :
      u.hi = freeCut (n u.label) (T v.label) (C u.label) (B v.label) ∧
        F u.hi=u.hi+(h*db v.label-h*dc u.label)/(n u.label+T v.label) := by
    refine ⟨(eq_div_iff (add_pos (ok.positiveRight _) (ok.positiveLeft _)).ne').mpr ?_,?_⟩
    · simpa only [mul_comm u.hi] using shared_cut_stationary T n B C ok hp opt hu hv he
    · dsimp [F,speed]
      rw [cutSpeed_at hp T n db dc hu hv he]
      ring
  have estimate : ((activeSpans p).map fixed).sum ≤
      D T n (fun i => h*db i) (fun i => h*dc i) + ((activeSpans p).map moved).sum := by
    obtain ⟨s,ss,he⟩ := List.exists_cons_of_ne_nil (activeSpans_nonempty hp hlr)
    have seq := activeSpans_adjacent hp
    have ord := activeSpans_order p
    rw [he] at seq ord ⊢
    exact moving_path_bound T n B C (fun i => h*db i) (fun i => h*dc i) ok l r F
      (by dsimp [F,speed];rw [hL];ring) (by dsimp [F,speed];rw [hR];ring)
      ss s seq ord q qmem (fun u v hu hv hh => cut u v (he ▸ hu) (he ▸ hv) hh)
  have hfixed : ((activeSpans p).map fixed).sum = partitionValue T n B C p+
      h*((activeSpans p).map (segmentDerivative T n B C db dc l r)).sum := by
    have he : (activeSpans p).map fixed = (activeSpans p).map (fun w => spanValue T n B C id w+
        h*segmentDerivative T n B C db dc l r w) := by
      apply List.map_congr_left
      intro w hw
      obtain ⟨k,rfl,hk⟩ := mem_activeSpans.mp hw
      have hh := maximizing_peaks_global T n B C ok hp opt ((mem_segmentList p k).mpr hk)
      dsimp [fixed,qr,b,c,spanValue,segmentDerivative]
      rw [hh]
      exact arm_ray ..
    rw [he,list_sum_ray,active_eval T n B C hp id]
    rfl
  have hmoved : ((activeSpans p).map moved).sum = partitionValue T n b c p' := by
    rw [← active_eval T n b c hp F]
    congr 1
    apply List.map_congr_left
    intro w hw
    obtain ⟨k,rfl,_⟩ := mem_activeSpans.mp hw
    simp [spanValue,moved,q,p',Fin.rev_rev]
  have hi : partitionValue T n b c p' ≤ orderedIntegral T n b c l r :=
    le_csSup ((partitions_compact ..).image (partitionValue_continuous ..)).bddAbove ⟨p',hp',rfl⟩
  rw [hfixed,hmoved,opt] at estimate
  have hd := D_ray T n B C db dc h
  change D T n b c = _ at hd
  change D T n B C+orderedIntegral T n B C l r+
    h*((D T n (fun i => B i+db i) (fun i => C i+dc i)-D T n B C-D T n db dc)+_) ≤
    D T n b c+orderedIntegral T n b c l r
  linarith only [hi,estimate,hd]

end AmbidextrousSofa.Ordered
