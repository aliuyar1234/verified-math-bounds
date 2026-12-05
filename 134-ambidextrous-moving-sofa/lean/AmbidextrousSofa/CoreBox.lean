import AmbidextrousSofa.CoreConstants
import AmbidextrousSofa.LossDecomposition

namespace AmbidextrousSofa
open Set MeasureTheory Slices Ordered Schedule

theorem raw_core_offsets {S s m e z} (b : CaseBody S s m e z) (side reflect right : Bool) (i : Fin 44) :
    (orientedCore s z side reflect i).offsetOn right ∈ Icc 0 z := by
  let body := framed_body (finitePoseBody b.toFinitePoses) side
  have bound (j : Fin 44) (r : Bool) : (corePose s z side j).offsetOn r ∈ Icc 0 z := by
    let k := retainedIndex j
    have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
    have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
    obtain ⟨hl,hr⟩ := body.wall_bounds hc hs
    cases r
    · exact ⟨div_nonneg hl.1 hc.le,(div_le_iff₀ hc).mpr (by linarith only [hl.2])⟩
    · exact ⟨div_nonneg hr.1 hs.le,(div_le_iff₀ hs).mpr (by linarith only [hr.2])⟩
  cases reflect
  · exact bound i right
  · cases right
    · exact bound i.rev true
    · exact bound i.rev false

theorem core_support_range {S s m e z} (b : CaseBody S s m e z) (side reflect right : Bool)
    (t : ℝ) (ht : 0≤t) :
    support (quarterGraph (List.ofFn (orientedCore s z side reflect)) right) t ∈ Icc 0 z := by
  let ps := List.ofFn (orientedCore s z side reflect)
  let graph := quarterGraph ps right
  have hc := quarterGraph_compact ps right
  have hn := quarterGraph_nonempty ps right
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := support_attained hc hn t
  change quarterProfile ps right x+t*x=support graph t at he
  have hhi : quarterProfile ps right 0 ≤ z := by
    apply maximum_le_bound _ _ (by linarith [b.scale.1])
    intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    simpa using (raw_core_offsets b side reflect right j).2
  have hu := support_le hc t (mem_image_of_mem (fun x => (x,quarterProfile ps right x)) (show (0:ℝ) ∈ Icc 0 (1/4) by norm_num))
  change support graph t ≤ quarterProfile ps right 0+t*0 at hu
  change support graph t ∈ Icc 0 z
  rw [mul_zero,add_zero] at hu
  exact ⟨he ▸ add_nonneg (maximumLoss_nonneg ..) (mul_nonneg ht hx.1),hu.trans hhi⟩

theorem core_center_range {S s m e z} (b : CaseBody S s m e z) (hm : m.val≤1) (he : e.val≤1)
    (side reflect : Bool) {x : ℝ} (hx : x ∈ Icc 0 1) :
    let ps := List.ofFn (orientedCore s z side reflect)
    centerProfile (ps.map (restrictedPose ps)) x ∈ Icc 0 z := by
  let body := framed_body (finitePoseBody b.toFinitePoses) side
  let ps := List.ofFn (orientedCore s z side reflect)
  have raw (j : Fin 44) (x : ℝ) (hx : x ∈ Icc 0 1) : (corePose s z side j).innerLoss x ≤ z := by
    obtain ⟨p,hp,heq⟩ := body.proj.symm ▸ hx
    have hh := (corePose_valid b hm he side _ (List.mem_ofFn.mpr ⟨j,rfl⟩) _ hp).2.2
    rw [heq] at hh
    linarith only [hh,(body.box p hp).1]
  refine ⟨maximumLoss_nonneg ..,maximum_le_bound _ _ (by linarith [b.scale.1]) ?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q ∈ ps at hq
  have a := (raise_bounds ps false q hq).1
  have bnd := (raise_bounds ps true q hq).1
  change q.leftOffset ≤ raised ps false q at a
  change q.rightOffset ≤ raised ps true q at bnd
  have rel : (restrictedPose ps q).innerLoss x ≤ q.innerLoss x := by
    apply min_le_min <;> dsimp only [restrictedPose] <;> linarith
  apply rel.trans
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  cases reflect
  · exact raw i x hx
  · have hh := raw i.rev (1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    simpa [orientedCore,mirrorPose,PoseSupport.innerLoss,min_comm] using hh

theorem core_right_left_nonneg {S s m e z} (b : CaseBody S s m e z) (side reflect : Bool) (i : Fin 44) :
    let ps := List.ofFn (orientedCore s z side reflect)
    coreLeft ps i ∈ Icc 0 z ∧ coreRight ps i ∈ Icc 0 z := by
  let k := retainedIndex i
  have h := (table k)
  exact ⟨core_support_range b side reflect false _ (div_nonneg (by exact_mod_cast h.2.2.1.le) (by exact_mod_cast h.1.le)),
    core_support_range b side reflect true _ (div_nonneg (by exact_mod_cast h.1.le) (by exact_mod_cast h.2.2.1.le))⟩

end AmbidextrousSofa
