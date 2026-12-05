import AmbidextrousSofa.MirrorLoss
import AmbidextrousSofa.PhysicalPlane
import AmbidextrousSofa.TurnMeasurements
import AmbidextrousSofa.SixPlanes

namespace AmbidextrousSofa
open Set MeasureTheory Slices Schedule Ordered

set_option maxRecDepth 8192 in
theorem core_angles_used : ∀ (m e : Fin 8) (i : Fin 44), m.val≤1 → e.val≤1 →
    cut m ≤ retainedIndex i ∧ retainedIndex i ≤ (cut e).rev ∧ retainedIndex i ≤ (cut m).rev := by decide +kernel

noncomputable def corePose (s : Set Plane) (z : ℝ) (side : Bool) (i : Fin 44) :=
  PoseSupport.fromWalls (framed s z side) (co (retainedIndex i)) (si (retainedIndex i)) z

theorem corePose_valid {S s m e z} (b : CaseBody S s m e z) (hm : m.val≤1) (he : e.val≤1)
    (side : Bool) (p : PoseSupport) (hp : p ∈ List.ofFn (corePose s z side)) :
    p.valid (framed s z side) z := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  let k := retainedIndex i
  have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
  have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
  obtain ⟨h₁,h₂,h₃⟩ := core_angles_used m e i hm he
  have hu : angleUsed m e side k := by cases side <;> first | exact h₃ | exact ⟨h₁,h₂⟩
  let body := framed_body (finitePoseBody b.toFinitePoses) side
  exact PoseSupport.fromWalls_valid body.compact body.nonempty hc hs (pose_used b hu)

noncomputable def coreSlope (i : Fin 44) : ℝ := (si (retainedIndex i):ℝ)/co (retainedIndex i)
noncomputable def coreCot (i : Fin 44) : ℝ := (co (retainedIndex i):ℝ)/si (retainedIndex i)

theorem retainedIndex_rev (i : Fin 44) : retainedIndex i.rev=(retainedIndex i).rev := by
  apply Fin.ext
  simp [retainedIndex,Fin.rev]
  omega

theorem coreSlope_symmetry (i : Fin 44) : coreSlope i.rev=coreCot i ∧ coreCot i.rev=coreSlope i := by
  let k := retainedIndex i
  have h₁ := (table k).2.2.2.2
  have h₂ := (table k.rev).2.2.2.2
  rw [Fin.rev_rev] at h₂
  unfold coreSlope coreCot
  rw [retainedIndex_rev]
  change (si k.rev:ℝ)/co k.rev=(co k:ℝ)/si k ∧ (co k.rev:ℝ)/si k.rev=(si k:ℝ)/co k
  rw [h₁,← h₂]
  exact ⟨rfl,rfl⟩

noncomputable def orientedCore (s : Set Plane) (z : ℝ) (side reflected : Bool) (i : Fin 44) :=
  if reflected then mirrorPose (corePose s z side i.rev) else corePose s z side i

theorem oriented_slopes (s : Set Plane) (z : ℝ) (side reflect : Bool) (i : Fin 44) :
    (orientedCore s z side reflect i).leftSlope=coreSlope i ∧
    (orientedCore s z side reflect i).rightSlope=coreCot i := by
  cases reflect
  · exact ⟨rfl,rfl⟩
  · exact ⟨(coreSlope_symmetry i).2,(coreSlope_symmetry i).1⟩

theorem mirror_core (s : Set Plane) (z : ℝ) (side : Bool) :
    List.ofFn (orientedCore s z side true)=mirrorPoses (List.ofFn (corePose s z side)) := by
  apply List.ext_getElem
  · simp [mirrorPoses]
  · intro j hj hk
    simp [mirrorPoses,orientedCore,Fin.rev]

theorem selected_core {S s m e z T} (b : CaseBody S s m e z) (hm : m.val≤1) (he : e.val≤1)
    (large : T*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool,
      let ps := List.ofFn (orientedCore s z side reflected)
      2*turnEnergy (ps.map (restrictedPose ps)) ≤ z-T*z^2 ∧
      support (quarterGraph ps true) (coreSlope 0) ≤ support (quarterGraph ps false) (coreSlope 0) := by
  let ps := fun side => List.ofFn (corePose s z side)
  have hc := one_turn b.compact b.horizontal b.vertical (ps false) (ps true)
    (corePose_valid b hm he false) (corePose_valid b hm he true) large
  obtain ⟨side,hs⟩ : ∃ side,2*turnEnergy (ps side) ≤ z-T*z^2 := by
    rcases hc with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨qs,hq,hE,hδ⟩ := choose_reflection (ps side) (coreSlope 0)
  have H := restricted_energy qs
  rcases hq with rfl | rfl
  · refine ⟨side,false,?_,hδ⟩
    change 2*turnEnergy ((ps side).map (restrictedPose (ps side))) ≤ _
    linarith
  · refine ⟨side,true,?_,?_⟩
    · rw [mirror_core]
      linarith
    · rw [mirror_core]
      exact hδ

end AmbidextrousSofa
