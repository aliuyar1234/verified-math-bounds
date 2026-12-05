import AmbidextrousSofa.CoreSelection
import AmbidextrousSofa.CoreOuter

namespace AmbidextrousSofa
open Set MeasureTheory Ordered Slices Schedule

noncomputable def coreF (i : Fin 44) : ℝ := 1/(co (retainedIndex i):ℝ)-1
noncomputable def coreG (i : Fin 44) : ℝ := 1/(si (retainedIndex i):ℝ)-1
noncomputable def coreLeft (ps : List PoseSupport) (i : Fin 44) := support (quarterGraph ps false) (coreSlope i)
noncomputable def coreRight (ps : List PoseSupport) (i : Fin 44) := support (quarterGraph ps true) (coreCot i)

theorem core_ok : ScheduleOK coreSlope coreCot := by
  let w := referenceAt 0
  have ok := Reference.schedule (references_valid 0)
  have he (i) := congrArg (fun q : ℚ => (q:ℝ)) (retained_schedule 0 i).1
  have hn (i) := congrArg (fun q : ℚ => (q:ℝ)) (retained_schedule 0 i).2
  simp only [Frac.cast_rational,Rat.cast_div] at he hn
  have h₁ : (referenceAt 0).T=coreSlope := funext he
  have h₂ : (referenceAt 0).n=coreCot := funext hn
  rwa [h₁,h₂] at ok

theorem core_bridge_symmetry : coreCot (Fin.last 43)=coreSlope 0 := by
  have hh := (coreSlope_symmetry (0:Fin 44)).2
  exact hh

private theorem shifts (s : Set Plane) (z : ℝ) (side reflect : Bool) (i : Fin 44) :
    let p := orientedCore s z side reflect i
    p.innerLeft=p.leftOffset+z*coreF i ∧ p.innerRight=p.rightOffset+z*coreG i := by
  cases reflect
  · exact ⟨rfl,rfl⟩
  · let k := retainedIndex i
    have h₁ := (table k).2.2.2.2
    have h₂ := (table k.rev).2.2.2.2
    rw [Fin.rev_rev] at h₂
    dsimp [orientedCore,mirrorPose,corePose,PoseSupport.fromWalls,coreF,coreG]
    rw [retainedIndex_rev]
    change _+z*(1/(si k.rev:ℝ)-1)=_+z*(1/(co k:ℝ)-1) ∧ _+z*(1/(co k.rev:ℝ)-1)=_+z*(1/(si k:ℝ)-1)
    rw [h₁,← h₂]
    exact ⟨rfl,rfl⟩

theorem tents_valid (s : Set Plane) (z : ℝ) (side reflect : Bool) (i : Fin 44) (x : ℝ) :
    let ps := List.ofFn (orientedCore s z side reflect)
    tent (coreSlope i) (coreCot i) (coreLeft ps i+z*coreF i) (coreRight ps i+z*coreG i) x ≤
      centerProfile (ps.map (restrictedPose ps)) x := by
  let p := orientedCore s z side reflect i
  let ps := List.ofFn (orientedCore s z side reflect)
  obtain ⟨h₁,h₂⟩ := oriented_slopes s z side reflect i
  obtain ⟨h₃,h₄⟩ := shifts s z side reflect i
  change p.leftSlope=coreSlope i at h₁
  change p.rightSlope=coreCot i at h₂
  change p.innerLeft=p.leftOffset+z*coreF i at h₃
  change p.innerRight=p.rightOffset+z*coreG i at h₄
  have hp : p ∈ ps := List.mem_ofFn.mpr ⟨i,rfl⟩
  apply le_trans _ (term_le_maximum (ps.map (restrictedPose ps)) (fun w => w.innerLoss x) (List.mem_map_of_mem hp))
  have hl : raised ps false p=coreLeft ps i := by unfold raised coreLeft;rw [show p.slopeOn false=p.leftSlope from rfl,h₁]
  have hr : raised ps true p=coreRight ps i := by unfold raised coreRight;rw [show p.slopeOn true=p.rightSlope from rfl,h₂]
  dsimp only [tent,PoseSupport.innerLoss,restrictedPose]
  rw [h₁,h₂,h₃,h₄,hl,hr]
  apply min_le_min <;> linarith

theorem restricted_outer (ps : List PoseSupport) : outerIntegral (ps.map (restrictedPose ps))=outerIntegral ps := by
  unfold outerIntegral
  congr 1 <;> apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num) <;> intro x hx
  · exact restricted_profile ps false ⟨hx.1.le,hx.2.le⟩
  · exact restricted_profile ps true ⟨hx.1.le,hx.2.le⟩

noncomputable def coreTangent (k : Fin 6) (ps : List PoseSupport) (z : ℝ) :=
  (coefficientsAt k).constant.val+(∑ i, (((coefficientsAt k).left i).val*(coreLeft ps i+z*coreF i)+
    ((coefficientsAt k).right i).val*(coreRight ps i+z*coreG i)))

/-- The selected turn's energy bound implies each ordered area inequality. -/
theorem core_area_of_chosen {s : Set Plane} {z T : ℝ} (side reflected : Bool)
    (area : let ps := List.ofFn (orientedCore s z side reflected)
      2*turnEnergy (ps.map (restrictedPose ps)) ≤ z-T*z^2) (k : Fin 6) :
      let ps := List.ofFn (orientedCore s z side reflected)
      let used := ps.map (restrictedPose ps)
      2*coreTangent k ps z+2*outsideIntegral used (intervalAt k).1 (intervalAt k).2+
      2*J (coreSlope 0) (coreLeft ps 0) (coreRight ps (Fin.last 43))-2-z ≤
        V (2*D coreSlope coreCot coreF coreG-T) z (edgeGradient coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG) := by
  let ps := List.ofFn (orientedCore s z side reflected)
  let used := ps.map (restrictedPose ps)
  let l := ((intervalAt k).1:ℝ)
  let r := ((intervalAt k).2:ℝ)
  have interval : ∀ j : Fin 6,(intervalAt j).1 < (intervalAt j).2 := by decide +kernel
  have hlr : l≤r := by dsimp [l,r];exact_mod_cast (interval k).le
  apply area_from_profile coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG hlr
    (fun i => add_pos (core_ok.positiveLeft i) (core_ok.positiveRight i)) (centerProfile used)
    ((center_cont used).continuousOn.integrableOn_compact isCompact_Icc) z T (coreSlope 0)
    (outerIntegral ps) (outsideIntegral used l r) (coreTangent k ps z)
  · intro i x _
    exact tents_valid s z side reflected i x
  · exact outer_bound coreSlope coreCot core_ok core_bridge_symmetry ps
  · have hh := turn_decomposition_at used l r
    change 2*turnEnergy used ≤ z-T*z^2 at area
    rw [hh,show outerIntegral used=outerIntegral ps from restricted_outer ps] at area
    exact area
  · exact six_planes_support k _ _

/-- The measured loss of a sufficiently large physical sofa forces the ordered
area inequality for each of the six independently certified rational planes. -/
theorem physical_core_area_rows {S s m e z T} (b : CaseBody S s m e z)
    (hm : m.val≤1) (he : e.val≤1) (large : T*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool, ∀ k : Fin 6,
      let ps := List.ofFn (orientedCore s z side reflected)
      let used := ps.map (restrictedPose ps)
      2*coreTangent k ps z+2*outsideIntegral used (intervalAt k).1 (intervalAt k).2+
      2*J (coreSlope 0) (coreLeft ps 0) (coreRight ps (Fin.last 43))-2-z ≤
        V (2*D coreSlope coreCot coreF coreG-T) z (edgeGradient coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG) := by
  obtain ⟨side,reflected,area,_⟩ := selected_core b hm he large
  exact ⟨side,reflected,core_area_of_chosen side reflected area⟩

end AmbidextrousSofa
