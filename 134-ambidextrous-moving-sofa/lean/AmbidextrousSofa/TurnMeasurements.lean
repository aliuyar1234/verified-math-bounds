import AmbidextrousSofa.PhysicalCases

namespace AmbidextrousSofa
open Set MeasureTheory Slices Schedule

def framed (s : Set Plane) (z : ℝ) (reverse : Bool) := if reverse then flipY z '' s else s

theorem framed_body {s z} (b : SliceBody s z) (reverse : Bool) : SliceBody (framed s z reverse) z := by
  cases reverse
  · exact b
  · exact b.flip

noncomputable def axisSupport (s : Set Plane) (right : Bool) (t : ℝ) :=
  support (if right then flipX '' s else s) t

theorem axisBody {s z} (b : SliceBody s z) (right : Bool) : SliceBody (if right then flipX '' s else s) z := by
  cases right
  · exact b
  · exact b.flipX_body

theorem axis_support_rows {s z} (b : SliceBody s z) (right : Bool) {t u : ℝ} (ht : 0<t) (htu : t≤u) :
    axisSupport s right t ≤ axisSupport s right u ∧
    axisSupport s right u-axisSupport s right t ≤ u-t ∧ axisSupport s right u/u ≤ axisSupport s right t/t := by
  let a := axisBody b right
  have hx (p) (hp : p ∈ (if right then flipX '' s else s)) : p.1 ∈ Icc 0 1 :=
    a.proj ▸ mem_image_of_mem Prod.fst hp
  exact ⟨support_monotone a.compact a.nonempty (fun p hp => (hx p hp).1) htu,
    by simpa [axisSupport] using support_secant a.compact a.nonempty (fun p hp => (hx p hp).2) htu,
    support_ratio a.compact a.nonempty (fun p hp => (a.box p hp).1) ht htu⟩

theorem axis_support_triple {s z} (b : SliceBody s z) (right : Bool) {t u v : ℝ} (htu : t<u) (huv : u<v) :
    (v-u)*axisSupport s right t+(u-t)*axisSupport s right v ≤ (v-t)*axisSupport s right u :=
  support_three (axisBody b right).compact (axisBody b right).nonempty htu huv

theorem cross_body_support {s z} (b : SliceBody s z) (right : Bool) (t u : ℝ) :
    axisSupport s right t+axisSupport (flipY z '' s) right u ≤ z := by
  let a := axisBody b right
  obtain ⟨⟨x,y⟩,hp,hx⟩ := a.proj.symm ▸ (show (0:ℝ) ∈ Icc 0 1 by simp)
  change x=0 at hx
  subst x
  apply reflected_support_sum a.compact (axisBody b.flip right).compact hp
  cases right with
  | false => exact mem_image_of_mem (flipY z) hp
  | true =>
    obtain ⟨p,hp',he⟩ := hp
    refine ⟨flipY z p,mem_image_of_mem _ hp',?_⟩
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext h₁ (by change z-p.2=z-y;rw [show p.2=y from h₂])

theorem axes_eq_walls {s z} (b : SliceBody s z) {c sn : ℝ} (hc : 0<c) (hs : 0<sn) :
    axisSupport s false (sn/c)=leftWall s c sn/c ∧
    axisSupport s true (c/sn)=rightWall s c sn/sn := by
  rw [leftWall_eq_support b.compact b.nonempty hc,rightWall_eq_reflected,
    leftWall_eq_support b.flipX_body.compact b.flipX_body.nonempty hs]
  simp [axisSupport,hc.ne',hs.ne']

theorem mean_congr {f g : ℝ → ℝ} {l r : ℝ} (h : l≤r) (he : ∀ x ∈ Icc l r, f x=g x) :
    mean l r f=mean l r g := by
  unfold mean
  rw [intervalIntegral.integral_congr_Ioo_of_le h (fun x hx => he x ⟨hx.1.le,hx.2.le⟩)]

noncomputable def lossMean (s : Set Plane) (z l r : ℝ) (side : Bool) :=
  mean l r (if side then top s z else bottom s)

theorem frame_means {s z} (b : SliceBody s z) (side : Bool) {l r : ℝ} (h : l≤r)
    (hl : 0≤l) (hr : r≤1) :
    mean l r (bottom (framed s z side))=lossMean s z l r side ∧
    mean l r (top (framed s z side) z)=lossMean s z l r (!side) := by
  cases side with
  | false => exact ⟨rfl,rfl⟩
  | true => exact ⟨mean_congr h (fun x hx => (b.flip_extrema ⟨hl.trans hx.1,hx.2.trans hr⟩).1),
      mean_congr h (fun x hx => (b.flip_extrema ⟨hl.trans hx.1,hx.2.trans hr⟩).2)⟩

def angleUsed (m e : Fin 8) (side : Bool) (k : Fin 48) : Prop :=
  if side then cut m ≤ k ∧ k ≤ (cut e).rev else k ≤ (cut m).rev

theorem pose_used {S s m e z} (b : CaseBody S s m e z) {side : Bool} {k : Fin 48}
    (used : angleUsed m e side k) : UpwardPose (framed s z side) (co k) (si k) z := by
  cases side
  · exact b.first k used
  · exact b.second k used.1 used.2

end AmbidextrousSofa
