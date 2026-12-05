import AmbidextrousSofa.Supports

namespace AmbidextrousSofa
open Set

/-- The two outer walls and the open inner quadrant, in the coordinates
of a body scaled by the reciprocal of its horizontal width. -/
def UpwardPose (s : Set Plane) (c sn z : ℝ) : Prop :=
  ∃ A B : ℝ, ∀ p ∈ s,
    c*p.1-sn*p.2 ≤ A ∧ B ≤ sn*p.1+c*p.2 ∧
    (A-z ≤ c*p.1-sn*p.2 ∨ sn*p.1+c*p.2 ≤ B+z)

def flipX (p : Plane) : Plane := (1-p.1,p.2)
def flipY (z : ℝ) (p : Plane) : Plane := (p.1,z-p.2)

noncomputable def leftWall (s : Set Plane) (c sn : ℝ) : ℝ :=
  sInf ((fun p : Plane => sn*p.1+c*p.2) '' s)
noncomputable def rightWall (s : Set Plane) (c sn : ℝ) : ℝ :=
  sInf ((fun p : Plane => c*(1-p.1)+sn*p.2) '' s)

theorem normalized_walls {s : Set Plane} (hs : IsCompact s) (hn : s.Nonempty)
    {c sn z : ℝ} (hc : 0 < c) (hsn : 0 < sn) (pose : UpwardPose s c sn z)
    {p : Plane} (hp : p ∈ s) :
    max ((leftWall s c sn-sn*p.1)/c) ((rightWall s c sn-c*(1-p.1))/sn) ≤ p.2 ∧
    p.2 ≤ max ((leftWall s c sn+z-sn*p.1)/c) ((rightWall s c sn+z-c*(1-p.1))/sn) := by
  obtain ⟨A,B,h⟩ := pose
  let f := fun p : Plane => sn*p.1+c*p.2
  let g := fun p : Plane => c*(1-p.1)+sn*p.2
  have hf : IsCompact (f '' s) := hs.image (by dsimp [f]; fun_prop)
  have hg : IsCompact (g '' s) := hs.image (by dsimp [g]; fun_prop)
  have hL : leftWall s c sn ≤ f p := csInf_le hf.bddBelow ⟨p,hp,rfl⟩
  have hR : rightWall s c sn ≤ g p := csInf_le hg.bddBelow ⟨p,hp,rfl⟩
  have hlB : B ≤ leftWall s c sn := le_csInf (hn.image f) (by
    rintro _ ⟨q,hq,rfl⟩
    exact (h q hq).2.1)
  have hrA : c-A ≤ rightWall s c sn := le_csInf (hn.image g) (by
    rintro _ ⟨q,hq,rfl⟩
    dsimp [g]
    linarith [(h q hq).1])
  dsimp [f,g] at hL hR
  constructor
  · rw [max_le_iff, div_le_iff₀ hc, div_le_iff₀ hsn]
    exact ⟨by linarith, by linarith⟩
  · rcases (h p hp).2.2 with ha | hb
    · apply le_max_of_le_right
      apply (le_div_iff₀ hsn).mpr
      linarith
    · apply le_max_of_le_left
      apply (le_div_iff₀ hc).mpr
      linarith

theorem leftWall_eq_support {s : Set Plane} (hs : IsCompact s) (hn : s.Nonempty)
    {c sn : ℝ} (hc : 0 < c) : leftWall s c sn = c*support s (sn/c) := by
  let f := fun p : Plane => sn*p.1+c*p.2
  have hf : IsCompact (f '' s) := hs.image (by dsimp [f]; fun_prop)
  have form (p : Plane) : f p = c*(p.2+(sn/c)*p.1) := by dsimp [f]; field_simp; ring
  apply le_antisymm
  · obtain ⟨p,hp,he⟩ := support_attained hs hn (sn/c)
    rw [← he, ← form]
    exact csInf_le hf.bddBelow ⟨p,hp,rfl⟩
  · apply le_csInf (hn.image f)
    rintro _ ⟨p,hp,rfl⟩
    rw [form]
    exact mul_le_mul_of_nonneg_left (support_le hs _ hp) hc.le

theorem rightWall_eq_reflected (s : Set Plane) (c sn : ℝ) :
    rightWall s c sn = leftWall (flipX '' s) sn c := by
  unfold rightWall leftWall
  rw [Set.image_image]
  rfl

/-- The aperture is the crossing of the upper affine walls. -/
theorem upper_wall_hinge {c sn : ℝ} (hc : 0 < c) (hs : 0 < sn) (unit : c^2+sn^2=1)
    (P Q z x : ℝ) :
    max ((P+z-sn*x)/c) ((Q+z-c*(1-x))/sn) =
      (P+z-sn*x)/c + max 0 (x-(c^2+(sn-c)*z+sn*P-c*Q))/(sn*c) := by
  let f := (P+z-sn*x)/c
  let g := (Q+z-c*(1-x))/sn
  let a := c^2+(sn-c)*z+sn*P-c*Q
  have he : g-f = (x-a)/(sn*c) := by
    dsimp [g,f,a]
    field_simp
    nlinarith only [congrArg (fun w : ℝ => w*x) unit]
  change max f g = f+max 0 (x-a)/(sn*c)
  by_cases hx : x ≤ a
  · have h' : g ≤ f := sub_nonpos.mp (he.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) (mul_nonneg hs.le hc.le)))
    rw [max_eq_left h', max_eq_left (sub_nonpos.mpr hx)]
    simp
  · have h' : f ≤ g := sub_nonneg.mp (he.ge.trans' (div_nonneg (by linarith) (mul_nonneg hs.le hc.le)))
    rw [max_eq_right h', max_eq_right (by linarith : 0 ≤ x-a), ← he]
    ring

end AmbidextrousSofa
