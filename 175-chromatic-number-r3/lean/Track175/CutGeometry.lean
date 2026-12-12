module

public import Track175.Triangles
public import Track175.Density

@[expose] public section

/-! Explicit coordinates for the three rays of each four-point test.
The first two rays may be collinear. -/
noncomputable section
namespace Track175.Triangle
open Real
set_option maxHeartbeats 1400000

theorem two_vectors {R S T : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ S) (ht : T^2 ≤ R*S) :
    ∃ p q r : ℝ, p^2 = R ∧ q^2+r^2 = S ∧ p*q = T := by
  rcases hr.eq_or_lt with he|hp
  · rw [← he,zero_mul] at ht
    have hu : T = 0 := by nlinarith
    exact ⟨0,0,√S,by simp [he.symm,hu,sq_sqrt hs]⟩
  let p := √R
  have hp' : 0 < p := sqrt_pos.2 hp
  have hv : p^2 = R := sq_sqrt hr
  have ht' : 0 ≤ S - (T/p)^2 := by
    rw [sub_nonneg, div_pow, hv, div_le_iff₀ hp, mul_comm S]; exact ht
  exact ⟨p,T/p,√(S-(T/p)^2),hv,by rw [sq_sqrt ht']; ring,mul_div_cancel₀ _ hp'.ne'⟩

def vec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

theorem vec_sq (x y z : ℝ) : ‖vec x y z‖^2 = x^2+y^2+z^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec]

theorem sub_sq (x y z u v w : ℝ) :
    ‖vec x y z - vec u v w‖^2 = (x-u)^2+(y-v)^2+(z-w)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec]

theorem scaled_length {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {u : Space} (hu : ‖u‖^2 = 4*a^2*b^2) :
    ‖(2000*a)⁻¹ • u‖ = b/1000 := by
  have he : ‖u‖ = 2*a*b := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hu]; ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),he]
  field_simp
  ring

def Realized (q : Cut) : Prop :=
  ∃ u v w : Space, ‖u‖ = (q.a:ℝ)/1000 ∧ ‖v‖ = (q.b:ℝ)/1000 ∧ ‖w‖ = (q.c:ℝ)/1000 ∧
    ‖u-v‖ = (q.v:ℝ)/1000 ∧ ‖u-w‖ = (q.w:ℝ)/1000 ∧ ‖v-w‖ = (q.z:ℝ)/1000

theorem realize {d : Cut} (h : gram d) : Realized d := by
  let a := (d.a:ℝ)
  let b := (d.b:ℝ)
  let c := (d.c:ℝ)
  let v := (d.v:ℝ)
  let w := (d.w:ℝ)
  let z := (d.z:ℝ)
  let x := a^2+b^2-v^2
  let y := a^2+c^2-w^2
  let Z := b^2+c^2-z^2
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true h
  have ha : 0 < a := by
    have hi : 0 < (2:ℝ)*a^2 := by unfold a; exact_mod_cast h0
    have : 0 ≤ a := by unfold a; positivity
    nlinarith
  have hv : x^2 ≤ 2*a^2*(2*b^2) := by unfold x a b v; exact_mod_cast h1
  have hw : y^2 ≤ 2*a^2*(2*c^2) := by unfold y a c w; exact_mod_cast h2
  have hz : (2*a^2*Z-x*y)^2 ≤ (2*a^2*(2*b^2)-x^2)*(2*a^2*(2*c^2)-y^2) := by
    unfold Z x y a b c v w z; exact_mod_cast h3
  obtain ⟨p,q,r,hp,hq,hr⟩ := two_vectors (sub_nonneg.mpr hv) (sub_nonneg.mpr hw) hz
  let k := (2000*a)⁻¹
  refine ⟨k • vec (2*a^2) 0 0, k • vec x p 0, k • vec y q r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply scaled_length ha (by positivity); rw [vec_sq]; change _ = _ * a^2; ring
  · apply scaled_length ha (by positivity); rw [vec_sq,hp]; change _ = _ * b^2; ring
  · apply scaled_length ha (by positivity); rw [vec_sq,add_assoc,hq]; change _ = _ * c^2; ring
  · rw [← smul_sub]
    apply scaled_length ha (by positivity)
    rw [sub_sq,zero_sub,neg_sq,hp]
    change _ = _ * v^2
    unfold x; ring
  · rw [← smul_sub]
    apply scaled_length ha (by positivity)
    rw [sub_sq,zero_sub,zero_sub,neg_sq,neg_sq,add_assoc,hq]
    change _ = _ * w^2
    unfold y; ring
  · rw [← smul_sub]
    apply scaled_length ha (by positivity)
    rw [sub_sq,zero_sub,neg_sq]
    change _ = _ * z^2
    unfold Z at hr
    linarith only [hp,hq,hr]

end Track175.Triangle
