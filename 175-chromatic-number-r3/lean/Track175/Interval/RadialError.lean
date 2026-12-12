module

public import Track175.Interval.RadialStep
public import Track175.Interval.TrigError
public import Track175.Interval.Terminal

@[expose] public section

noncomputable section
namespace Track175.Interval.Exact
open Real Bessel
set_option maxHeartbeats 800000

def approx (y l j : ℕ) : ℝ := entry y l j / (T:ℝ)
def arg (k j : ℕ) : ℝ := radius j * (k/2000:ℝ)

theorem approx_bound {k s c y l j : ℕ} (ht : shellCheck k s c y)
    (hl : l < rows k) (hj : j < m) : |approx y l j| ≤ 2 := by
  simp only [shellCheck,Bool.and_eq_true] at ht
  have he := entry_bound (packed ht.1.1.1.1.1) hl hj
  have hr : |(entry y l j:ℝ)| ≤ 2^64 := by exact_mod_cast he
  rw [approx,abs_div]
  norm_num [T]
  linarith

theorem initial_of_shell {k s c y j : ℕ} (ht : shellCheck k s c y) (hj : 2 ≤ j) (hu : j < m) :
    initial k s c y j := by
  simp only [shellCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht
  have hh := ht.1.1.1.2 (j-2) (by unfold m at hu; omega)
  rwa [Nat.sub_add_cancel hj] at hh

theorem real_initial {k s c y j : ℕ} (hk : k ≤ 27248) (ht : trigCheck k s c)
    (hy : shellCheck k s c y) (hj : 2 ≤ j) (hu : j < m) :
    |arg k j * approx y 0 j - sin (arg k j)| ≤ drift ∧
    |arg k j * approx y 1 j + cos (arg k j) - approx y 0 j| ≤ drift := by
  have hi := initial_of_shell hy hj hu
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at hi
  have he : |(k:ℝ)*radius j*(entry y 0 j*2^23) - 2000*(coord s (radius j):ℝ)| ≤ 2^49 ∧
      |(k:ℝ)*radius j*(entry y 1 j*2^23) -
      2000*((entry y 0 j:ℝ)*2^23 - coord c (radius j))| ≤ 2^49 := by
    simp only [entry,mul_zero,zero_add,mul_one,coord]
    exact_mod_cast hi.1
  obtain ⟨hs,hc⟩ := trig_error hk ht ((radius_bound hj hu).2.trans (by decide : 1500 ≤ 3000))
  rw [abs_le] at hs hc
  obtain ⟨ha,hb⟩ := he
  rw [abs_le] at ha hb
  norm_num [approx,T,arg,U,drift,abs_le] at hs hc ⊢
  constructor <;> constructor <;> linarith

theorem real_step {k s c y l j : ℕ} (hk : k ≤ 27248) (hy : shellCheck k s c y)
    (hj : 2 ≤ j) (hu : j < m) (hl : l+2 < rows k) :
    |arg k j * approx y (l+2) j + arg k j * approx y l j -
      (2*((l+1:ℕ):ℝ)+1)*approx y (l+1) j| ≤ drift := by
  have he : |(k:ℝ)*(radius j*(entry y l j:ℝ)+radius j*(entry y (l+2) j:ℝ)) -
      2000*(2*((↑(l+1:ℕ):ℝ)*entry y (l+1) j)+entry y (l+1) j)| ≤ 2^26 := by
    exact_mod_cast radial_step hk hy hj hu hl
  rw [abs_le] at he ⊢
  norm_num [arg,approx,T,drift]
  push_cast at he
  constructor <;> linarith

theorem real_last {k s c y j : ℕ} (hy : shellCheck k s c y) (hj : 2 ≤ j) (hu : j < m)
    (hx : arg k j < 135) : 256 ≤ rows k ∧ approx y 255 j = 0 := by
  have hr := (radius_bound hj hu).1
  have hm : k*radius j < 270000 := by
    unfold arg at hx
    exact_mod_cast (show (k:ℝ)*radius j < 270000 by linarith)
  have hk : k < 5625 := by nlinarith
  have hi := initial_of_shell hy hj hu
  simp only [initial,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hi
  have he := hi.2.resolve_left (not_le.mpr hm)
  exact ⟨by simp [rows,hk],by simp [approx,entry,mul_comm m 255,he]⟩

theorem bessel_error {k s c y l j : ℕ} (hp : 0 < k) (hk : k ≤ 27248)
    (ht : trigCheck k s c) (hy : shellCheck k s c y) (hj : 2 ≤ j) (hu : j < m)
    (hl : l ≤ 134) : |approx y l j - Bessel.j l (arg k j)| ≤ tol := by
  let x := arg k j
  let f := fun a => approx y a j - Bessel.j a x
  let g : ℕ → ℝ := fun a => if a = 0 then 0 else x*f (a-1)
  have hr : 3/125 ≤ x := by
    have hh : (48:ℝ) ≤ radius j := by exact_mod_cast (radius_bound hj hu).1
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hp
    unfold x arg
    nlinarith
  have hx : 0 < x := by linarith
  obtain ⟨ha,hb⟩ := real_initial hk ht hy hj hu
  change |x*_ - sin x| ≤ drift at ha
  change |x*_ + cos x - _| ≤ drift at hb
  have hz : ∀ a, g (a+1) = x*f a := fun a => by simp [g]
  suffices hh : Perturbation x (rows k) f g from hh.bound hl
  refine ⟨hr,by unfold rows; split <;> decide,?_,?_,hz,?_,?_⟩
  · simp only [f,j_zero,sinc_of_ne_zero hx.ne',mul_sub,mul_div_cancel₀ _ hx.ne']; exact ha
  · norm_num [g,drift]
  · intro a h
    have he := Bessel.recurrence a hx.ne'
    rw [z_succ (a+1)] at he
    cases a with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,zero_add,one_mul,z_zero] at he
      simp only [f,g,ite_true,Nat.cast_zero,mul_zero,zero_add,one_mul,add_zero]
      rw [abs_le] at hb ⊢
      constructor <;> linarith
    | succ a =>
      rw [hz]
      rw [z_succ] at he
      have hh := real_step hk hy hj hu h
      change |x*_ + x*_ - _| ≤ drift at hh
      unfold f
      rw [abs_le] at hh ⊢
      constructor <;> linarith
  · intro hx'
    obtain ⟨hn,he⟩ := real_last hy hj hu hx'
    exact ⟨hn,by simpa [f,he] using terminal hx hx'⟩

end Track175.Interval.Exact
