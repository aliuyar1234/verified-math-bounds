module

public import Track175.Interval.Guard
public import Track175.Interval.Angle

@[expose] public section

namespace Track175.Interval.Exact
open Real Words
set_option maxHeartbeats 600000

def coord (s i : ℕ) := get s i (2*U)

theorem coord_bound {s i : ℕ} (h : small 3001 88 s) (hi : i ≤ 3000) :
    |coord s i| ≤ 2^87 := by
  have := small_le h (by decide) (show i < 3001 by omega)
  rw [coord,get,read_eq,U,abs_le]
  omega

theorem sg_slot {n y i : ℕ} (h : ∀ j < n, digit y j ≤ 2^88-1) (hi : i < n) :
    Slot i (sg y n) (coord y i) (2^91) := by
  have ht := natural_slot (i := i) (y := y) (m := 2^88-1)
    (fun _ hj => h _ (hj.trans hi))
  have hs := ht.sub ((unit_slot hi).mul (2*U))
  rw [mul_one] at hs
  rw [coord,get,read_eq,Nat.cast_mul,Nat.cast_ofNat]
  exact hs.weaken (by norm_num [U])

theorem sg_full {y i : ℕ} (h : small 3001 88 y) (hi : i < 3000) :
    Slot i (sg y 3001) (coord y i) (2^91) :=
  sg_slot (fun _ hj => small_le h (by decide) hj) (by omega)

theorem sg_drop {y i : ℕ} (h : small 3001 88 y) (hi : i < 3000) :
    Slot i (sg (y >>> 192) 3000) (coord y (i+1)) (2^91) := by
  have ht : ∀ j < 3000, digit (y >>> 192) j ≤ 2^88-1 := by
    intro j hj
    rw [show 192 = 192*1 by decide,digit_drop]
    exact small_le h (by decide) (by omega)
  have he := sg_slot ht hi
  rwa [coord,get,read_eq,show 192 = 192*1 by decide,digit_drop,add_comm 1,
    ← read_eq] at he

theorem step_bound {a : ℤ} {u : ℝ} (h : |(a:ℝ)-U*u| ≤ 2) (hu : |u| ≤ 1) :
    |a| ≤ 2^87 := by
  have ht := abs_add_le ((a:ℝ)-U*u) (U*u)
  rw [sub_add_cancel, abs_mul (U:ℝ), abs_of_nonneg (by positivity : 0 ≤ (U:ℝ))] at ht
  norm_num [U] at h ht
  exact_mod_cast (show |(a:ℝ)| ≤ 2^87 by linarith)

theorem trig_residual {a b : ℤ} {s c y i : ℕ}
    (hs : small 3001 88 s) (hc : small 3001 88 c) (hy : small 3001 88 y)
    (ha : |a| ≤ 2^87) (hb : |b| ≤ 2^87) (hi : i < 3000)
    (h : guard 3000 89 (unitWord 3000)
      (U * sg (y >>> 192) 3000 - (a*sg s 3001+b*sg c 3001))) :
    |(U:ℤ)*coord y (i+1) - (a*coord s i+b*coord c i)| ≤ 2^89 := by
  have ht := ((sg_drop hy hi).mul U).sub
    (((sg_full hs hi).mul a).add ((sg_full hc hi).mul b))
  apply guard_sound hi (Or.inr rfl) (fun _ hh => digit_unit hi hh) ht h
  · norm_num [U]
    linarith
  · refine (abs_sub _ _).trans (add_le_add (le_refl _) (abs_add_le _ _ ) |>.trans ?_)
    rw [abs_mul,abs_mul,abs_mul]
    have hm := mul_le_mul ha (coord_bound hs hi.le) (abs_nonneg _) (by positivity)
    have hn := mul_le_mul hb (coord_bound hc hi.le) (abs_nonneg _) (by positivity)
    have hz := coord_bound hy (show i+1 ≤ 3000 by omega)
    norm_num [U]
    linarith

theorem trig_parts {k s c : ℕ} (hk : k ≤ 27248) (ht : trigCheck k s c) :
    small 3001 88 s ∧ small 3001 88 c ∧ coord s 0 = 0 ∧ coord c 0 = U ∧
    ∀ i < 3000,
      |(U:ℤ)*coord s (i+1) - ((trigStep k).2*coord s i+(trigStep k).1*coord c i)| ≤ 2^89 ∧
      |(U:ℤ)*coord c (i+1) - ((trigStep k).2*coord c i-(trigStep k).1*coord s i)| ≤ 2^89 := by
  simp only [trigCheck,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨hs,hc⟩,hs0⟩,hc0⟩,gs⟩,gc⟩ := ht
  have ha := step_bound (step_error hk).1 (abs_sin_le_one _)
  have hb := step_bound (step_error hk).2 (abs_cos_le_one _)
  refine ⟨hs,hc,hs0,hc0,fun i hi => ⟨trig_residual hs hc hs hb ha hi gs,?_⟩⟩
  rw [sub_eq_add_neg ((trigStep k).2 * _), ← neg_mul] at gc ⊢
  exact trig_residual hc hs hc hb (by rw [abs_neg]; exact ha) hi gc

end Track175.Interval.Exact
