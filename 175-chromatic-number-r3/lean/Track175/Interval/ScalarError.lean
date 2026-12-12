module

public import Track175.Interval.ScalarCode
public import Track175.Interval.TrigError

@[expose] public section

noncomputable section
namespace Track175.Interval.Exact
open Real Record ScalarBook
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem floor_error (a : ℤ) {d : ℕ} (hd : 0 < d) :
    |((a/d:ℤ):ℝ) - (a:ℝ)/d| ≤ 1 := by
  have hp : (0:ℤ) < d := by exact_mod_cast hd
  have hp' : (0:ℝ) < d := by exact_mod_cast hd
  have ha : ((a/d:ℤ):ℝ)*d ≤ a := by exact_mod_cast Int.ediv_mul_le a hp.ne'
  have hb : (a:ℝ) ≤ (((a/d:ℤ):ℝ)+1)*d := by
    exact_mod_cast (show a ≤ (a/d+1)*(d:ℤ) by
      linarith [Int.emod_lt_of_pos a hp,Int.emod_add_mul_ediv a (d:ℤ)])
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem scaled_value {q : Term} (hq : soundScalar q) {k : ℕ} (hk : 0 < k) :
    valueOf (k/2) q * (k*2^119:ℝ) =
    ((q.2:ℝ)*2000*2^33/distance q) * (U*sin (distance q*(k/2000:ℝ))) := by
  obtain ⟨a,c⟩ := q
  replace hq : 0 < distance (a,c) ∧ distance (a,c) ≤ 3000 := of_decide_eq_true hq
  cases a <;> simp only [distance] at hq <;> try omega
  rename_i d
  have hd := hq.1
  simp only [valueOf,Atom.eval,distance]
  rw [sinc_of_ne_zero (by positivity),show d*((k:ℝ)/2)/1000 = d*(k/2000:ℝ) by ring]
  norm_num [U]
  field_simp
  ring

theorem one_scalar {k s c : ℕ} (hp : 0 < k) (hk : k ≤ 27248) (ht : trigCheck k s c)
    {q : Term} (hq : soundScalar q) :
    |(weightedSin s q:ℝ) - valueOf (k/2) q * (k*2^119:ℝ)| ≤
      (mass q:ℝ)*96000+U := by
  have hh : 0 < distance q ∧ distance q ≤ 3000 := of_decide_eq_true hq
  have he := floor_error (q.2*2000*2^33) hh.1
  rw [← scaledCoef] at he
  push_cast at he
  have hm := mul_le_mul_of_nonneg_left (trig_error hk ht hh.2).1
    (abs_nonneg (scaledCoef q:ℝ))
  have hs : |(U:ℝ)*sin (distance q*(k/2000:ℝ))| ≤ U := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (U:ℝ))]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have hn := mul_le_mul he hs (abs_nonneg _) zero_le_one
  rw [← abs_mul] at hm hn
  rw [weightedSin,Int.cast_mul,scaled_value hq hp,mass,Int.cast_abs,abs_le]
  constructor <;> linarith only [abs_le.mp hm,abs_le.mp hn]

theorem many_scalar {k s c : ℕ} (hp : 0 < k) (hk : k ≤ 27248) (ht : trigCheck k s c)
    (qs : List Term) (h : qs.all soundScalar) :
    |(↑(addUp (weightedSin s) qs):ℝ) - addUp (valueOf (k/2)) qs * (k*2^119:ℝ)| ≤
      (↑(addUp mass qs):ℝ)*96000+qs.length*U := by
  induction qs with
  | nil => simp [addUp]
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    simp only [addUp,List.length_cons,Int.cast_add,Nat.cast_succ,add_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (one_scalar hp hk ht h.1) (ih h.2)).trans (by ring_nf; exact le_rfl))

theorem scalar_error {k s c : ℕ} (hp : 0 < k) (hk : k ≤ 27248) (ht : trigCheck k s c) :
    |(mid (scalarCode * sg s 3001) 3000:ℝ) -
      addUp (valueOf (k/2)) scalarSheet * (k*2^119:ℝ)| ≤ k*2^119 := by
  have hs := (trig_parts hk ht).1
  have hh : |(mid (scalarCode * sg s 3001) 3000:ℝ) - (scalarSum s:ℝ)| ≤ 1 := by
    exact_mod_cast scalar_digit hs
  have hm : (↑(addUp mass scalarSheet):ℝ) ≤ 2^77 := by exact_mod_cast scalar_mass
  have hv := many_scalar hp hk ht scalarSheet sound_all
  rw [scalar_length] at hv
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hp
  unfold scalarSum at hh
  norm_num [U,abs_le] at hh hv ⊢
  constructor <;> linarith only [hh,hv,h₁,hm]

end Track175.Interval.Exact
