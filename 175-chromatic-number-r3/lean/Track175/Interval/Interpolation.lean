module

public import Track175.Interval.Rolle
public import Track175.Interval.Spectrum

@[expose] public section

/-! A scalar interpolation inequality for the complete witness. -/
noncomputable section
namespace Track175.Interval
open Real Polynomial Set Lagrange
set_option maxHeartbeats 850000
variable {n : ℕ}

def poly (v : Fin n → ℝ) (f : ℝ → ℝ) :=
  interpolate Finset.univ v (fun i => f (v i))

def debit (v : Fin n → ℝ) (d x : ℝ) :=
  d^n * |(nodal Finset.univ v).eval x| / (n.factorial:ℝ)

theorem wave_interpolation {v : Fin n → ℝ} (hv : Function.Injective v) (x b c d : ℝ)
    (hb : |b| ≤ d) :
    |cos (b*x+c) - (poly v (fun t => cos (b*t+c))).eval x| ≤ debit v d x := by
  classical
  let f := fun t => cos (b*t+c)
  let p := poly v f
  let q := nodal Finset.univ v
  have hp : p.degree < n := by
    simpa only [p,poly,Finset.card_univ,Fintype.card_fin] using
      degree_interpolate_lt (fun i => f (v i)) (hv.injOn (s := (Finset.univ : Finset (Fin n))))
  have he (i : Fin n) : p.eval (v i) = f (v i) :=
    eval_interpolate_at_node _ hv.injOn (Finset.mem_univ _)
  have hq : q.natDegree = n := by simp [q,natDegree_nodal]
  have hd : 0 ≤ d := (abs_nonneg _).trans hb
  change |f x - p.eval x| ≤ d^n * |q.eval x| / n.factorial
  by_cases hm : x ∈ Finset.univ.image v
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    rw [he,sub_self,abs_zero]
    positivity
  have hn : q.eval x ≠ 0 := eval_nodal_not_at_node fun i hi e =>
    hm (Finset.mem_image.mpr ⟨i,hi,e.symm⟩)
  let a := (f x - p.eval x)/q.eval x
  let P := p+C a*q
  have hs : P.natDegree ≤ n :=
    natDegree_add_le _ _ |>.trans (max_le (natDegree_le_of_degree_le hp.le)
      ((natDegree_C_mul_le _ _).trans hq.le))
  have hi : n < (insert x (Finset.univ.image v)).card := by
    rw [Finset.card_insert_of_notMem hm,Finset.card_image_iff.mpr hv.injOn,
      Finset.card_univ,Fintype.card_fin]
    omega
  have hP (t : ℝ) (ht : t ∈ insert x (Finset.univ.image v)) :
      P.eval t = 1 * cos (b*t+c) := by
    rw [one_mul,show P = p+C a*q from rfl,eval_add,eval_mul,eval_C]
    change _ = f t
    rcases Finset.mem_insert.mp ht with h|h
    · subst t
      rw [show a * q.eval x = _ from div_mul_cancel₀ _ hn]
      ring
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      rw [he,show q.eval (v i) = 0 from eval_nodal_at_node hi,mul_zero,add_zero]
  have h := match_cos n 1 b c P _ hs hi hP
  have hq' : q.coeff n = 1 := by
    rw [← hq]
    exact (nodal_monic (s := Finset.univ) (v := v)).leadingCoeff
  have he' : P.coeff n = a := by
    rw [show P = p + C a*q from rfl,coeff_add,coeff_eq_zero_of_degree_lt hp,
      coeff_C_mul,hq',mul_one,zero_add]
  rw [he',abs_one,one_mul] at h
  have hu := mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (abs_nonneg _) hb n))
    (abs_nonneg (q.eval x))
  rw [mul_right_comm,← abs_mul,show a * q.eval x = _ from div_mul_cancel₀ _ hn] at hu
  exact (le_div_iff₀ (by positivity)).mpr hu

theorem poly_eval (v : Fin n → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (poly v f).eval x = ∑ i, (Lagrange.basis Finset.univ v i).eval x * f (v i) := by
  simp only [poly,interpolate_apply,eval_finsetSum,eval_mul,eval_C,mul_comm (f _)]

theorem Band.interpolate {v : Fin n → ℝ} (hv : Function.Injective v) {f : ℝ → ℝ} {d m : ℝ}
    (hf : Band f d m) (hd : 0 ≤ d) (x : ℝ) :
    |f x - (poly v f).eval x| ≤ m * debit v d x := by
  let t : Fin (n+1) → ℝ := Fin.cons x v
  let w : Fin (n+1) → ℝ := Fin.cons 1
    (fun i => -(Lagrange.basis Finset.univ v i).eval x)
  have he (g : ℝ → ℝ) : ∑ i, w i * g (t i) = g x - (poly v g).eval x := by
    rw [Fin.sum_univ_succ,poly_eval]
    simp only [t,w,Fin.cons_zero,Fin.cons_succ,one_mul,neg_mul,Finset.sum_neg_distrib,
      sub_eq_add_neg]
  rw [← he f]
  apply hf _ w t _ (by unfold debit; positivity)
  intro b c hb
  rw [he (fun y => cos (b*y+c))]
  exact wave_interpolation hv _ _ _ _ hb

theorem interpolation {v : Fin n → ℝ} (hv : Function.Injective v) (x : ℝ) :
    |Record.witness x - (poly v Record.witness).eval x| ≤
      6000000000000000 * debit v 3 x := witness_band.interpolate hv (by norm_num) x

end Track175.Interval
