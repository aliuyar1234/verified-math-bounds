import Grothendieck.HarmonicTable

namespace Grothendieck.Harmonic

private theorem length_add (p q : List ℤ) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih => cases q <;> simp [add,ih,Nat.succ_max_succ]

private theorem length_product (p q : List ℤ) (hq : 0<q.length) (hp : 0<p.length) :
    (product p q).length = p.length+q.length-1 := by
  induction p with
  | nil => simp at hp
  | cons a p ih =>
    cases p with
    | nil => simp [product,length_add]; omega
    | cons b p =>
      have hh := ih (by simp)
      rw [product,length_add,List.length_map,List.length_cons,hh]
      simp only [List.length_cons]
      omega

theorem angularNumerator_length {p : List ℤ} (hp : p.length=33) : (angularNumerator p).length=97 := by
  have hr : 0<p.reverse.length := by simp [hp]
  have hpos : 0<p.length := by omega
  have h := length_product p p.reverse hr hpos
  simp only [List.length_reverse,hp] at h
  simp only [angularNumerator,length_add,List.length_append,List.length_replicate,List.length_map,hp]
  rw [length_product p (product p p.reverse) (by omega) hpos,hp,h]
  decide

private theorem eval_terms (p : List ℤ) (z : ℂ) :
    eval p z = ∑ i : Fin p.length, (p[i.val] : ℂ)*z^i.val := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    rw [eval,ih,Finset.mul_sum]
    change _ = ∑ i : Fin (p.length+1), (((a::p)[i.val] : ℤ) : ℂ)*z^i.val
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,List.getElem_cons_zero,pow_zero,mul_one,Fin.val_succ,List.getElem_cons_succ,pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Exact signed Fourier coefficient with the denominator used by the integer replay. -/
def fourierNumber (p : List ℤ) (negative : Bool) (j : ℕ) : ℚ :=
  let v : ℤ := (angularNumerator p)[j]?.getD 0
  let c : ℤ := if negative then -((-1)^j*v) else v
  c/(2*(scale : ℚ)^3)

private theorem unit_zpow {z : ℂ} (hz : ‖z‖=1) (j : ℕ) :
    (star z)^48*z^j=z^((j:ℤ)-48) := by
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  have hu : z*star z=1 := by change z*(starRingEnd ℂ) z=_; simp [Complex.mul_conj',hz]
  have he : star z=z⁻¹ := by apply mul_left_cancel₀ hne; rw [hu,mul_inv_cancel₀ hne]
  rw [he,zpow_sub₀ hne,zpow_natCast]
  norm_num [div_eq_mul_inv,inv_pow,mul_comm]

theorem response_fourier {p : List ℤ} (hp : p.length=33) (neg : Bool) {z : ℂ} (hz : ‖z‖=1) :
    (if neg then -response p (-z) else response p z) =
    ∑ j : Fin (angularNumerator p).length, (fourierNumber p neg j.val : ℂ)*z^((j.val:ℤ)-48) := by
  have hnegpow (k : ℕ) : (-z)^k=(-1:ℂ)^k*z^k := by rw [← mul_pow,neg_one_mul]
  cases neg
  · rw [ite_eq_right (by decide),response_laurent hp hz,eval_terms,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp [fourierNumber,j.isLt,← unit_zpow hz]
    ring
  · rw [ite_eq_left (by decide),response_laurent hp (by simpa using hz : ‖-z‖=1),eval_terms,Finset.mul_sum,
      Finset.sum_div,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [fourierNumber,j.isLt,← unit_zpow hz,hnegpow,star_neg]
    ring

end Grothendieck.Harmonic
