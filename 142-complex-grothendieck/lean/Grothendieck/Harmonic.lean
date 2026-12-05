import Grothendieck.Cell

open MeasureTheory

namespace Grothendieck.Harmonic

/-- Coefficients in order of increasing exponent. -/
def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def product : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => add (q.map (a*·)) (0::product p q)

def l1 : List ℤ → ℕ
  | [] => 0
  | a::p => a.natAbs + l1 p

def eval : List ℤ → ℂ → ℂ
  | [], _ => 0
  | a::p, z => a + z*eval p z

private theorem eval_add (p q : List ℤ) (z : ℂ) :
    eval (add p q) z = eval p z + eval q z := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih => cases q <;> simp [add,eval,ih]; ring

private theorem eval_scale (a : ℤ) (q : List ℤ) (z : ℂ) :
    eval (q.map (a*·)) z = a*eval q z := by
  induction q with
  | nil => simp [eval]
  | cons b q ih => simp [eval,ih]; ring

theorem eval_product (p q : List ℤ) (z : ℂ) :
    eval (product p q) z = eval p z * eval q z := by
  induction p with
  | nil => simp [product,eval]
  | cons a p ih => simp [product,eval_add,eval_scale,eval,ih]; ring

private theorem eval_append (p q : List ℤ) (z : ℂ) :
    eval (p++q) z = eval p z + z^p.length*eval q z := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval,ih,pow_succ]; ring

private theorem eval_reverse (p : List ℤ) (z : ℂ) (hz : z*star z=1) :
    z * eval p.reverse z = z^p.length * star (eval p z) := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [List.reverse_cons,eval_append,List.length_reverse,eval, mul_zero,add_zero,
      List.length_cons,pow_succ,star_add,star_mul,star_intCast]
    calc
      _ = z * eval p.reverse z + z^p.length * z * a := by ring
      _ = z^p.length * star (eval p z) + z^p.length * z * a := by rw [ih]
      _ = _ := by linear_combination -(z^p.length * star (eval p z))* (hz)

private theorem norm_eval (p : List ℤ) {z : ℂ} (hz : ‖z‖=1) : ‖eval p z‖ ≤ (l1 p : ℝ) := by
  induction p with
  | nil => simp [eval,l1]
  | cons a p ih =>
    apply (norm_add_le _ _).trans
    simpa [eval,l1,norm_mul,hz,Complex.norm_intCast] using add_le_add_left ih (a.natAbs : ℝ)

def scale : ℕ := 65536

def bounded (p : List ℤ) : Bool :=
  decide (l1 p ≤ 2*scale) || decide (l1 (product p p.reverse) ≤ 4*scale^2)

noncomputable def response (p : List ℤ) (z : ℂ) : ℂ :=
  let v := (star z)^16 * eval p z / scale
  v * (3 - v*star v)/2

theorem response_norm (p : List ℤ) (hp : bounded p = true) {z : ℂ} (hz : ‖z‖=1) :
    ‖response p z‖ ≤ 1 := by
  have hsize : ‖eval p z‖^2 ≤ 4*(scale : ℝ)^2 := by
    rcases Bool.or_eq_true_iff.mp hp with cheap | full
    · have h : l1 p ≤ 2*scale := of_decide_eq_true cheap
      have h' := (norm_eval p hz).trans (show (l1 p : ℝ) ≤ 2*scale by exact_mod_cast h)
      have := pow_le_pow_left₀ (norm_nonneg _) h' 2
      nlinarith
    · have hu : z*star z=1 := by change z*(starRingEnd ℂ) z=_; simp [Complex.mul_conj',hz]
      have hr := congrArg norm (eval_reverse p z hu)
      simp only [norm_mul,hz,norm_pow,one_pow,norm_star,one_mul] at hr
      have hb := norm_eval (product p p.reverse) hz
      rw [eval_product,norm_mul,hr,← sq] at hb
      have hcheck : l1 (product p p.reverse) ≤ 4*scale^2 := of_decide_eq_true full
      exact hb.trans (by exact_mod_cast hcheck)
  let v := (star z)^16 * eval p z / (scale : ℂ)
  have hn : ‖v‖ = ‖eval p z‖ / scale := by simp [v,hz]
  have hv : ‖v‖ ≤ 2 := by
    rw [hn,div_le_iff₀ (by norm_num [scale])]
    nlinarith [norm_nonneg (eval p z), show 0 ≤ (scale : ℝ) by positivity]
  have he : v * star v = ((‖v‖^2 : ℝ) : ℂ) := by
    change v*(starRingEnd ℂ) v=_
    rw [Complex.mul_conj',Complex.ofReal_pow]
  change ‖v*(3-v*star v)/2‖ ≤ 1
  rw [he,norm_div,norm_mul, ← Complex.ofReal_ofNat (n := 3),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  norm_num only [Complex.norm_ofNat]
  have hx : 0 ≤ 4 - ‖v‖^2 := by nlinarith [norm_nonneg v]
  have hid := mul_nonneg hx (sq_nonneg (1-‖v‖^2))
  have hs : |3-‖v‖^2|^2=(3-‖v‖^2)^2 := sq_abs _
  nlinarith [sq_nonneg (‖v‖*|3-‖v‖^2|-2), mul_self_nonneg (‖v‖*|3-‖v‖^2|),
    show (‖v‖*|3-‖v‖^2|)^2 = ‖v‖^2*(3-‖v‖^2)^2 by rw [mul_pow,hs]]

/-- The factor 2·65536³ is common to all 97 output coefficients. -/
def angularNumerator (p : List ℤ) : List ℤ :=
  add (List.replicate 32 0 ++ p.map ((3*(scale : ℤ)^2)*·))
    ((product p (product p p.reverse)).map ((-1)*·))

private theorem eval_zeroes (n : ℕ) (z : ℂ) : eval (List.replicate n 0) z = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,eval,ih]

/-- On the circle the cubic disk map is exactly a Laurent polynomial.
Its coefficient at exponent m is stored at position m+48. -/
theorem response_laurent {p : List ℤ} (hp : p.length=33) {z : ℂ} (hz : ‖z‖=1) :
    response p z = (star z)^48 * eval (angularNumerator p) z / (2*(scale : ℂ)^3) := by
  have hu : z*star z=1 := by change z*(starRingEnd ℂ) z=_; simp [Complex.mul_conj',hz]
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  have hr := eval_reverse p z hu
  rw [hp,show (33:ℕ)=32+1 by decide,pow_succ] at hr
  have rev : eval p.reverse z=z^32*star (eval p z) := by
    apply mul_left_cancel₀ hne
    rw [hr]
    ring
  have phase32 : (star z)^48*z^32=(star z)^16 := by
    rw [show (48:ℕ)=16+32 by decide,pow_add,mul_assoc,← mul_pow,mul_comm (star z),hu,one_pow,mul_one]
  have norm16 : (star z)^16*z^16=1 := by rw [← mul_pow,mul_comm,hu,one_pow]
  simp only [response,angularNumerator,eval_add,eval_append,eval_zeroes,List.length_replicate,
    zero_add,eval_scale,eval_product,rev,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,
    Int.cast_natCast,Int.cast_neg,Int.cast_one,star_div₀,star_mul,star_pow,star_star,star_natCast]
  field_simp [show (scale : ℂ) ≠ 0 by norm_num [scale]]
  linear_combination (norm := ring_nf)
    3*(scale : ℂ)^2 * eval p z * (-phase32) +
    (eval p z)^2 * star (eval p z) * (phase32 - (star z)^16 * (norm16))

private theorem eval_continuous (p : List ℤ) : Continuous (eval p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

private theorem response_continuous (p : List ℤ) : Continuous (response p) := by
  have hh := eval_continuous p
  unfold response
  fun_prop

/-- Bins are half-open. An index past the last interval gives zero output. -/
noncomputable def bin (edges : Array ℕ) (r : ℝ) : ℕ :=
  (edges.toList.countP (· ≤ ⌊1024*r⌋₊))-1

def index (edges : Array ℕ) (i : ℕ) (shift : ℤ) : ℕ :=
  let d := shift.natAbs*2048
  let s := (edges[i]?.getD 0 + edges[i+1]?.getD 0)*32768
  (2*1024*d+d+s)/(2*(d+s))

def select (edges : Array ℕ) (shifts : Array ℤ) (i j : ℕ) : Option (ℕ × Bool) :=
  if i+1 < edges.size ∧ j+1 < edges.size then
    let shift := shifts[j]?.getD 0
    some (index edges i shift,decide (shift<0))
  else none

private noncomputable def atKey (coeffs : ℕ → List ℤ) : Option (ℕ × Bool) → ℂ → ℂ
  | none, _ => 0
  | some (k, true), z => -response (coeffs k) (-z)
  | some (k, false), z => response (coeffs k) z

noncomputable def rule (edges : Array ℕ) (shifts : Array ℤ)
    (coeffs : ℕ → List ℤ) (p : ℂ × ℂ) : ℂ :=
  Cell.unitPhase p.2 * atKey coeffs
    (select edges shifts (bin edges ‖p.1‖) (bin edges ‖p.2‖))
    (Cell.unitPhase p.1 / Cell.unitPhase p.2)

theorem rule_norm (edges : Array ℕ) (shifts : Array ℤ) {coeffs : ℕ → List ℤ}
    (hc : ∀ k, bounded (coeffs k) = true) (p : ℂ × ℂ) :
    ‖rule edges shifts coeffs p‖ ≤ 1 := by
  simp only [rule,norm_mul,Cell.unitPhase_norm,one_mul]
  cases select edges shifts (bin edges ‖p.1‖) (bin edges ‖p.2‖) with
  | none => simp [atKey]
  | some v =>
    obtain ⟨k,b⟩ := v
    cases b
    · exact response_norm _ (hc k) (by simp [Cell.unitPhase_norm])
    · simpa only [atKey,norm_neg] using response_norm _ (hc k)
        (z := -(Cell.unitPhase p.1 / Cell.unitPhase p.2)) (by simp [Cell.unitPhase_norm])

theorem rule_measurable (edges : Array ℕ) (shifts : Array ℤ) (coeffs : ℕ → List ℤ) :
    Measurable (rule edges shifts coeffs) := by
  let : MeasurableSpace (Option (ℕ × Bool)) := ⊤
  have : DiscreteMeasurableSpace (Option (ℕ × Bool)) := ⟨fun _ => trivial⟩
  have hm : Measurable (bin edges) := (measurable_of_countable (fun n : ℕ =>
    edges.toList.countP (· ≤ n)-1)).comp (by fun_prop)
  have hk : Measurable (fun p : ℂ × ℂ => select edges shifts (bin edges ‖p.1‖) (bin edges ‖p.2‖)) :=
    (measurable_of_countable (Function.uncurry (select edges shifts))).comp
      ((hm.comp (measurable_norm.comp measurable_fst)).prodMk (hm.comp (measurable_norm.comp measurable_snd)))
  have ha : Measurable (Function.uncurry (atKey coeffs)) := by
    apply measurable_from_prod_countable_right
    intro k
    cases k with
    | none => exact measurable_const
    | some v =>
      obtain ⟨k,b⟩ := v
      cases b
      · exact (response_continuous _).measurable
      · exact ((response_continuous _).measurable.comp measurable_neg).neg
  exact (Cell.unitPhase_measurable.comp measurable_snd).mul (ha.comp (hk.prodMk
    ((Cell.unitPhase_measurable.comp measurable_fst).div (Cell.unitPhase_measurable.comp measurable_snd))))

theorem rule_charge (edges : Array ℕ) (shifts : Array ℤ) (coeffs : ℕ → List ℤ)
    (a : Circle) (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    rule edges shifts coeffs (a*z,a*w) = a*rule edges shifts coeffs (z,w) := by
  have hv (x : ℂ) (hx : x ≠ 0) : Cell.unitPhase (a*x) = a*Cell.unitPhase x := by
    simpa only [Cell.unitPhase,ite_eq_right (mul_ne_zero (Circle.coe_ne_zero a) hx),ite_eq_right hx]
      using phase_charge a x
  simp only [rule,norm_mul,Circle.norm_coe,one_mul,hv z hz,hv w hw,
    mul_div_mul_left _ _ (Circle.coe_ne_zero a),mul_assoc]

structure DirectionBlock where
  rows : Array (List ℤ)
  checked : rows.all bounded = true

def DirectionBlock.get (b : DirectionBlock) (i : ℕ) : List ℤ :=
  b.rows[i]?.getD []

theorem DirectionBlock.get_bounded (b : DirectionBlock) (i : ℕ) : bounded (b.get i) = true := by
  by_cases hi : i < b.rows.size
  · simpa [DirectionBlock.get,hi] using Array.all_eq_true_iff_forall_mem.mp b.checked
      b.rows[i] (Array.getElem_mem hi)
  · simp [DirectionBlock.get,hi,bounded,l1]

end Grothendieck.Harmonic
