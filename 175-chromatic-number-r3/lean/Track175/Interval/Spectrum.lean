module

public import Track175.Interval.Band

@[expose] public section

namespace Track175.Interval
open Record Bessel Real
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def costD (l : ℕ) := 2+l*(l+1)/2

def limit : Atom → ℕ
  | .scalar d => d
  | .pair _ r s => r+s
  | .mixed _ r => r+1000
  | .square _ => 2000

def amplitude : Atom → ℕ
  | .scalar _ | .pair _ _ _ => 1
  | .mixed l _ => costD l
  | .square l => costD l ^ 2

def ok (q : Term) := decide (limit q.1 ≤ 3000)
def fee (q : Term) := q.2.natAbs * amplitude q.1

theorem limits : chunks.all (fun bs => bs.all (fun b => b.all ok)) = true := by decide +kernel

theorem fee_total : addUp (addUp (addUp fee)) chunks = 5790604991678634 := by decide +kernel

noncomputable section

theorem cast_d (l : ℕ) : (costD l:ℝ) = slopeBound l := by
  have hh : l*(l+1)%2 = 0 := by
    rw [Nat.mul_mod,Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one l with h|h <;> simp [h]
  have he : 2*costD l = 4+l*(l+1) := by unfold costD; omega
  have ht := congrArg (Nat.cast (R := ℝ)) he
  push_cast at ht
  unfold slopeBound
  linarith

theorem z_step (n : ℕ) (x : ℝ) : z (n+2) x = (2*n+1 : ℝ)*j n x - z n x := by
  by_cases hx : x = 0
  · subst x
    cases n <;> simp
  · exact recurrence n hx

theorem z_band (l : ℕ) : Band (z l) 1 (1+(l:ℝ)*(l-1)/2) := by
  induction l using Nat.twoStepInduction with
  | zero =>
    simpa [show z 0 = cos from rfl] using
      (Band.wave 0 (a := 1) (d := 1) (by norm_num))
  | one =>
    have he : z 1 = fun x => cos (1*x+(-π/2)) := by
      funext x
      by_cases hx : x = 0
      · simp [hx,neg_div]
      rw [z_succ,j_zero,sinc_of_ne_zero hx,mul_div_cancel₀ _ hx]
      simp [cos_add,neg_div]
    rw [he]
    simpa using (Band.wave (-π/2) (a := 1) (d := 1) (by norm_num))
  | more n h _ =>
    have hj : Band (j n) 1 1 := by simpa using Band.bessel n 1
    have hh := (hj.scale (2*n+1:ℝ)).sub h
    rw [show z (n+2) = _ from funext (z_step n)]
    apply hh.mono le_rfl
    rw [abs_of_pos (by positivity)]
    push_cast
    linarith

theorem slope_band (l : ℕ) : Band (slope l) 1 (costD l) := by
  have hj : Band (j l) 1 1 := by simpa using Band.bessel l 1
  apply ((z_band l).sub (hj.scale (l+1:ℝ))).mono le_rfl
  rw [cast_d,slopeBound,abs_of_pos (by positivity)]
  linarith

theorem scaled_j (l r : ℕ) :
    Band (fun t => j l (r*t/1000)) (r/1000) 1 := by
  simpa only [abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/1000),div_mul_eq_mul_div] using
    Band.bessel l (r/1000)

theorem atom_band (a : Atom) : Band a.eval (limit a / 1000) (amplitude a) := by
  cases a with
  | scalar d =>
    simp only [limit,amplitude,Nat.cast_one]
    exact scaled_j 0 d
  | pair l r s =>
    simp only [limit,amplitude,Nat.cast_one,Nat.cast_add,add_div]
    have hh := (scaled_j l r).product (scaled_j l s) zero_le_one
    rw [one_mul] at hh
    exact hh
  | mixed l r =>
    simp only [limit,amplitude,Nat.cast_add,Nat.cast_ofNat,add_div,div_self (by norm_num : (1000:ℝ) ≠ 0)]
    have hh := (scaled_j l r).product (slope_band l) zero_le_one
    rw [one_mul] at hh
    exact hh
  | square l =>
    have hh := (slope_band l).product (slope_band l) (by positivity)
    rw [show (Atom.square l).eval = fun t => slope l t*slope l t by funext t; rw [Atom.eval,sq]]
    simp only [limit,amplitude,Nat.cast_mul,Nat.cast_ofNat,sq]
    exact hh.mono (by norm_num) le_rfl

theorem term_band (q : Term) (h : ok q) : Band (fun t => valueOf t q) 3 (fee q) := by
  apply ((atom_band q.1).scale q.2).mono
  · have hh : limit q.1 ≤ 3000 := of_decide_eq_true h
    have he : (limit q.1:ℝ) ≤ 3000 := by exact_mod_cast hh
    linarith
  · rw [fee,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]

theorem sum_band {α : Type} {v : ℝ → α → ℝ} {a : α → ℕ} {p : α → Bool}
    (h : ∀ q, p q → Band (fun t => v t q) 3 (a q)) (qs : List α) (he : qs.all p) :
    Band (fun t => addUp (v t) qs) 3 (↑(addUp a qs) : ℝ) := by
  induction qs with
  | nil => simp only [addUp,Nat.cast_zero]; exact Band.zero
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at he
    simp only [addUp,Nat.cast_add]
    exact (h q he.1).add (ih he.2)

theorem witness_band : Band witness 3 6000000000000000 := by
  have h₁ := sum_band (v := valueOf) term_band
  have h₂ := sum_band (v := fun t => addUp (valueOf t)) h₁
  have h₃ := sum_band (v := fun t => addUp (addUp (valueOf t))) h₂ chunks limits
  rw [fee_total] at h₃
  have hz : Band (fun _ => (1:ℝ)) 3 1 := by
    simpa using Band.wave 0 (a := 0) (d := 3) (by norm_num)
  have hc : Band cos 3 1 := by simpa using Band.wave 0 (a := 1) (d := 3) (by norm_num)
  have he := ((hz.scale 48250630394).add (hc.scale 3136164011)).add h₃
  rw [show witness = fun t => 48250630394*1 + 3136164011*cos t +
      addUp (addUp (addUp (valueOf t))) chunks by funext t; rw [witness, sum_value,mul_one]]
  exact he.mono le_rfl (by norm_num)

end
end Track175.Interval
