import DiffBases.GridSteps
import DiffBases.GridArithmetic

open Real

namespace DiffBases.KernelGrid

private theorem next_states (Q : ℤ) (modes : List Mode) (n : ℕ) :
    advance Q (states Q modes n) = states Q modes (n+1) := by
  simp [advance,states,List.map_map,Function.comp_def,row]

theorem visits_node {Q zero l r lo : ℤ} {modes : List Mode} {k n len : ℕ}
    (h : visits Q zero l r lo n (states Q modes n) len = true) (hlo : n ≤ k) (hhi : k ≤ n+len) :
    node Q zero l r lo k (states Q modes k) = true := by
  induction len generalizing n with
  | zero => have he : k=n := by omega
            simpa [he,visits] using h
  | succ len ih =>
    simp only [visits,Bool.and_eq_true,next_states] at h
    rcases eq_or_lt_of_le hlo with rfl | hh
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

private theorem component_error {Q G : ℤ} (hq : 0 < Q) (v : Mode) (n : ℕ)
    (hn : 12*(n:ℝ) ≤ Q) (hv : stepCheck Q v.step (v.frequency/(G:ℚ)) = true) :
    let z := row Q v.step n
    let x := (n:ℝ)/G
    |(z.x:ℝ)/Q-cos (v.frequency*x)| ≤ 12*n/Q ∧
    |(z.y:ℝ)/Q-sin (v.frequency*x)| ≤ 12*n/Q := by
  have H := row_error hq v.step (v.frequency/(G:ℚ):ℚ) (stepCheck_sound _ _ _ hv) n hn
  have hc := (Complex.abs_re_le_norm _).trans H
  have hs := (Complex.abs_im_le_norm _).trans H
  simp only [point,phase,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Rat.cast_div,Rat.cast_intCast] at hc hs
  rw [show (n:ℝ)*((v.frequency:ℝ)/G) = v.frequency*(n/G) by ring] at hc hs
  exact ⟨hc,hs⟩

private theorem weighted_error {a b e : ℝ} (ha : |a| ≤ e) (hb : |b| ≤ e) (c s : ℤ) :
    (c:ℝ)*a+s*b ≤ ((|c|+|s|:ℤ):ℝ)*e := by
  have h1 := mul_le_mul_of_nonneg_left ha (abs_nonneg (c:ℝ))
  have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg (s:ℝ))
  push_cast
  linarith [le_abs_self ((c:ℝ)*a),le_abs_self ((s:ℝ)*b),abs_mul (c:ℝ) a,abs_mul (s:ℝ) b]

private theorem table_error {Q G : ℤ} (hq : 0 < Q) (modes : List Mode) (n : ℕ)
    (hn : 12*(n:ℝ) ≤ Q) (valid : ∀ v ∈ modes, stepCheck Q v.step (v.frequency/(G:ℚ)) = true)
    (neg : Bool) :
    (sumAt neg (states Q modes n):ℝ)/Q ≤
      kernelValue 0 (modes.map Mode.term) (if neg then -(n:ℝ)/G else n/G) +
      ((modes.map Mode.weight).sum:ℝ)*(12*n/Q) := by
  induction modes with
  | nil => simp [sumAt,states,kernelValue]
  | cons v vs ih =>
    obtain ⟨hc,hs⟩ := component_error hq v n hn (valid v List.mem_cons_self)
    have H := ih (fun w hw ↦ valid w (List.mem_cons_of_mem _ hw))
    let z := row Q v.step n
    have hc' : |(z.x:ℝ)/Q-cos ((v.frequency:ℝ)*(n/G))| ≤ 12*n/Q := hc
    have hs' : |(z.y:ℝ)/Q-sin ((v.frequency:ℝ)*(n/G))| ≤ 12*n/Q := hs
    have hsn : |(-((z.y:ℝ)/Q-sin ((v.frequency:ℝ)*(n/G))))| ≤ 12*n/Q := by rwa [abs_neg]
    cases neg <;> simp only [List.map_cons,List.sum_cons,states,sumAt,kernelValue,Mode.term,Mode.weight,
      KernelTerm.value,Bool.false_eq_true,↓reduceIte,Int.cast_add,Int.cast_mul,Int.cast_neg,
      Rat.cast_intCast,Int.cast_abs,Rat.cast_zero,zero_add,List.map_map,
      neg_div,mul_neg,cos_neg,sin_neg] at H ⊢
    · have h := weighted_error hc' hs' v.c v.s
      dsimp [z] at h
      push_cast at h
      simp only [div_eq_mul_inv] at H h ⊢
      linarith only [H,h]
    · have h := weighted_error hc' hsn v.c v.s
      dsimp [z] at h
      push_cast at h
      simp only [div_eq_mul_inv] at H h ⊢
      linarith only [H,h]

theorem grid_node_lower {Q G zero l r lo : ℤ} (hq : 0 < Q) (modes : List Mode) (N : ℕ)
    (hN : 12*(N:ℝ) ≤ Q)
    (valid : ∀ v ∈ modes, stepCheck Q v.step (v.frequency/(G:ℚ)) = true)
    (check : gridCheck Q zero l r lo modes N = true) (k : ℤ)
    (hlo : l ≤ k) (hhi : k ≤ r) (hk : k.natAbs ≤ N) :
    (lo:ℝ)/Q-((modes.map Mode.weight).sum:ℝ)*(12*N/Q) ≤
      kernelValue (zero:ℚ) (modes.map Mode.term) ((k:ℝ)/G) := by
  let n := k.natAbs
  have hn : (n:ℝ) ≤ N := by exact_mod_cast hk
  have H := visits_node (k:=n) check (Nat.zero_le _) (by simpa using hk)
  simp only [node,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq] at H
  have hweight : (0:ℤ) ≤ (modes.map Mode.weight).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 12))
    (by exact_mod_cast hq.le : (0:ℝ) ≤ Q)) (by exact_mod_cast hweight : (0:ℝ) ≤ (modes.map Mode.weight).sum)
  have hp : (0:ℝ) < Q := by exact_mod_cast hq
  rcases le_total 0 k with h | h
  · have e : (n:ℤ) = k := by dsimp [n]; rw [Int.natCast_natAbs,abs_of_nonneg h]
    have hv := H.1.resolve_left (by rw [e]; simp [hlo,hhi])
    have hv' : (lo:ℝ) ≤ (zero:ℝ)*Q+(sumAt false (states Q modes n):ℝ) := by exact_mod_cast hv
    have H' := table_error (G:=G) hq modes n (by linarith) valid false
    have hdiv := div_le_div_of_nonneg_right hv' hp.le
    have heq : (n:ℝ) = k := by exact_mod_cast e
    rw [heq] at he
    simp only [Bool.false_eq_true,↓reduceIte,kernelValue,Rat.cast_zero,zero_add,heq] at H'
    simp only [kernelValue,Rat.cast_intCast]
    rw [add_div,mul_div_cancel_right₀ _ hp.ne'] at hdiv
    linarith
  · have e : -(n:ℤ) = k := by dsimp [n]; rw [Int.natCast_natAbs,abs_of_nonpos h,neg_neg]
    have hv := H.2.resolve_left (by rw [e]; simp [hlo,hhi])
    have hv' : (lo:ℝ) ≤ (zero:ℝ)*Q+(sumAt true (states Q modes n):ℝ) := by exact_mod_cast hv
    have H' := table_error (G:=G) hq modes n (by linarith) valid true
    have hdiv := div_le_div_of_nonneg_right hv' hp.le
    have heq : -(n:ℝ) = k := by exact_mod_cast e
    simp only [↓reduceIte,kernelValue,Rat.cast_zero,zero_add,heq] at H'
    simp only [kernelValue,Rat.cast_intCast]
    rw [add_div,mul_div_cancel_right₀ _ hp.ne'] at hdiv
    linarith

theorem grid_interval_lower {Q G zero l r lo : ℤ} (hq : 0 < Q) (hg : 0 < G)
    (modes : List Mode) (N : ℕ) (hN : 12*(N:ℝ) ≤ Q)
    (hleft : -(N:ℤ) ≤ l) (hright : r ≤ N)
    (termsValid : ∀ v ∈ modes, v.term.valid = true)
    (valid : ∀ v ∈ modes, stepCheck Q v.step (v.frequency/(G:ℚ)) = true)
    (check : gridCheck Q zero l r lo modes N = true) {lower : ℚ}
    (margin : lower ≤ (lo:ℚ)/(Q:ℚ) - ((modes.map Mode.weight).sum:ℚ)*(12*(N:ℚ)/(Q:ℚ)) -
      ((modes.map (fun v ↦ v.term.curvature)).sum)/(4*(G:ℚ)^2))
    (x : ℝ) (hl : (l:ℝ) ≤ G*x) (hr : (G:ℝ)*x ≤ r) :
    (lower:ℝ) ≤ kernelValue (zero:ℚ) (modes.map Mode.term) x := by
  let k := ⌊(G:ℝ)*x⌋
  have hp : (0:ℝ) < G := by exact_mod_cast hg
  have hlk : l ≤ k := Int.le_floor.mpr hl
  have hkx : (k:ℝ) ≤ G*x := Int.floor_le _
  have hxk : G*x < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hkr : k ≤ r := by exact_mod_cast hkx.trans hr
  let bottom : ℝ := (lo:ℝ)/Q-((modes.map Mode.weight).sum:ℝ)*(12*N/Q)
  let K : ℝ := ((modes.map (fun v ↦ v.term.curvature)).sum:ℚ)
  have hm : (lower:ℝ) ≤ bottom-K/(4*(G:ℝ)^2) := by
    dsimp [bottom,K]
    have H := Rat.cast_le (K:=ℝ) |>.mpr margin
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_ofNat] using H
  have hnode (p : ℤ) (h1 : l ≤ p) (h2 : p ≤ r) :
      bottom ≤ kernelValue (zero:ℚ) (modes.map Mode.term) ((p:ℝ)/G) := by
    apply grid_node_lower hq modes N hN valid check p h1 h2
    have hh : |p| ≤ (N:ℤ) := abs_le.mpr ⟨hleft.trans h1,h2.trans hright⟩
    exact_mod_cast (show (p.natAbs:ℤ) ≤ N by rwa [Int.natCast_natAbs])
  have hV : ∀ v ∈ modes.map Mode.term, v.valid = true := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    exact termsValid _ hs
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact_mod_cast (List.sum_nonneg (l:=modes.map (fun v ↦ v.term.curvature)) (fun v hh ↦ by
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
      have hh := termsValid s hs
      simp only [KernelTerm.valid,decide_eq_true_eq] at hh
      exact div_nonneg (mul_nonneg hh.1 (sq_nonneg _)) (by norm_num)))
  obtain he | hn := eq_or_lt_of_le hkr
  · have hh : (G:ℝ)*x = k := le_antisymm (he ▸ hr) hkx
    have hx : x=(k:ℝ)/G := (eq_div_iff hp.ne').mpr (by linarith)
    rw [hx]
    exact hm.trans ((sub_le_self _ (div_nonneg hK (by positivity))).trans (hnode _ hlk hkr))
  · have h1 := hnode k hlk hkr
    have h2 := hnode (k+1) (by omega) (by omega)
    have hL : (k:ℝ)/G ≤ x := (div_le_iff₀ hp).mpr (by linarith)
    have hR : x ≤ ((k+1:ℤ):ℝ)/G := (le_div_iff₀ hp).mpr (by push_cast; linarith)
    have H := kernel_cell_lower (zero:ℚ) (modes.map Mode.term) hV hL hR h1 h2
    apply hm.trans
    convert H using 1
    simp only [List.map_map,Function.comp_def,Int.cast_add,Int.cast_one,K]
    ring

end DiffBases.KernelGrid
