import MinimumOverlap.Dual.Linear
import MinimumOverlap.Hats
import MinimumOverlap.SmallLag

open MeasureTheory
namespace MinimumOverlap.Certificate.Dual

namespace Terms

@[simp] theorem eval_append {R : Type*} [Ring R] (s t : Terms) (x : ℕ → R) :
    eval (s++t) x = eval s x + eval t x := by simp [eval]
@[simp] theorem budget_append (s t : Terms) : budget (s++t) = budget s + budget t := by simp [budget]
@[simp] theorem fits_append (s t : Terms) (n : ℕ) : fits (s++t) n ↔ fits s n ∧ fits t n := by
  simp only [fits,List.mem_append]; grind

/-- Write a triangular stencil as the contributions of its ordered fine-cell pairs. -/
def tent (center w : ℕ) (weight : ℤ) : Terms :=
  (List.ofFn (fun i : Fin w => List.ofFn (fun k : Fin w => (center+1-w+i+k,weight)))).flatten

def stencil {R : Type*} [Ring R] (x : ℕ → R) (center w : ℕ) : R :=
  ∑ i : Fin w, ∑ k : Fin w, x (center+1-w+i+k)

theorem eval_tent {R : Type*} [Ring R] (c w : ℕ) (q : ℤ) (x : ℕ → R) :
    eval (tent c w q) x = (q:R)*stencil x c w := by
  simp [eval,tent,stencil,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def,Finset.mul_sum]

theorem budget_tent (c w : ℕ) (q : ℤ) : budget (tent c w q) = q.natAbs*w^2 := by
  simp [budget,tent,List.map_flatten,List.map_ofFn,Function.comp_def]; ring

theorem fits_tent {c w n : ℕ} (q : ℤ) (_hw : 0 < w) (hc : w ≤ c+1) (hn : c+w ≤ n) : fits (tent c w q) n := by
  intro p hp
  obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
  dsimp; omega

private theorem place_pow (j : ℕ) : Packed.place j = Packed.radix^j := by
  simp [Packed.place,Packed.radix,Nat.shiftLeft_eq,pow_mul]

theorem stencil_code (c w : ℕ) : stencil (fun j => (Packed.place j:ℤ)) c w = Packed.tentCode c w := by
  let r := Packed.radix
  have h := Nat.geomSum_eq (m := r) (by decide +kernel) w
  have g : (∑ i : Fin w, r^i.val) = (r^w-1)/(r-1) := by rw [Fin.sum_univ_eq_sum_range]; exact h
  have g' : (∑ i : Fin w, (r:ℤ)^i.val) = (((r^w-1)/(r-1):ℕ):ℤ) := by exact_mod_cast g
  unfold stencil Packed.tentCode
  simp only [place_pow,pow_add]
  change ∑ i : Fin w, ∑ k : Fin w, (r:ℤ)^(c+1-w)*(r:ℤ)^i.val*(r:ℤ)^k.val = _
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,g']
  push_cast; dsimp [r]; ring

end Terms

open Terms

def Move.terms : Move → Terms
  | .triangle j k q => [(j,q),(k,q),(j+k,-(q:ℤ))]
  | .small j q => [(0,3*j*q),(j,-(q:ℤ))]
  | .dilate j w m q => tent (j*w) w (m^3*q) ++ tent (j*w*m) (w*m) (-(q:ℤ))

theorem Move.code_terms (m : Move) : eval m.terms (fun i => (Packed.place i:ℤ)) = Packed.moveCode m := by
  cases m with
  | triangle => simp [Move.terms,eval,Packed.moveCode]; ring
  | small => simp [Move.terms,eval,Packed.moveCode,show Packed.place 0 = 1 from rfl]; ring
  | dilate => simp [Move.terms,Packed.moveCode,eval_tent,stencil_code]; ring

theorem Move.budget_terms (m : Move) : budget m.terms = Packed.moveSize m := by
  cases m with
  | triangle => simp [Move.terms,budget,Packed.moveSize]; omega
  | small => simp [Move.terms,budget,Packed.moveSize,Int.natAbs_mul]; ring
  | dilate => simp [Move.terms,Packed.moveSize,budget_tent,Int.natAbs_mul,Int.natAbs_pow]; ring

theorem Move.fits_terms (m : Move) (P : ℕ) (hr : m.inRange P = true) : fits m.terms (P+1) := by
  cases m with
  | triangle j k q => simp [Move.inRange] at hr; simp [Move.terms,fits]; omega
  | small j q => simp [Move.inRange] at hr; simp [Move.terms,fits]; omega
  | dilate j w m q =>
    simp [Move.inRange] at hr
    obtain ⟨⟨⟨hj,hw⟩,hm⟩,hmax⟩ := hr
    have hjw : w ≤ j*w := by nlinarith only [Nat.mul_le_mul_right w (show 1 ≤ j by omega)]
    have big : j*w*m + w*m ≤ P+1 := by nlinarith only [hmax]
    have small : j*w+w ≤ P+1 := by nlinarith only [hmax,Nat.mul_le_mul_left ((j+1)*w) (show 1 ≤ m by omega)]
    exact (fits_append ..).mpr ⟨fits_tent _ hw (by omega) small, fits_tent _ (Nat.mul_pos hw (by omega))
      (by nlinarith only [Nat.mul_le_mul_right m hjw]) big⟩

private theorem stencil_smooth {D : ℝ → ℝ} (hD : Measurable D) {K : ℝ} (hb : ∀ t, ‖D t‖ ≤ K)
    (d : ℝ) (j w : ℕ) (hj : 0 < j) (hw : 0 < w) :
    stencil (fun i => smoothLag D d i) (j*w) w = (w:ℝ)^2 * smoothLag D (w*d) j := by
  rw [smooth_refine D hD hb w hw d j]
  have he : w ≤ j*w+1 := by nlinarith only [Nat.mul_le_mul_right w (show 1 ≤ j by omega)]
  unfold stencil
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro k _
  dsimp only
  congr 1
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub he,Nat.cast_sub (show k.val ≤ w-1 by omega),Nat.cast_sub (show 1 ≤ w by omega)]
  push_cast; ring

/-- Each packed move adds a nonnegative quantity on the physical lag sequence. -/
theorem Move.physical {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hmass : (∫ x, f x) = 1)
    (d : ℝ) (hd : 0 ≤ d) (m : Move) (P : ℕ) (hr : m.inRange P = true) :
    0 ≤ eval m.terms (fun j => smoothLag (evenLag f) d j) := by
  obtain ⟨hD,hK,hS⟩ := evenLag_properties hf hs hb hmass
  cases m with
  | triangle j k q =>
    simp [Move.inRange] at hr
    have H := smooth_triangle hD hK hS hd (j := (j:ℝ)) (k := (k:ℝ)) (by exact_mod_cast hr.1.1) (by exact_mod_cast hr.1.2)
    simp [Move.terms,eval]; nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr H)]
  | small j q =>
    simp [Move.inRange] at hr
    have H := profile_small_lag hf hs hb hmass hd hr.1
    simp [Move.terms,eval]; nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr H)]
  | dilate j w m q =>
    simp [Move.inRange] at hr
    obtain ⟨⟨⟨hj,hw⟩,hm⟩,_⟩ := hr
    have H := smooth_dilate hD hK hS (d := (w:ℝ)*d) (mul_nonneg (Nat.cast_nonneg _) hd)
      (j := (j:ℝ)) (by exact_mod_cast hj) m (by omega)
    simp only [Move.terms,eval_append,eval_tent,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_neg]
    rw [stencil_smooth hD hK d j w hj hw, Nat.mul_assoc j w m,stencil_smooth hD hK d j (w*m) hj (Nat.mul_pos hw (by omega))]
    rw [Nat.cast_mul,show ((w:ℝ)*m)*d = m*(w*d) by ring]
    nlinarith only [mul_nonneg (show 0 ≤ (q:ℝ)*((w:ℝ)*m)^2 by positivity) (sub_nonneg.mpr H)]

end MinimumOverlap.Certificate.Dual
