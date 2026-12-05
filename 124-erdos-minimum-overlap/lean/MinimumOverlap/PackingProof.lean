import MinimumOverlap.Packed

namespace MinimumOverlap.Certificate.Dual.Packed

private def unsignedCode : List Int → Nat
  | [] => 0
  | a :: as => (a+bias).toNat + radix*unsignedCode as

private theorem unsignedCode_cast (xs : List Int) (h : ∀ a ∈ xs, a.natAbs < bias) :
    (unsignedCode xs : Int) = code xs + biasCode xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hlo : 0 ≤ a + (bias:Int) := by omega
    simp only [unsignedCode, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hlo,
      code, List.foldr_cons, List.length_cons, biasCode]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    unfold code
    ring

private theorem positiveDigits_unsigned (xs : List Int) (h : ∀ a ∈ xs, a.natAbs < bias) :
    positiveDigits xs.length (unsignedCode xs) = (xs.map (max 0)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hrad : radix = 2*bias := by decide +kernel
    have hpos : 0 < radix := by decide +kernel
    have hlo : 0 ≤ a + (bias:Int) := by omega
    have hhi : (a + (bias:Int)).toNat < radix := by omega
    simp only [List.length_cons,unsignedCode,positiveDigits,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hhi,Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt hhi,zero_add,
      Int.toNat_of_nonneg hlo,add_sub_cancel_right,List.map_cons,List.sum_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- Offsetting every bounded signed coefficient produces independent base digits.
The decoder computes the exact sum of positive coefficients of any such vector. -/
theorem positiveCoefficients_code (xs : List Int) (h : ∀ a ∈ xs, a.natAbs < bias) :
    positiveCoefficients xs.length (code xs) = (xs.map (max 0)).sum := by
  unfold positiveCoefficients
  rw [← unsignedCode_cast xs h, Int.toNat_natCast]
  exact positiveDigits_unsigned xs h

end MinimumOverlap.Certificate.Dual.Packed
