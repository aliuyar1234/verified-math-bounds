import MinimumOverlap.Dual.Linear

namespace MinimumOverlap.Certificate.Dual
namespace Terms
open Packed

def digitAt (p j : ℕ) : ℤ := ((p / place j % radix:ℕ):ℤ)-bias

private def unsigned : List ℤ → ℕ
  | [] => 0
  | x::xs => (x+bias).toNat + radix*unsigned xs

private theorem absCoeff (s : Terms) (a : ℕ) : (s.coeff a).natAbs ≤ s.budget := by
  induction s with
  | nil => simp [coeff,budget]
  | cons p ps ih =>
    simp only [coeff,budget,List.map_cons,List.sum_cons] at ih ⊢
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (by split <;> simp) ih)

private theorem unsigned_cast (xs : List ℤ) (h : ∀ a ∈ xs, a.natAbs < bias) :
    (unsigned xs:ℤ) = code xs + biasCode xs.length := by
  induction xs with
  | nil => simp [unsigned,code,biasCode]
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hlo : 0 ≤ a + (bias:ℤ) := by omega
    simp only [unsigned,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hlo,code,List.foldr_cons,List.length_cons,biasCode]
    rw [ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]; unfold code; ring

private theorem digit_unsigned (xs : List ℤ) (h : ∀ a ∈ xs, a.natAbs < bias) (j : ℕ) (hj : j<xs.length) :
    digitAt (unsigned xs) j = xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hr : radix=2*bias := by decide +kernel
    have hb : (a+bias).toNat < radix := by omega
    have hlo : 0≤a+(bias:ℤ) := by omega
    have rp : 0<radix := by decide +kernel
    cases j with
    | zero =>
      simp only [digitAt,unsigned,show place 0=1 by rfl,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,
        Int.toNat_of_nonneg hlo,add_sub_cancel_right,List.getElem_cons_zero]
    | succ j =>
      have hp : place (j+1) = radix*place j := by simp [place,radix,Nat.shiftLeft_eq,Nat.mul_add,pow_add,Nat.mul_comm]
      rw [digitAt,hp,← Nat.div_div_eq_div_mul,unsigned,Nat.add_mul_div_left _ _ rp,Nat.div_eq_of_lt hb,zero_add]
      exact ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) j (by simpa using hj)

theorem digit_of_terms (s : Terms) (n p : ℕ) (hs : fits s n) (hb : s.budget < bias)
    (hc : eval s (fun j => (place j:ℤ)) + biasCode n = (p:ℤ)) (j : Fin n) : digitAt p j = coeff s j := by
  let xs := List.ofFn (fun j : Fin n => coeff s j)
  have size : xs.length=n := by simp [xs]
  have bounded : ∀ a ∈ xs, a.natAbs < bias := by
    intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact (absCoeff _ _).trans_lt hb
  have E : code xs = eval s (fun j => (place j:ℤ)) := by
    unfold xs; rw [code_places,eval_coeff s n hs]; simp
  have equal : unsigned xs=p := by
    have e := unsigned_cast xs bounded; rw [size,E,hc] at e; exact_mod_cast e
  have hj : j.val<xs.length := by simpa only [size] using j.isLt
  rw [← equal,digit_unsigned xs bounded _ hj]; simp [xs]

end Terms
end MinimumOverlap.Certificate.Dual
