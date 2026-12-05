import MinimumOverlap.Dual.Moves

namespace MinimumOverlap.Certificate.Dual
open Terms

def baseTerms (xs : List ℤ) : Terms := List.ofFn (fun i : Fin xs.length => (i.val,xs[i.val]))
def centerWeight (i : ℕ) := if i=0 then 24 else 2*(24-i)
def centerTerms (q : ℤ) : Terms := List.ofFn (fun i : Fin 24 => (i.val,q * centerWeight i))
def moveTerms (ms : List Move) : Terms := (ms.map Move.terms).flatten

def centerValue {R : Type*} [Ring R] (x : ℕ → R) : R := ∑ i : Fin 24, (centerWeight i:R)*x i

private theorem fold_add {α R : Type*} [AddMonoid R] (xs : List α) (init : R) (f : α → R) :
    xs.foldl (fun s a => s+f a) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih => simp [ih,add_assoc]

private theorem base_code (xs : List ℤ) : eval (baseTerms xs) (fun j => (Packed.place j:ℤ)) = Packed.code xs := by
  have H := Terms.code_places xs.length (fun j => xs[j.val])
  rw [List.ofFn_getElem] at H
  simpa [eval,baseTerms,List.map_ofFn,List.sum_ofFn,Function.comp_def] using H.symm

private theorem base_size (xs : List ℤ) : budget (baseTerms xs) = (xs.map Int.natAbs).sum := by
  simp [budget,baseTerms,Function.comp_def]

theorem eval_center {R : Type*} [Ring R] (q : ℤ) (x : ℕ → R) : eval (centerTerms q) x = q*centerValue x := by
  simp only [eval,centerTerms,centerValue,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_mul,Int.cast_natCast,Finset.mul_sum,mul_assoc]

private theorem center_code : centerValue (fun i => (Packed.place i:ℤ)) = Packed.centralCode := by decide +kernel
private theorem center_size (l u : ℕ) : budget (centerTerms ((l:ℤ)-u)) ≤ 24^2*(l+u) := by
  have K : ∑ i : Fin 24, centerWeight i = 24^2 := by decide +kernel
  simp only [budget,centerTerms,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.natAbs_mul,Int.natAbs_natCast,← Finset.mul_sum,K]
  rw [mul_comm]
  apply Nat.mul_le_mul_left
  simpa only [sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_natCast] using Int.natAbs_add_le (l:ℤ) (-(u:ℤ))

private theorem size_entire (base : Array ℤ) (l u : ℕ) (ms : List Move) :
    budget (baseTerms base.toList ++ centerTerms (l-u) ++ moveTerms ms) ≤ Packed.sizeBound base l u ms := by
  simp only [budget_append,base_size,Packed.sizeBound,← Array.foldl_toList,fold_add]
  have H : budget (moveTerms ms) = (ms.map Packed.moveSize).sum := by
    induction ms with
    | nil => rfl
    | cons m ms ih => simpa [moveTerms, Move.budget_terms] using congrArg (budget m.terms + ·) ih
  rw [H]; linarith [center_size l u]

private theorem fit_entire {base : Array ℤ} {l u P : ℕ} {ms : List Move}
    (hr : ms.all (Move.inRange P) = true) (hP : P < base.size) (h24 : 24 ≤ base.size) :
    fits (baseTerms base.toList ++ centerTerms (l-u) ++ moveTerms ms) base.size := by
  rw [fits_append,fits_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp; exact k.isLt
  · intro p hp; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp; exact k.isLt.trans_le h24
  · intro p hp; obtain ⟨s,hs,hp⟩ := List.mem_flatten.mp hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hs
    exact (m.fits_terms P (List.all_eq_true.mp hr m hm) p hp).trans_le hP

private theorem code_entire (base : Array ℤ) (l u : ℕ) (ms : List Move) :
    eval (baseTerms base.toList ++ centerTerms (l-u) ++ moveTerms ms) (fun j => (Packed.place j:ℤ)) =
      Packed.totalCode base l u ms := by
  simp only [eval_append,eval_center,center_code,base_code,Packed.totalCode,fold_add,Int.cast_id]
  congr 1
  induction ms with
  | nil => rfl
  | cons m ms ih => simpa [moveTerms,Move.code_terms] using congrArg (eval m.terms (fun j => (Packed.place j:ℤ)) + ·) ih

/-- The arithmetic checked on a branch is an upper bound on the original fine-lag coefficients. -/
theorem program_upper {base : Array ℤ} {l u P : ℕ} {ms : List Move} (cost branch : ℤ)
    (hr : ms.all (Move.inRange P) = true) (hP : P < base.size) (h24 : 24 ≤ base.size)
    (hsize : Packed.sizeBound base l u ms < Packed.bias)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hm : ∀ m ∈ ms, 0 ≤ eval m.terms x) :
    (cost:ℝ) + branch + eval (baseTerms base.toList) x + ((l:ℝ)-u)*centerValue x ≤
      (Packed.checkedBound base cost l u branch ms : ℝ) := by
  have H := Terms.packed_upper _ base.size (fit_entire hr hP h24 (l := l) (u := u)) ((size_entire base l u ms).trans_lt hsize) x hx
  rw [code_entire] at H
  simp only [eval_append,eval_center,Int.cast_sub,Int.cast_natCast] at H
  have nonneg (ss : List Move) (hh : ∀ m ∈ ss, 0 ≤ eval m.terms x) : 0 ≤ eval (moveTerms ss) x := by
    induction ss with
    | nil => simp [moveTerms,eval]
    | cons m ms ih =>
      simpa [moveTerms] using add_nonneg (hh m List.mem_cons_self) (ih (fun k hk => hh k (List.mem_cons_of_mem _ hk)))
  have hn := nonneg ms hm
  simp only [Packed.checkedBound,Int.cast_add]; linarith

end MinimumOverlap.Certificate.Dual
