module

public import Track175.Residual.Bill

@[expose] public section

/-! Relate the integral upper triangles to their real quadratic forms. -/
namespace Track175.Words
open Elimination
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def positions (i : ℕ) : ℕ → List Entry → Bool
  | _, [] => true
  | j, c::cs => decide (c.i = i ∧ c.j = j) && positions i (j+1) cs

def shape : ℕ → Rows → Rows → List (List Entry) → Bool
  | _, _, _, [] => true
  | i, v::vs, b::bs, t::ts =>
      decide (0 < t.length ∧ t.length ≤ v.length ∧ t.length ≤ b.length) &&
      positions i i t && shape (i+1) vs bs ts
  | _, _, _, _ => false

def diagList (f : ℕ → ℤ) (i n : ℕ) := (List.range' i n).map f

noncomputable section

def offset (i : ℕ) (x : Vector) : Vector := fun j => x (i+j)

theorem drop_offset (i : ℕ) (x : Vector) : drop (offset i x) = offset (i+1) x := by
  funext j
  simp only [drop,offset]
  congr 1; omega

def off (r : Prefix → ℤ) (zs : List ℤ) (cs : List Entry) :=
  List.zipWith (fun y p => y+r p) zs (cs.map Entry.prefixData)

def summand (r : Prefix → ℤ) (x : Vector) (c : Entry) :=
  2 * (r c.prefixData:ℝ) * x c.i * x c.j

theorem off_eq {i j : ℕ} {zs : List ℤ} {cs : List Entry} (hp : positions i j cs)
    (hs : cs.length ≤ zs.length) (r : Prefix → ℤ) (x : Vector) :
    2*x i * dot (off r zs cs) (offset j x) =
    2*x i * dot (off (fun _ => 0) zs cs) (offset j x) + (cs.map (summand r x)).sum := by
  induction cs generalizing j zs with
  | nil => simp [off]
  | cons c cs ih =>
    cases zs with
    | nil => simp at hs
    | cons z zs =>
      simp only [positions, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨hc,hd⟩,ht⟩ := hp
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hs
      have hh := ih ht hs
      simp only [off, List.map_cons, List.zipWith_cons_cons, dot, drop_offset,
        List.sum_cons, Int.cast_add, Int.cast_zero, summand, hc, hd,
        show offset j x 0 = x j by rfl]
      simp only [off] at hh
      linarith only [hh]

theorem expansion {i : ℕ} {vs bs : Rows} {ts : List (List Entry)} (h : shape i vs bs ts)
    (r : Prefix → ℤ) (f : ℕ → ℤ) (x : Vector) :
    quad (matrix r vs bs (diagList f i ts.length) (ts.map (List.map Entry.prefixData))) (offset i x) =
    quad (matrix (fun _ => 0) vs bs (diagList (fun _ => 0) i ts.length)
      (ts.map (List.map Entry.prefixData))) (offset i x) +
    (∑ k ∈ Finset.range ts.length, (f (i+k):ℝ)*x (i+k)^2) +
    (ts.flatten.map (summand r x)).sum := by
  induction ts generalizing vs bs i with
  | nil => simp [matrix, diagList]
  | cons t ts ih =>
    cases vs with
    | nil => simp [shape] at h
    | cons v vs =>
      cases bs with
      | nil => simp [shape] at h
      | cons b bs =>
        simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hp,hv,hb⟩,ht⟩,hh⟩ := h
        have hrec := ih hh
        cases t with
        | nil => simp at hp
        | cons c cs =>
          cases v with
          | nil => simp at hv
          | cons a v =>
            cases b with
            | nil => simp at hb
            | cons d b =>
              simp only [positions, Bool.and_eq_true, decide_eq_true_eq] at ht
              obtain ⟨⟨hi,hj⟩,ht⟩ := ht
              have hc : cs.length ≤ (List.zipWith (fun z w : ℤ => (z-w)*(2*S)) v b).length := by
                simp only [List.length_cons,Nat.succ_le_succ_iff] at hv hb
                rw [List.length_zipWith]
                exact le_min hv hb
              have ho := off_eq ht hc r x
              rw [List.length_cons, Finset.sum_range_succ']
              simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
                List.sum_cons, diagList, List.range'_succ, matrix, List.zip_cons_cons,
                List.zipWith_cons_cons, matrixRow, quad, drop_offset,
                show offset i x 0 = x i by rfl, Int.cast_add, Int.cast_mul, Int.cast_zero,
                Int.cast_ofNat, Nat.add_zero, summand, hi, hj]
              simp only [matrix, matrixRow, diagList, Nat.add_assoc, add_comm 1] at hrec
              simp only [off] at ho
              linarith only [ho,hrec]

end
end Track175.Words
