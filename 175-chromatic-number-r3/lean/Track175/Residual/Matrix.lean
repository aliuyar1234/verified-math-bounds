module

public import Track175.Residual.Test
public import Track175.PSD

@[expose] public section

namespace Track175.Words
open Elimination

/-- Each upper triangle entry has two endpoint contributions and a
packed prefix containing the interior cosines. -/
structure Prefix where
  even : ℤ
  odd : ℤ
  digits : ℕ
  deriving DecidableEq

def prefixWord (z : ℤ) := ((z + 2^160*(unitWord 1200:ℤ)) % (B:ℤ)^1200).toNat

def Prefix.read (h : Prefix) (l : ℕ) : ℤ :=
  (↑((h.digits >>> (192*l)) % B) - 2^160) + S * (if l%2 = 0 then h.even else h.odd)

def Prefix.base (h : Prefix) (l : ℕ) : ℤ :=
  S * (if l%2 = 0 then h.even else h.odd)

def matrixRow (a : ℤ) (read : Prefix → ℤ) (v b : List ℤ) (hs : List Prefix) : List ℤ :=
  let vs := List.zipWith (fun x y => (x-y)*(2*S)) v b
  match vs, hs with
  | x :: xs, q :: qs =>
    (x + a + 2*read q) :: List.zipWith (fun y p => y + read p) xs qs
  | _, _ => []

def matrix (read : Prefix → ℤ) (v b : Rows) (d : List ℤ) (p : List (List Prefix)) : Rows :=
  List.zipWith (fun r q => matrixRow r.1 read q.1 q.2 r.2)
    (List.zip d p) (List.zip v b)

def testRange (f : ℕ → Rows) (start count : ℕ) :=
  (List.range count).all (fun i => check 18 1 (f (start+i)))

theorem of_range {f : ℕ → Rows} {start count : ℕ} (ht : testRange f start count)
    {l : ℕ} (h : start ≤ l) (h' : l < start + count) : PSD (f l) := by
  have he := List.all_eq_true.mp ht (l-start) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le h] at he
  exact check_correct (by decide : (0:ℤ) < 1) he

end Track175.Words
