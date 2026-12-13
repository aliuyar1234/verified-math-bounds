module

public import HerzogSchonheim.SevenCatalog

/-! # From representatives to lists covering all subgroups

Each row holds the group elements in one subgroup. The two transition
tables give the row reached by conjugation by each generator.
-/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def get12 (x i : ℕ) := Nat.shiftRight x (12*i) % 4096

def unpack (x : ℕ) : ℕ → Row
  | 0 => []
  | k+1 => get12 x k :: unpack x k

theorem unpack_length (x n : ℕ) : (unpack x n).length = n := by
  induction n <;> simp_all [unpack]

structure Book where
  width : ℕ
  count : ℕ
  cells : ℕ
  slots : ℕ
  columns : ℕ

namespace Book

def row (T : Book) (i : ℕ) := unpack (Nat.shiftRight T.cells (12*T.width*i)) T.width

def column (T : Book) (x : ℕ) :=
  Nat.shiftRight T.columns (T.count * get12 T.slots x) % 2^T.count

def anchor (T : Book) (L : Rows) : Bool :=
  L.all fun l => (List.range L.length).any fun i =>
    Nat.blt i T.count && l.all fun x => (T.row i).contains x

def transfer (T : Book) (f : ℕ → ℕ) (next : ℕ) (i : ℕ) : Bool :=
  let j := get12 next i
  Nat.blt j T.count && (T.row i).all fun x => (T.row j).contains (f x)

def direct (T : Book) (i : ℕ) : Bool :=
  (T.row i).all fun x => Nat.blt x 2520 && (T.column x).testBit i

def Covers (T : Book) (n : ℕ) : Prop :=
  T.width = n ∧ (∀ H : Subgroup Alt7, Nat.card H = n →
    ∃ i < T.count, ∀ x ∈ H, idx x ∈ T.row i) ∧
  ∀ i < T.count, ∀ x ∈ T.row i, (T.column x).testBit i

variable {T : Book} {n : ℕ}

def Trans (T : Book) (g : Alt7) :=
  ∀ i < T.count, ∃ j < T.count, ∀ x : Alt7, idx x ∈ T.row i → idx (g*x*g⁻¹) ∈ T.row j

theorem trans_mul {a b : Alt7} (ha : T.Trans a) (hb : T.Trans b) : T.Trans (a*b) := by
  intro i hi
  obtain ⟨j,hj,h⟩ := hb i hi
  obtain ⟨k,hk,h'⟩ := ha j hj
  refine ⟨k,hk,fun x hx => ?_⟩
  simpa only [mul_inv_rev,mul_assoc] using h' _ (h x hx)

def fast (a : ℕ) (u : ℕ) := every 2520 fun x => Nat.beq (get12 u x) (turn a x)

theorem trans_of_check {a : Alt7} {u t : ℕ} (h : fast (idx a) u)
    (ht : every T.count (T.transfer (get12 u) t)) : T.Trans a := by
  intro i hi
  have hh := (every_iff _ _).mp ht _ hi
  simp only [transfer,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,List.contains_iff_mem] at hh
  refine ⟨_,hh.1,fun x hx => ?_⟩
  have he := (every_iff _ _).mp h _ (idx_lt x)
  rw [Nat.beq_eq] at he
  rw [idx_turn,← he]
  exact hh.2 _ hx

theorem covers {L : Rows} (hp : Reps n L) (hw : T.width = n)
    (ha : T.anchor L) (hf : T.Trans five) (hs : T.Trans seven)
    (hd : every T.count T.direct) : T.Covers n := by
  refine ⟨hw,?_,?_⟩
  · have hh : ∀ a, T.Trans a := generated _ (fun i hi => ⟨i,hi,fun x hx => by simpa⟩)
      (fun _ h => trans_mul h hf) (fun _ h => trans_mul h hs)
    intro H hH
    obtain ⟨g,l,hl,h⟩ := hp H hH
    have hu := List.all_eq_true.mp ha _ hl
    simp only [List.any_eq_true,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,
      List.contains_iff_mem] at hu
    obtain ⟨i,_,hi,he⟩ := hu
    obtain ⟨j,hj,hk⟩ := hh g⁻¹ i hi
    refine ⟨j,hj,fun x hx => ?_⟩
    simpa [mul_assoc] using hk _ (he _ (h _ hx))
  intro i hi x hx
  have hh := List.all_eq_true.mp ((every_iff _ _).mp hd i hi) x hx
  exact ((Bool.and_eq_true _ _).mp hh).2

end Book
end HerzogSchonheim.Exponents.Alt7
