module

public import HerzogSchonheim.SevenBits
public import HerzogSchonheim.SevenShifts

/-! # Normalizing a coset of prime order -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup MulAction
open scoped Classical Pointwise

variable {A B C D : Piece Alt7} {p a b d : ℕ} {S T : Book} {z : Alt7} {f : ℕ → ℕ → ℕ}

def Along (D : Piece Alt7) (g z : Alt7) (p : ℕ) :=
  ∀ x ∈ D.set, ∀ y ∈ D.set, x ≠ y →
    ∃ u ∈ List.range (p-1), offset g x y = z^(u+1)

theorem align (hp : p = 5 ∨ p = 7) (hz : orderOf z = p) (hD : D.size = p) :
    ∃ g : Alt7, Along D g z p := by
  have : Fact p.Prime := ⟨by rcases hp with rfl|rfl <;> decide⟩
  have hc : p ^ (Nat.card Alt7).factorization p = p := by
    rw [seven_card]
    rcases hp with rfl|rfl <;> decide +kernel
  let P : Sylow p Alt7 := Sylow.ofCard D.group (hD.trans hc.symm)
  let Q : Sylow p Alt7 := Sylow.ofCard (zpowers z) (by rw [Nat.card_zpowers,hz,hc])
  obtain ⟨g,hg⟩ := exists_smul_eq Alt7 P Q
  refine ⟨g,?_⟩
  intro x hx y hy hne
  have hu : y⁻¹*x ∈ D.group :=
    (mem_leftCoset_iff _).mp ((Piece.translate hy) ▸ hx : x ∈ y • (D.group : Set Alt7))
  have hk : offset g x y ∈ zpowers z := by
    change offset g x y ∈ (Q : Subgroup Alt7)
    rw [← hg]
    exact ⟨_,hu,rfl⟩
  obtain ⟨u,hu',he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hk)
  rw [Finset.mem_range,hz] at hu'
  cases u with
  | zero =>
    rw [pow_zero] at he
    have hh : y⁻¹*x = 1 := (MulAut.conj g).injective (he.symm.trans (map_one _).symm)
    exact False.elim (hne (inv_mul_eq_one.mp hh).symm)
  | succ u => exact ⟨u,List.mem_range.mpr (by omega),he.symm⟩

def apart (p : ℕ) (f : ℕ → ℕ → ℕ) (S T : Book) (d : ℕ) : Bool :=
  (List.range (p-1)).all fun u => every S.count fun i => Nat.beq (hits S T (f u) d i) 0

def Separate (p : ℕ) (A B : Piece Alt7) : Prop :=
  ∀ D : Piece Alt7, D.size = p → ∀ x ∈ D.set, x ∈ A.set → ∀ y ∈ D.set, y ∈ B.set → x = y

theorem separate (hp : p = 5 ∨ p = 7) (hz : orderOf z = p) (hf : Shifted z p f)
    (hs : S.Covers a) (ht : T.Covers b) (h : apart p f S T d)
    (ha : A.size = a) (hb : B.size = b) (hd : d ≤ A.meet B) : Separate p A B := by
  intro D hD x hx hx' y hy hy'
  by_contra he
  obtain ⟨g,hg⟩ := align hp hz hD
  obtain ⟨u,hu,he⟩ := hg x hx y hy he
  obtain ⟨i,hi⟩ := listing hs ha g
  obtain ⟨j,hj⟩ := listing ht hb g
  have hv := hits_bit ht hi hj hx' hy' hd (f := f u) (by rw [he];exact hf _ hu)
  have hc := (every_iff _ _).mp (List.all_eq_true.mp h _ hu) i hi.1
  rw [Nat.beq_eq] at hc
  simp [hc] at hv

end HerzogSchonheim.Exponents.Alt7
