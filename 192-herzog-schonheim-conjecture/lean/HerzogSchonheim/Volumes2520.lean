module

public import HerzogSchonheim.List2520
public import HerzogSchonheim.PsiTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact prices for orders in the seven-letter action -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Finset
open scoped Classical

def tag (s : ℕ) := if 5 ∣ s ∨ 7 ∣ s then s * 2 else s
def apart7 (s t : ℕ) : Prop := s ≠ t ∧ (s = 5 ∨ t = 5 ∨ (¬tag s ∣ tag t ∧ ¬tag t ∣ tag s))
instance (s t : ℕ) : Decidable (apart7 s t) := by unfold apart7;infer_instance

def chains : List ℕ → List (List ℕ)
  | [] => [[]]
  | i::l =>
    let t := chains l
    t ++ (t.filter fun S => decide (∀ j ∈ S, apart7 i j)).map (i :: ·)

def labels (l : List ℕ) := l.map fun i => (2520/i)*2

noncomputable def volume (l : List ℕ) := (5040:ℚ) * Psi.valueList (labels l) 1

noncomputable def target (l : List ℕ) : ℚ := (2 * volume l + volume (l.erase 5))/3

def tested (l : List ℕ) : Prop :=
  Psi.checkList (labels l) 1 = true ∧ Psi.checkList (labels (l.erase 5)) 1 = true

noncomputable instance (l : List ℕ) : Decidable (tested l) := by unfold tested;infer_instance

def boundary (a b : ℕ) : Prop := 0 < 2520/a ∧ 2520/b ∣ 2*(2520/a) ∧
  moved true (2520/b) ≤ moved true (2520/a)
noncomputable instance (a b : ℕ) : Decidable (boundary a b) := by unfold boundary;infer_instance

set_option maxHeartbeats 5000000 in
theorem relations : ∀ a ∈ orders, ∀ b ∈ orders, tag a ∣ tag b → boundary a b := by decide +kernel

theorem implies {a b : ℕ} (ha : a ∈ orders) (hb : b ∈ orders) (h : tag a ∣ tag b) (n : ℕ) :
    Implies (psi n) (2520/a) (2520/b) :=
  let hc := relations a ha b hb h
  psi_implies n hc.1 hc.2.1 hc.2.2

theorem size_degree (A : Subgroup Alt7) : 2520 / Nat.card A = A.index := by
  have he : A.index * Nat.card A = 2520 := A.index_mul_card.trans seven_card
  calc
    _ = A.index * Nat.card A / Nat.card A := congrArg (· / Nat.card A) he.symm
    _ = _ := Nat.mul_div_cancel _ Nat.card_pos

theorem volume_psi {n : ℕ} (hn : 0 < n) (hp : 5040 ∣ n)
    {I : Type*} {T : Finset I} {H : I → Subgroup Alt7}
    (l : List ℕ) (hl : l.toFinset = T.image fun i => Nat.card (H i))
    (ht : Psi.checkList (labels l) 1 = true) :
    (Nat.card Alt7:ℚ) * density (psi n) T (fun i => (H i).index) = volume l := by
  have hc := (psi_scheme hn ((by decide : 70 ∣ 5040).trans hp)).1
  have hd (i : I) : (H i).index * 2 ∣ n :=
    (mul_dvd_mul_right ((H i).index_dvd_card.trans (dvd_of_eq seven_card)) 2).trans hp
  have he (d : ℕ) : d ∈ (labels l).toFinset ↔ ∃ i ∈ T, (H i).index * 2 = d := by
    rw [List.mem_toFinset,labels,List.mem_map]
    have hk (a : ℕ) : a ∈ l ↔ ∃ i ∈ T, Nat.card (H i) = a := by
      rw [← List.mem_toFinset,hl,mem_image]
    simp only [hk,exists_exists_and_eq_and,size_degree]
  have hdiv (d : ℕ) (h : d ∈ labels l) : d ∣ n := by
    obtain ⟨i,_,rfl⟩ := (he d).mp (List.mem_toFinset.mpr h)
    exact hd _
  have hu : density (psi n) (labels l).toFinset id =
      density (psi n) T (fun i => (H i).index * 2) := by
    simp only [density,he,id_eq,exists_exists_and_eq_and]
  have hs := hc.2 _ ((by decide : 2 ∣ 5040).trans hp)
  rw [volume,← Psi.psi_table hc _ hdiv ht,hu,density_shift (psi n) T
    (fun i => (H i).index) (by decide : 0 < 2)
    (fun i _ => ⟨Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite,(hc.2 _ (hd i)).1⟩)
    hs.1,hs.2,seven_card]
  norm_num
  ring

end HerzogSchonheim.Exponents.Alt7
