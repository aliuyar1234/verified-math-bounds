module

public import HerzogSchonheim.ThreeFour
public import HerzogSchonheim.SmallTables

/-! # Check every antichain of the order-360 index list -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset

def deg360 : List ℕ := [6,10,15,20,30,36,40,45,60,72,90,120,180,360]

instance (a b : ℕ) : Decidable (apart (enc 5) a b) := by unfold apart;infer_instance

def gather : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | i::l =>
    let t := gather l
    t ++ (t.filter fun S => decide (∀ j ∈ S, apart (enc 5) i j)).map (insert i)

theorem mem_gather (l : List ℕ) (D : Finset ℕ)
    (hl : ∀ i ∈ D, i ∈ l) (ha : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → apart (enc 5) i j) :
    D ∈ gather l := by
  induction l generalizing D with
  | nil =>
    have he : D = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa using hl)
    simp [he,gather]
  | cons i l ih =>
    rw [gather]
    apply List.mem_append.mpr
    by_cases hi : i ∈ D
    · right
      refine List.mem_map.mpr ⟨D.erase i,List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,insert_erase hi⟩
      · exact ih _ (fun j hj => (List.mem_cons.mp (hl j (mem_of_mem_erase hj))).resolve_left
          (mem_erase.mp hj).1) (fun j hj k hk => ha j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
      exact fun j hj => ha i hi j (mem_of_mem_erase hj) (Ne.symm (mem_erase.mp hj).1)
    left
    exact ih _ (fun j hj => (List.mem_cons.mp (hl j hj)).resolve_left fun e => hi (e ▸ hj)) ha

def easy360 (S : Finset ℕ) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S.erase i, ∃ u ∈ deg360, u ∣ 360 ∧ enc 5 i ∣ enc 5 u ∧ enc 5 j ∣ enc 5 u ∧
    (∑ k ∈ S.erase i, 360 / i.lcm k) ≤ 360 / u

def hard360 (S : Finset ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, Piece.Shape (360/a) (360/b) (360/d) ∧
    (S = {a,b,d} ∨ ∃ e ∈ S, S = {a,b,d,e} ∧ 360/d ≠ 10 ∧ (360/e = 5 ∨ 360/e = 10) ∧
      ∃ u ∈ deg360, u ∣ 360 ∧ enc 5 e ∣ enc 5 u ∧
        (enc 5 a ∣ enc 5 u ∨ enc 5 b ∣ enc 5 u ∨ enc 5 d ∣ enc 5 u) ∧
        2*((360/e)/5) ≤ 360/u)

instance (S : Finset ℕ) : Decidable (easy360 S) := by unfold easy360;infer_instance
instance (S : Finset ℕ) : Decidable (hard360 S) := by unfold hard360 Piece.Shape;infer_instance

set_option maxHeartbeats 6000000 in
theorem table360 : ∀ S ∈ gather deg360, S.card ≤ 1 ∨ easy360 S ∨ hard360 S := by
  decide +kernel

theorem links360 : ∀ a ∈ deg360, ∀ b ∈ deg360, enc 5 a ∣ enc 5 b →
    (0 < a ∧ 0 < b ∧ a ∣ b) ∨ (a = 6 ∧ b = 15) ∨ (a = 6 ∧ b = 45) ∨
    (a = 36 ∧ b = 90) ∨ (a = 72 ∧ b = 180) := by decide +kernel

end HerzogSchonheim.Exponents
