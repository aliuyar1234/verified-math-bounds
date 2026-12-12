import Rota.TwoGates
import Rota.Sparse

/-! Interpretation of the counters and the sorted row profile. -/
namespace Rota.Fifteen.Two
open Set Initial

open scoped Classical
noncomputable def wt (P : Prop) := if P then 1 else 0
noncomputable def tally (P : Color → Prop) := {i | P i}.ncard
noncomputable def total (a b c d e : Prop) := wt a + wt b + wt c + wt d + wt e
noncomputable def score (a b c d : Prop) := 8 * wt a + 4 * wt b + 2 * wt c + wt d

theorem tally_eq (P : Color → Prop) : tally P = total (P 0) (P 1) (P 2) (P 3) (P 4) := by
  let t := Finset.univ.filter P
  have eq : (t : Set Color) = {i | P i} := by ext; simp [t]
  rw [tally,← eq,ncard_coe_finset]
  unfold t
  rw [Finset.card_filter]
  simp [Color,Fin.sum_univ_succ,total,wt,Nat.add_assoc,-Finset.sum_boole]

theorem total_le (a b c d e : Prop) : total a b c d e ≤ 5 := by
  unfold total wt
  split_ifs <;> omega

theorem compare {a b c d A B C D : Prop} (h : score A B C D ≤ score a b c d) :
    (A → a) ∧ ((a → A) → B → b) ∧ ((a → A) → (b → B) → C → c) ∧
    ((a → A) → (b → B) → (c → C) → D → d) := by
  unfold score wt at h
  grind

def dy (I : Test) (i : Color) := I (31 ^^^ bit i.val)
def dz (I : Test) (i : Color) := I (31744 ^^^ bit (10+i.val))
def ob (I : Test) (s : Nat) (i : Color) := I (s ||| bit (5+i.val))
def oz (I : Test) (s : Nat) (i : Color) := I (s ||| bit (10+i.val))
noncomputable def weight (I : Test) (i : Color) :=
  score (dy I i) (dz I i) (ob I 30 i) (oz I 30 i)

structure Conditions (I : Test) : Prop where
  y : ¬ I 31
  z : ¬ I 31744
  y0 : I 30
  y1 : I 29
  hyp : (∃ i, oz I 30 i) ∨ 3 ≤ tally (ob I 30)
  big : 2 ≤ tally (dz I)
  order : tally (dz I) ≤ tally (dy I)
  planes : ∀ i : Color, 2 ≤ i → dy I i ∨
    3 ≤ tally (ob I (30 ^^^ bit i.val)) ∨ 2 ≤ tally (oz I (30 ^^^ bit i.val))
  sort : Antitone (weight I)

theorem th4891 (a b c d e : Prop) :
    (¬ (¬ (d ∨ (c ∨ (b ∨ a))) ∨ ¬ e) ∨ (¬ (¬ (c ∨ (b ∨ a)) ∨ ¬ d) ∨ (¬ (¬ (b ∨ a) ∨ ¬ c) ∨ ¬ (¬ a ∨ ¬ b)))) ↔ 2 ≤ total a b c d e := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;>
    simp [total, wt, ha, hb, hc, hd, he]

theorem th4899 (a b c d e : Prop) :
    (¬ (¬ (¬ (¬ (c ∨ (b ∨ a)) ∨ ¬ d) ∨ (¬ (¬ (b ∨ a) ∨ ¬ c) ∨ ¬ (¬ a ∨ ¬ b))) ∨ ¬ e) ∨ (¬ (¬ (¬ (¬ (b ∨ a) ∨ ¬ c) ∨ ¬ (¬ a ∨ ¬ b)) ∨ ¬ d) ∨ ¬ (¬ c ∨ (¬ a ∨ ¬ b)))) ↔ 3 ≤ total a b c d e := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;>
    simp [total, wt, ha, hb, hc, hd, he]

theorem th4905 (a b c d e : Prop) :
    (¬ (¬ (¬ (¬ (¬ (¬ (b ∨ a) ∨ ¬ c) ∨ ¬ (¬ a ∨ ¬ b)) ∨ ¬ d) ∨ ¬ (¬ c ∨ (¬ a ∨ ¬ b))) ∨ ¬ e) ∨ ¬ (¬ d ∨ (¬ c ∨ (¬ a ∨ ¬ b)))) ↔ 4 ≤ total a b c d e := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;>
    simp [total, wt, ha, hb, hc, hd, he]

theorem th4907 (a b c d e : Prop) :
    (¬ (¬ e ∨ (¬ d ∨ (¬ c ∨ (¬ a ∨ ¬ b))))) ↔ 5 ≤ total a b c d e := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;>
    simp [total, wt, ha, hb, hc, hd, he]

theorem th4894 (a b c : Prop) :
    (c ∨ (a ∨ b)) ↔ 3 ≤ wt a + wt b + wt c + 2 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp [wt, ha, hb, hc]

theorem th4902 (a b c : Prop) :
    (¬ (¬ (a ∨ b) ∨ ¬ c) ∨ ¬ (¬ b ∨ ¬ a)) ↔ 4 ≤ wt a + wt b + wt c + 2 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp [wt, ha, hb, hc]

theorem th4906 (a b c : Prop) :
    (¬ (¬ c ∨ (¬ b ∨ ¬ a))) ↔ 5 ≤ wt a + wt b + wt c + 2 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp [wt, ha, hb, hc]
end Rota.Fifteen.Two
