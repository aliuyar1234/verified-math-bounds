module

public import HerzogSchonheim.Antichain
public import HerzogSchonheim.Shifted
public import HerzogSchonheim.Reduction
public import HerzogSchonheim.WeightedSolvable

/-! # The finite tests for the simple factors of orders 60 and 168 -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
universe u v

def deg60 : Finset ℕ := {5,6,10,12,15,20,30,60}
def deg168 : Finset ℕ := {7,8,14,21,24,28,42,56,84,168}

def enc (p d : ℕ) := if p ∣ d then d * 2 else d

set_option maxHeartbeats 2000000 in
theorem table60 : smallTable 60 deg60 (enc 5) := by
  unfold smallTable goodDrop apart deg60 enc
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem table168 : smallTable 168 deg168 (enc 7) := by
  unfold smallTable goodDrop apart deg168 enc
  decide +kernel

variable {G : Type u} [Group G] [Fintype G] {c : Box} {n : ℕ}

theorem order60 (hG : Nat.card G = 60) (hmin : MinFive G)
    (hc : Scheme c (Nat.card G)) (h : Implies c 15 6 ∧ Implies c 30 12) :
    Comparison.{u,v} c (fun _ : Subgroup G => 1) := by
  refine small_comparison.{u,v} hc (L := deg60) (f := enc 5) ?_ ?_ (by rw [hG];exact table60)
  · intro A ha
    have hd := A.index_dvd_card
    rw [hG] at hd
    have hu : ∀ i ∈ Icc 5 60, i ∣ 60 → i ∈ deg60 := by unfold deg60;decide
    exact hu _ (mem_Icc.mpr ⟨hmin A ha,Nat.le_of_dvd (by decide) hd⟩) hd
  intro a ha b hb he
  have hh : ∀ a ∈ deg60, ∀ b ∈ deg60, enc 5 a ∣ enc 5 b →
      (0 < a ∧ 0 < b ∧ a ∣ b) ∨ (a = 6 ∧ b = 15) ∨ (a = 12 ∧ b = 30) := by
    unfold deg60 enc; decide +kernel
  rcases hh a ha b hb he with ⟨h1,h2,h3⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fun x => pass_dvd h1 h2 h3 x
  · exact h.1
  exact h.2

theorem theta60 (hG : Nat.card G = 60) (hmin : MinFive G) (hn : 0 < n) (hd : 60 ∣ n) :
    Comparison.{u,v} (theta n) (fun _ : Subgroup G => 1) :=
  order60 hG hmin ((theta_scheme hn (dvd_trans (by decide) hd)).1.of_dvd (by rwa [hG]))
    (shifted_five n).1

theorem psi60 (hG : Nat.card G = 60) (hmin : MinFive G) (hn : 0 < n) (hd : 60 ∣ n)
    (h7 : 70 ∣ n) : Comparison.{u,v} (psi n) (fun _ : Subgroup G => 1) :=
  order60 hG hmin ((psi_scheme hn h7).1.of_dvd (by rwa [hG])) (shifted_five n).2

theorem psi168 (hG : Nat.card G = 168) (hlist : ∀ A : Subgroup G, A ≠ ⊤ → A.index ∈ deg168)
    (hn : 0 < n) (hd : 168 ∣ n) (h7 : 70 ∣ n) :
    Comparison.{u,v} (psi n) (fun _ : Subgroup G => 1) := by
  refine small_comparison.{u,v} ((psi_scheme hn h7).1.of_dvd (by rwa [hG] : Nat.card G ∣ n))
    hlist (f := enc 7) ?_ (by rw [hG];exact table168)
  intro a ha b hb he
  have hh : ∀ a ∈ deg168, ∀ b ∈ deg168, enc 7 a ∣ enc 7 b →
      (0 < a ∧ 0 < b ∧ a ∣ b) ∨ (a = 8 ∧ b = 28) ∨ (a = 8 ∧ b = 84) ∨ (a = 24 ∧ b = 84) := by
    unfold deg168 enc; decide +kernel
  rcases hh a ha b hb he with ⟨h1,h2,h3⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fun x => pass_dvd h1 h2 h3 x
  · exact (shifted_seven n).1
  · exact (shifted_seven n).2.1
  exact (shifted_seven n).2.2

end HerzogSchonheim.Exponents
