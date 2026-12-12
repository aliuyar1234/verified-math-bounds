import ES7.Ranks

/-! Interpretation of the fixed horizontal order for the high-count cases.
Incoming witnesses use the selection with its ordinary points, outgoing
witnesses use all projected points. -/
noncomputable section
namespace ES7
open Finset Frame

structure Fixed (m : ℕ) where
  S : Finset Point
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  V : Finset ℝ
  sub : V ⊆ F.Q
  p : ℕ → ℝ
  mem : ∀ i, i < 27 → p i ∈ V
  ord : ∀ i j, i < j → j < 27 → p i < p j
  cups : ∀ i j k, i < j → j < k → k < 27 →
    (k ≤ 4 ∨ (m ≤ i+1 ∧ k < m+5) ∨ (21 ≤ i) ∨ (m = 14 ∧ 19 ≤ i ∧ k ≤ 21)) →
    F.turn true (p i) (p j) (p k)
  noCore : ∀ i j, i < j → j < m → ¬ F.inc V true 4 (p i) (p j)
  noEndCap : ∀ i j, i < j → (j < m ∨ m+5 ≤ j ∧ j ≤ 21) → ¬ F.inc V false 3 (p i) (p j)
  endExt : ∀ i j, i < j → (j < m ∨ m+5 ≤ j ∧ j ≤ 21) → F.out F.Q false 1 (p i) (p j)
  highCap : ∀ i j, 4 ≤ i → i < j → j < m → F.inc V false 1 (p i) (p j)
  special : ∀ i j, m+5 ≤ i → i < 21 → i < j → j < 27 → ¬ F.out F.Q false 2 (p i) (p j)

namespace Fixed
variable {m : ℕ} (D : Fixed m)

def T (i j k : ℕ) := D.F.turn true (D.p i) (D.p j) (D.p k)
def I (c : Bool) (i j r : ℕ) := D.F.inc D.V c r (D.p i) (D.p j)
def O (c : Bool) (i j r : ℕ) := D.F.out D.F.Q c r (D.p i) (D.p j)
def E (c : Bool) (i l : ℕ) := ∃ x y, D.F.Path4 c (D.p i) x y (D.p l)
def A (c : Bool) (i j k : ℕ) := ∃ x, D.F.Path4 c (D.p i) x (D.p j) (D.p k)
def B (i j k : ℕ) := ∃ x y, D.F.Path5 true (D.p i) x y (D.p j) (D.p k)
def C (i k : ℕ) := ∃ x y z u, D.F.Path6 true (D.p i) x y z u (D.p k)
def sign (c : Bool) (i j k : ℕ) := if c then D.T i j k else ¬ D.T i j k

theorem memQ (i : ℕ) (h : i < 27) : D.p i ∈ D.F.Q := D.sub (D.mem i h)

theorem read (c : Bool) (i j k : ℕ) (ij : i < j) (jk : j < k) (hk : k < 27) :
    D.sign c i j k → D.F.turn c (D.p i) (D.p j) (D.p k) := by
  cases c
  · intro hn
    exact (turn_cases D.gp true (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k hk)
      (D.ord i j ij (by omega)) (D.ord j k jk hk)).resolve_left hn
  exact id

theorem write (c : Bool) (i j k : ℕ) :
    D.F.turn c (D.p i) (D.p j) (D.p k) → D.sign c i j k := by
  cases c
  · exact fun h => h.flip
  exact id

theorem growI (c : Bool) (i j k r : ℕ) (h : decide (i < j ∧ j < k ∧ k < 27) = true)
    (t : D.sign c i j k) (u : D.I c i j r) : D.I c j k (r+1) := by
  obtain ⟨ij,jk,hk⟩ := of_decide_eq_true h
  exact inc.next u (D.mem _ (by omega)) (D.ord _ _ ij (by omega)) (D.read c i j k ij jk hk t)

theorem growO (c : Bool) (i j k r : ℕ) (h : decide (i < j ∧ j < k ∧ k < 27) = true)
    (t : D.sign c i j k) (u : D.O c j k r) : D.O c i j (r+1) := by
  obtain ⟨ij,jk,hk⟩ := of_decide_eq_true h
  exact out.next u (D.memQ _ hk) (D.ord _ _ jk hk) (D.read c i j k ij jk hk t)

theorem raiseI (c : Bool) (i j k r : ℕ) (h : decide (i < j ∧ j < k ∧ k < 27) = true)
    (t : D.sign c i j k) (u : D.I c i j r) : D.I c i k r := by
  obtain ⟨ij,jk,hk⟩ := of_decide_eq_true h
  exact inc.raise u D.sub (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k hk)
    (D.ord _ _ ij (by omega)) (D.ord _ _ jk hk) (D.read c i j k ij jk hk t)

theorem lowerI (c : Bool) (i j k r : ℕ) (h : decide (i < j ∧ j < k ∧ k < 27) = true)
    (t : D.sign (!c) i j k) (u : D.I c i k r) : D.I c i j r := by
  obtain ⟨ij,jk,hk⟩ := of_decide_eq_true h
  exact inc.lower u D.gp D.sub (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k hk)
    (D.ord _ _ ij (by omega)) (D.ord _ _ jk hk) (D.read (!c) i j k ij jk hk t)

theorem raiseO (c : Bool) (i j k r : ℕ) (h : decide (i < j ∧ j < k ∧ k < 27) = true)
    (t : D.sign c i j k) (u : D.O c j k r) : D.O c i k r := by
  obtain ⟨ij,jk,hk⟩ := of_decide_eq_true h
  exact out.raise u Subset.rfl (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k hk)
    (D.ord _ _ ij (by omega)) (D.ord _ _ jk hk) (D.read c i j k ij jk hk t)

theorem lowerO (c : Bool) (i j k r : ℕ) (h : decide (i < j ∧ j < k ∧ k < 27) = true)
    (t : D.sign (!c) i j k) (u : D.O c i k r) : D.O c j k r := by
  obtain ⟨ij,jk,hk⟩ := of_decide_eq_true h
  exact out.lower u D.gp Subset.rfl (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k hk)
    (D.ord _ _ ij (by omega)) (D.ord _ _ jk hk) (D.read (!c) i j k ij jk hk t)

theorem limit (c : Bool) (i j r s : ℕ)
    (h : decide (i < j ∧ j < 27 ∧ r+s = (if c then 5 else 4)) = true)
    (u : D.I c i j r) (v : D.O c i j s) : False := by
  obtain ⟨ij,hj,e⟩ := of_decide_eq_true h
  have hh := glue (inc.widen u D.sub) v Subset.rfl
    (D.memQ _ (ij.trans hj)) (D.memQ _ hj) (D.ord _ _ ij hj)
  rw [e] at hh
  cases c
  · exact no_six_cap D.avoid Subset.rfl hh
  exact no_seven D.avoid Subset.rfl hh

theorem downI (c : Bool) (i j r : ℕ) (u : D.I c i j (r+1)) : D.I c i j r := inc.shrink u
theorem downO (c : Bool) (i j r : ℕ) (u : D.O c i j (r+1)) : D.O c i j r := out.shrink u
theorem baseI (c : Bool) (i j : ℕ) : D.I c i j 0 := inc.zero
theorem baseO (c : Bool) (i j : ℕ) : D.O c i j 0 := out.zero

theorem triple (i j k : ℕ) (h : decide (i < j ∧ j < k ∧ k < 27 ∧
    (k ≤ 4 ∨ (m ≤ i+1 ∧ k < m+5) ∨ (21 ≤ i) ∨ (m = 14 ∧ 19 ≤ i ∧ k ≤ 21))) = true) :
    D.T i j k := by
  obtain ⟨ij,jk,hk,h'⟩ := of_decide_eq_true h
  exact D.cups i j k ij jk hk h'

theorem core (i j : ℕ) (h : decide (i < j ∧ j < m) = true) : ¬ D.I true i j 4 := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact D.noCore i j a b

theorem cap (i j : ℕ) (h : decide (i < j ∧ (j < m ∨ m+5 ≤ j ∧ j ≤ 21)) = true) :
    ¬ D.I false i j 3 := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact D.noEndCap i j a b

theorem ext (i j : ℕ) (h : decide (i < j ∧ (j < m ∨ m+5 ≤ j ∧ j ≤ 21)) = true) :
    D.O false i j 1 := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact D.endExt i j a b

theorem high (i j : ℕ) (h : decide (4 ≤ i ∧ i < j ∧ j < m) = true) : D.I false i j 1 := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  exact D.highCap i j a b c

theorem spec (i j : ℕ) (h : decide (m+5 ≤ i ∧ i < 21 ∧ i < j ∧ j < 27) = true) :
    ¬ D.O false i j 2 := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true h
  exact D.special i j a b c d

end Fixed
end ES7
