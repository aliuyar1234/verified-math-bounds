import AmbidextrousSofa.CutEnergy

namespace AmbidextrousSofa.Ordered

/-- Twice the discrete Dirichlet energy used up to node k. -/
noncomputable def prefixEnergy (s v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => prefixEnergy s v k + (v (k+1)-v k)^2/(s (k+1)-s k)

theorem chord_cost {s v : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (ordered : ∀ i j, i < j → j ≤ b → s i < s j) :
    (v b-v a)^2/(s b-s a) ≤ prefixEnergy s v b-prefixEnergy s v a := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : a=k
    · subst k
      simp [prefixEnergy]
    · have hlt : a < k := by omega
      have h₁ := ih hlt (fun i j hij hj => ordered i j hij (Nat.le_succ_of_le hj))
      have h₂ := two_edge_energy (u:=v k-v a) (v:=v (k+1)-v k)
        (sub_pos.mpr (ordered a k hlt (Nat.le_succ _)))
        (sub_pos.mpr (ordered k (k+1) (Nat.lt_succ_self k) le_rfl))
      rw [show (v k-v a)+(v (k+1)-v k)=v (k+1)-v a by ring,
        show (s k-s a)+(s (k+1)-s k)=s (k+1)-s a by ring] at h₂
      rw [prefixEnergy]
      linarith only [h₁,h₂]

theorem prefixEnergy_mono {s v : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (ordered : ∀ i j, i < j → j ≤ b → s i < s j) :
    prefixEnergy s v a ≤ prefixEnergy s v b := by
  rcases hab.lt_or_eq with h | rfl
  · have hh := chord_cost (v:=v) h ordered
    have hn := div_nonneg (sq_nonneg (v b-v a)) (sub_nonneg.mpr (ordered a b h le_rfl).le)
    linarith
  · rfl

noncomputable def switchCosts {α : Type*} (cut : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | i::j::xs => cut i j + switchCosts cut (j::xs)

private theorem telescope_routes {α : Type*} (peak potential : α → ℝ) (cut : α → α → ℝ)
    (precedes : α → α → Prop) (bottom : ∀ i, peak i ≤ potential i)
    (step : ∀ i j, precedes i j → peak i ≤ cut i j+potential i-potential j)
    (i : α) (xs : List α) (ord : (i::xs).Pairwise precedes) :
    ((i::xs).map peak).sum ≤ switchCosts cut (i::xs)+potential i := by
  induction xs generalizing i with
  | nil => simpa [switchCosts] using bottom i
  | cons j xs ih =>
    have h := List.pairwise_cons.mp ord
    have hb := ih j h.2
    have ha := step i j (h.1 j (by simp))
    change peak i+((j::xs).map peak).sum ≤ cut i j+switchCosts cut (j::xs)+potential i
    linarith only [ha,hb]

/-- Every label has a negative and a positive slope node. The active labels
use strictly decreasing positive node indices. Node energies thus telescope. -/
theorem ordered_peak_costs {α : Type*} (s v : ℕ → ℝ) (n : ℕ)
    (neg pos : α → ℕ) (separated : ∀ i j, neg i < pos j)
    (bounded : ∀ i, pos i ≤ n) (ordered : ∀ i j, i < j → j ≤ n → s i < s j)
    (i : α) (xs : List α) (order : (i::xs).Pairwise (fun i j => pos j < pos i)) :
    let edge := fun a b => (v b-v a)^2/(s b-s a)
    ((i::xs).map (fun i => edge (neg i) (pos i))).sum ≤
      switchCosts (fun i j => edge (neg i) (pos j)) (i::xs) + prefixEnergy s v n := by
  let edge := fun a b => (v b-v a)^2/(s b-s a)
  let P := fun i => prefixEnergy s v (pos i)
  have interval (a b : ℕ) (h : a < b) (hb : b ≤ n) :
      edge a b ≤ prefixEnergy s v b-prefixEnergy s v a :=
    chord_cost h (fun i j hij hj => ordered i j hij (hj.trans hb))
  have base (i) : edge (neg i) (pos i) ≤ P i := by
    have h := interval _ _ (separated i i) (bounded i)
    have h' := prefixEnergy_mono (v:=v) (Nat.zero_le (neg i)) (fun k j hkj hj =>
      ordered k j hkj ((hj.trans (separated i i).le).trans (bounded i)))
    change 0 ≤ _ at h'
    dsimp [P]
    linarith only [h,h']
  have via (i j) (hji : pos j < pos i) :
      edge (neg i) (pos i) ≤ edge (neg i) (pos j)+P i-P j := by
    have hn := sub_pos.mpr (ordered _ _ (separated i j) (bounded j))
    have hp := sub_pos.mpr (ordered _ _ hji (bounded i))
    have h := two_edge_energy (u := v (pos j)-v (neg i)) (v := v (pos i)-v (pos j)) hn hp
    rw [show (v (pos j)-v (neg i))+(v (pos i)-v (pos j))=v (pos i)-v (neg i) by ring,
      show (s (pos j)-s (neg i))+(s (pos i)-s (pos j))=s (pos i)-s (neg i) by ring] at h
    change edge (neg i) (pos i) ≤ edge (neg i) (pos j)+edge (pos j) (pos i) at h
    have h' := interval _ _ hji (bounded i)
    change edge (pos j) (pos i) ≤ P i-P j at h'
    linarith only [h,h']
  have hh := telescope_routes (fun i => edge (neg i) (pos i)) P (fun i j => edge (neg i) (pos j))
    (fun i j => pos j < pos i) base via i xs order
  exact hh.trans (add_le_add le_rfl (prefixEnergy_mono (bounded i) ordered))

end AmbidextrousSofa.Ordered
