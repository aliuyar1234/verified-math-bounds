import AmbidextrousSofa.Corridor

namespace AmbidextrousSofa
open Set

noncomputable def support (s : Set Plane) (t : ℝ) : ℝ :=
  sInf ((fun p : Plane => p.2+t*p.1) '' s)

private theorem support_range_compact {s : Set Plane} (hs : IsCompact s) (t : ℝ) :
    IsCompact ((fun p : Plane => p.2+t*p.1) '' s) := hs.image (by fun_prop)

theorem support_le {s : Set Plane} (hs : IsCompact s) (t : ℝ) {p : Plane} (hp : p ∈ s) :
    support s t ≤ p.2+t*p.1 :=
  csInf_le (support_range_compact hs t).bddBelow ⟨p,hp,rfl⟩

theorem support_attained {s : Set Plane} (hs : IsCompact s) (hn : s.Nonempty) (t : ℝ) :
    ∃ p ∈ s, p.2+t*p.1 = support s t :=
  (support_range_compact hs t).sInf_mem (hn.image _)

theorem support_monotone {s : Set Plane} (hs : IsCompact s) (hn : s.Nonempty)
    (hx : ∀ p ∈ s, 0 ≤ p.1) : Monotone (support s) := by
  intro t u htu
  obtain ⟨p,hp,he⟩ := support_attained hs hn u
  rw [← he]
  exact (support_le hs t hp).trans (add_le_add_right (mul_le_mul_of_nonneg_right htu (hx p hp)) _)

theorem support_secant {s : Set Plane} {q t u : ℝ} (hs : IsCompact s) (hn : s.Nonempty)
    (hx : ∀ p ∈ s, p.1 ≤ q) (htu : t ≤ u) :
    support s u - support s t ≤ q*(u-t) := by
  obtain ⟨p,hp,he⟩ := support_attained hs hn t
  have hh := support_le hs u hp
  nlinarith only [he, hh, mul_nonneg (sub_nonneg.mpr (hx p hp)) (sub_nonneg.mpr htu)]

theorem support_concave {s : Set Plane} (hs : IsCompact s) (hn : s.Nonempty)
    {t u a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*support s t+b*support s u ≤ support s (a*t+b*u) := by
  obtain ⟨p,hp,he⟩ := support_attained hs hn (a*t+b*u)
  have h₁ := mul_le_mul_of_nonneg_left (support_le hs t hp) ha
  have h₂ := mul_le_mul_of_nonneg_left (support_le hs u hp) hb
  nlinarith only [h₁, h₂, he, congrArg (fun w : ℝ => w*p.2) hab]

theorem support_ratio {s : Set Plane} (hs : IsCompact s) (hn : s.Nonempty)
    (hy : ∀ p ∈ s, 0 ≤ p.2) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    support s u/u ≤ support s t/t := by
  obtain ⟨p,hp,he⟩ := support_attained hs hn t
  rw [div_le_div_iff₀ (ht.trans_le htu) ht, ← he]
  have h := mul_le_mul_of_nonneg_right (support_le hs u hp) ht.le
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr htu) (hy p hp)]

/-- Evaluating both minima at the same endpoint couples opposite turns. -/
theorem reflected_support_sum {s s' : Set Plane} (hs : IsCompact s) (hs' : IsCompact s')
    {y z : ℝ} (hp : (0,y) ∈ s) (hq : (0,z-y) ∈ s') (t u : ℝ) :
    support s t+support s' u ≤ z := by
  have h₁ := support_le hs t hp
  have h₂ := support_le hs' u hq
  simp only [mul_zero, add_zero] at h₁ h₂
  linarith

/-- Recomputing a wall support on the graph of its envelope preserves that envelope:
no raised wall exceeds it, and every original wall can only rise. -/
theorem restrict_envelope {W : Set (ℝ × ℝ)} {q : ℝ} {profile : ℝ → ℝ}
    (compactGraph : IsCompact ((fun x => (x,profile x)) '' Icc 0 q))
    (dominates : ∀ tb ∈ W, ∀ x ∈ Icc 0 q, tb.2 - tb.1*x ≤ profile x) :
    let graph := (fun x => (x,profile x)) '' Icc 0 q
    (∀ tb ∈ W, ∀ x ∈ Icc 0 q, support graph tb.1-tb.1*x ≤ profile x) ∧
    (∀ tb ∈ W, 0 ≤ q → tb.2 ≤ support graph tb.1) := by
  dsimp only
  constructor
  · intro tb _ x hx
    have hh := support_le compactGraph tb.1 (mem_image_of_mem (fun x => (x,profile x)) hx)
    linarith
  · intro tb htb hq
    obtain ⟨p, ⟨x, hx, rfl⟩, he⟩ := support_attained compactGraph
      ((nonempty_Icc.mpr hq).image _) tb.1
    dsimp at he
    linarith [dominates tb htb x hx]

end AmbidextrousSofa
