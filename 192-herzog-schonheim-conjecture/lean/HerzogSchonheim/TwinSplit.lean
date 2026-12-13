module

public import HerzogSchonheim.TwinApply
public import HerzogSchonheim.TwinTail
public import HerzogSchonheim.TwinSmall

/-! # Intersecting supports over the two larger primes -/

public section
namespace HerzogSchonheim.Exponents.Twin
open Finset
open scoped Classical
variable {n a b : ℕ} {D : Finset ℕ} (W : Twin n a b D)
include W

private theorem others (q : ℕ) (h : ¬∀ d ∈ D, q ∣ d) (d : ℕ) (hd : d ∈ D) (hs : Smooth235 d) :
    (q ≠ 2 ∧ 2 ∣ d) ∨ (q ≠ 3 ∧ 3 ∣ d) ∨ (q ≠ 5 ∧ 5 ∣ d) := by
  push Not at h
  obtain ⟨e,he,hq⟩ := h
  obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.pair _ hd _ he)
  have he : q ≠ p := fun e => hq (e.symm ▸ hpe)
  rcases hs _ hp hpd with rfl | rfl | rfl <;> tauto

private theorem cases_low (q : ℕ) :
    (∀ d ∈ D, Smooth235 d → q ∣ d) ∨
    (∀ d ∈ D, (q ≠ 2 ∧ 2 ∣ d) ∨ (q ≠ 3 ∧ 3 ∣ d) ∨ (q ≠ 5 ∧ 5 ∣ d)) := by
  by_cases h : ∀ d ∈ D, Smooth235 d → q ∣ d
  · exact .inl h
  push Not at h
  obtain ⟨e,he,hs,hq⟩ := h
  right
  intro d hd
  obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.pair _ hd _ he)
  have he : q ≠ p := fun e => hq (e.symm ▸ hpe)
  rcases hs _ hp hpe with rfl | rfl | rfl <;> tauto

private theorem mixed_low (h2 : ¬∀ d ∈ D, 2 ∣ d) (h3 : ¬∀ d ∈ D, 3 ∣ d)
    (h5 : ¬∀ d ∈ D, 5 ∣ d) (d : ℕ) (hd : d ∈ D) (hs : Smooth235 d) :
    ByList [6,10,15] d := by
  have := W.others 2 h2 d hd hs
  have := W.others 3 h3 d hd hs
  have := W.others 5 h5 d hd hs
  simp [ByList,or_and_right,exists_or]
  omega

theorem tail_price (hm : ∀ d ∈ D, 23 ≤ d) : density (theta n) D id ≤ 24/143 := by
  by_cases h2 : ∀ d ∈ D, 2 ∣ d
  · have hh (d : ℕ) (hd : d ∈ D) : ByList [2] d := ⟨2,by simp,h2 d hd⟩
    exact W.tail TwinChecks.even hm (fun d hd _ => hh d hd) hh
  by_cases h3 : ∀ d ∈ D, 3 ∣ d
  · have hh (d : ℕ) (hd : d ∈ D) : ByList [3] d := ⟨3,by simp,h3 d hd⟩
    exact W.tail TwinChecks.three hm (fun d hd _ => hh d hd) hh
  by_cases h5 : ∀ d ∈ D, 5 ∣ d
  · have hh (d : ℕ) (hd : d ∈ D) : ByList [5] d := ⟨5,by simp,h5 d hd⟩
    exact W.tail TwinChecks.five hm (fun d hd _ => hh d hd) hh
  have hl := W.mixed_low h2 h3 h5
  rcases W.cases_low 5 with hf | hf
  · by_cases he : ∀ d ∈ D, ¬Smooth235 d
    · exact W.empty_low he
    push Not at he
    obtain ⟨e,he,hse⟩ := he
    apply W.tail TwinChecks.wo6 hm
    · intro d hd hs
      have := hf d hd hs
      have hh := hl d hd hs
      simp [ByList,or_and_right,exists_or] at hh ⊢
      omega
    intro d hd
    obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.pair _ hd _ he)
    exact ⟨p,by simpa using hse p hp hpe,hpd⟩
  rcases W.cases_low 3 with ht | ht
  swap
  · apply W.tail TwinChecks.with10 hm hl
    intro d hd
    have := hf d hd
    have := ht d hd
    simp [ByList,or_and_right,exists_or]
    omega
  rcases W.cases_low 2 with he | he
  · apply W.tail TwinChecks.only6 hm
    · intro d hd hs
      exact ⟨6,by simp,by have := he d hd hs;have := ht d hd hs;omega⟩
    intro d hd
    have := hf d hd
    simp [ByList,or_and_right,exists_or]
    omega
  apply W.tail TwinChecks.with15 hm
  · intro d hd hs
    have := ht d hd hs
    have hh := hl d hd hs
    simp [ByList,or_and_right,exists_or] at hh ⊢
    omega
  intro d hd
  have := hf d hd
  have := he d hd
  simp [ByList,or_and_right,exists_or]
  omega

theorem small_price (hm : ∀ d ∈ D, 15 ≤ d)
    (hu : ∀ d ∈ D, ByList highList d) : density (theta n) D id ≤ 24/143 := by
  by_cases h2 : ∀ d ∈ D, 2 ∣ d
  · apply W.small TwinChecks.smallEven hm (fun d hd _ => ⟨2,by simp,h2 d hd⟩)
    intro d hd
    have := h2 d hd
    have hh := hu d hd
    simp [ByList,highList,or_and_right,exists_or] at hh ⊢
    omega
  by_cases h5 : ∀ d ∈ D, 5 ∣ d
  · exact W.small TwinChecks.smallFive hm (fun d hd _ => ⟨5,by simp,h5 d hd⟩) hu
  rcases W.cases_low 3 with ht | ht
  · exact W.small TwinChecks.smallThree hm (fun d hd hs => ⟨3,by simp,ht d hd hs⟩) hu
  by_cases h3 : ∀ d ∈ D, 3 ∣ d
  · exact W.small TwinChecks.smallThree hm (fun d hd _ => ⟨3,by simp,h3 d hd⟩) hu
  apply W.small TwinChecks.smallMix hm (W.mixed_low h2 h3 h5)
  intro d hd
  have := ht d hd
  have hh := hu d hd
  simp [ByList,highList,or_and_right,exists_or] at hh ⊢
  omega

omit W in
private theorem more {d m : ℕ} (hs : Smooth235 d) (h : m ∣ d) (h' : m < d) :
    2*m ∣ d ∨ 3*m ∣ d ∨ 5*m ∣ d := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by
    intro h;rw [h,mul_one] at hu;omega)
  have hh : q*m ∣ d := by rw [hu,mul_comm q];exact mul_dvd_mul_left _ hqu
  rcases hs q hq ((dvd_mul_right _ _).trans hh) with rfl | rfl | rfl <;> tauto

theorem twelve_price (hm : ∀ d ∈ D, 12 ≤ d) (hu : ∀ d ∈ D, ByList [8,9,12] d) :
    density (theta n) D id ≤ 24/143 := by
  by_cases h2 : ∀ d ∈ D, 2 ∣ d
  · apply W.small TwinChecks.twelveEven hm
    · intro d hd hs
      have := hm d hd
      have := h2 d hd
      have hh := hu d hd
      have := more (m := 8) hs (h' := by omega)
      simp [ByList,or_and_right,exists_or] at hh ⊢
      omega
    intro d hd
    have := h2 d hd
    have hh := hu d hd
    simp [ByList,or_and_right,exists_or] at hh ⊢
    omega
  apply W.small TwinChecks.twelveMix hm _ hu
  intro d hd hs
  have := hm d hd
  have := W.others 2 h2 d hd hs
  have hh := hu d hd
  have := more (m := 9) hs (h' := by omega)
  simp [ByList,or_and_right,exists_or] at hh ⊢
  omega

end HerzogSchonheim.Exponents.Twin
