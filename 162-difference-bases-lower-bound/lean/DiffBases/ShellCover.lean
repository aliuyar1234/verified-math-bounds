import DiffBases.Certificate.Bounds

namespace DiffBases.Certificate

def shellLow (s ρ : ℤ) (j : ℕ) : ℤ :=
  if (j:ℤ)<6 then s-ρ+ρ*j/6 else s+s*(j-6)/6

def shellHigh (s ρ : ℤ) (j : ℕ) : ℤ :=
  if (j:ℤ)<6 then s-ρ+(ρ*(j+1)+5)/6 else s+(s*(j-5)+5)/6

private theorem floor6 (a : ℤ) : 6*(a/6) ≤ a := by omega
private theorem ceil6 (a : ℤ) : a ≤ 6*((a+5)/6) := by omega

private theorem six_cover (a d : ℤ) (hd : 0 ≤ d) {x : ℝ} (hl : (a:ℝ) ≤ x) (hu : x ≤ (a:ℝ)+d) :
    ∃ k : Fin 6, ((a+d*k.val/6:ℤ):ℝ) ≤ x ∧ x ≤ ((a+(d*(k.val+1)+5)/6:ℤ):ℝ) := by
  let k := min ⌊(x-a)*6/(d:ℝ)⌋₊ 5
  have hk : k < 6 := by dsimp [k]; omega
  by_cases h : d=0
  · subst d
    exact ⟨0,by simpa using hl,by simpa using hu⟩
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  have hy : 0 ≤ (x-a)*6/(d:ℝ) := by positivity
  have hleft := (Nat.cast_le.mpr (min_le_left ⌊(x-a)*6/(d:ℝ)⌋₊ 5)).trans (Nat.floor_le hy)
  have hl' : (k:ℝ)*d ≤ (x-a)*6 := (le_div_iff₀ hp).mp hleft
  have hu' : (x-a)*6 ≤ ((k:ℝ)+1)*d := by
    by_cases h5 : 5 ≤ ⌊(x-a)*6/(d:ℝ)⌋₊
    · have hK : k=5 := min_eq_right h5
      rw [hK]; push_cast; linarith
    · have hK : k=⌊(x-a)*6/(d:ℝ)⌋₊ := min_eq_left (le_of_not_ge h5)
      rw [hK]
      exact (div_le_iff₀ hp).mp ((Nat.lt_floor_add_one ((x-a)*6/(d:ℝ))).le)
  obtain ⟨F,C⟩ : (6:ℝ)*((d*k/6:ℤ):ℝ) ≤ d*(k:ℝ) ∧ (d:ℝ)*((k:ℝ)+1) ≤ 6*(((d*((k:ℤ)+1)+5)/6:ℤ):ℝ) := by
    constructor
    · exact_mod_cast floor6 (d*(k:ℤ))
    · exact_mod_cast ceil6 (d*((k:ℤ)+1))
  refine ⟨⟨k,hk⟩,?_,?_⟩ <;> push_cast <;> linarith

/-- The twelve rounded shells cover the entire real transition interval,
including the joins and the two endpoints. -/
theorem shell_cover {s ρ : ℤ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) {z : ℝ}
    (hlo : decode s-decode ρ ≤ z) (hhi : z ≤ 2*decode s) :
    ∃ j : Fin 12, decode (shellLow s ρ j) ≤ z ∧ z ≤ decode (shellHigh s ρ j) := by
  let x := z*(unit:ℝ)
  have hU : (0:ℝ)<unit := by norm_num [unit]
  have hl : ((s-ρ:ℤ):ℝ) ≤ x := by
    unfold decode at hlo
    change _ ≤ z*unit
    push_cast
    exact (div_le_iff₀ hU).mp (by simpa only [sub_div] using hlo)
  have hh : x ≤ (s:ℝ)+s := (le_div_iff₀ hU).mp (by simpa only [add_div,two_mul,decode] using hhi)
  by_cases h : x ≤ (s:ℝ)
  · obtain ⟨k,h1,h2⟩ := six_cover (s-ρ) ρ hρ hl (by push_cast; linarith)
    let j : Fin 12 := ⟨k.val,by omega⟩
    have hj : (j.val:ℤ)<6 := by exact_mod_cast k.isLt
    refine ⟨j,(div_le_iff₀ hU).mpr ?_,(le_div_iff₀ hU).mpr ?_⟩
    · simpa only [shellLow,hj,↓reduceIte,j] using h1
    · simpa only [shellHigh,hj,↓reduceIte,j] using h2
  · obtain ⟨k,h1,h2⟩ := six_cover s s hs (le_of_not_ge h) hh
    let j : Fin 12 := ⟨k.val+6,by omega⟩
    have hj : ¬(j.val:ℤ)<6 := by dsimp [j]; omega
    refine ⟨j,(div_le_iff₀ hU).mpr ?_,(le_div_iff₀ hU).mpr ?_⟩
    · have H : (j.val:ℤ)-6=k.val := by dsimp [j]; omega
      simpa only [shellLow,hj,↓reduceIte,H] using h1
    · have H : (j.val:ℤ)-5=k.val+1 := by dsimp [j]; omega
      simpa only [shellHigh,hj,↓reduceIte,H] using h2

end DiffBases.Certificate
