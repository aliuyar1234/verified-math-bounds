import CoveringSystems.Padding

namespace CoveringSystems.Schedule
open PrimeIndex PrimeStage Pattern

def primeTest (n : Nat) : Bool := 2 ≤ n && (List.range (n+1)).all
  (fun d => decide (d ∣ n → d = 1 ∨ d = n))

theorem primeTest_spec (n : Nat) : primeTest n = true ↔ IsPrime n := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨hl,hd⟩
    exact ⟨hl,fun d h => hd d (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h)) h⟩
  · intro h; exact ⟨h.two,fun d _ => h.divisors d⟩

abbrev Caps := Nat → Fin 5001

def entry (H : Nat) (caps : Caps) (p : Nat) : Option PrimeStage :=
  if h : primeTest p then some {
    prime := p
    oneLt := ((primeTest_spec p).mp h).two
    depth := H
    δ := ((caps p).val : Rat) / 10000
    δNonneg := by have := Rat.natCast_nonneg (a := (caps p).val); grind
    δHalf := by have := Rat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (caps p).isLt); grind }
  else none

def stages (H : Nat) (caps : Caps) := (List.range (H+1)).filterMap (entry H caps)

private theorem projected (H : Nat) (caps : Caps) (qs : List Nat) :
    ((qs.filterMap (entry H caps)).map prime) = qs.filter primeTest := by
  induction qs with
  | nil => rfl
  | cons q qs ih => cases h : primeTest q <;> simp [entry,h,ih]

private theorem entry_spec {H caps p b} (he : entry H caps p = some b) :
    b.prime = p ∧ b.depth = H ∧ IsPrime p := by
  unfold entry at he
  split at he
  · rename_i h; cases he; exact ⟨rfl,rfl,(primeTest_spec p).mp h⟩
  · contradiction

private theorem separated {bs : List PrimeStage} (hn : (bs.map prime).Nodup) (hp : ∀ b ∈ bs, IsPrime b.prime)
    {stride : Nat} (hc : ∀ b ∈ bs, b.prime.Coprime stride) : Separated stride bs := by
  induction bs generalizing stride with
  | nil => trivial
  | cons b bs ih =>
    have ⟨hh,ht⟩ := List.nodup_cons.mp hn
    have hb := hp b (by simp)
    refine ⟨hc b (by simp), ih ht (fun q hq => hp q (by simp [hq])) ?_⟩
    intro q hq
    have hne : q.prime ≠ b.prime := fun e => hh (List.mem_map.mpr ⟨q,hq,e⟩)
    exact (hc q (by simp [hq])).mul_right ((distinct_coprime (hp q (by simp [hq])) hb hne).pow_right _)

/-- The arithmetic inequality left by an arbitrary counterexample, on the very same
list of integer congruences as the minimum-modulus statement. -/
theorem cover_forces_potential {S : List (Nat × Int)} (hm : ∀ p ∈ S, 1 < p.1)
    (hd : (S.map Prod.fst).Nodup) (hc : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n-p.2)
    {K H : Nat} (hk : ∀ p ∈ S, K ≤ p.1) (hH : ∀ p ∈ S, p.1 ≤ H) (caps : Caps) :
    1 ≤ potential (stages H caps) (vector (allPatterns K 1 (stages H caps))) := by
  have stageInfo : ∀ b ∈ stages H caps, IsPrime b.prime ∧ b.depth = H := by
    intro b hb
    obtain ⟨q,_,h⟩ := List.mem_filterMap.mp hb
    have ⟨hm,hd,hp⟩ := entry_spec h
    exact ⟨hm ▸ hp,hd⟩
  apply padded_bound_of_cover hm hd hc hk
  · apply separated
    · rw [stages,projected]; exact List.nodup_range.filter _
    · exact fun b h => (stageInfo b h).1
    · simp
  · intro p h q hq hle
    rw [stages,projected]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by have := hH p h; omega), (primeTest_spec q).mpr hq⟩
  · intro p h b hb; have := (stageInfo b hb).2; have := hH p h; omega

end CoveringSystems.Schedule
