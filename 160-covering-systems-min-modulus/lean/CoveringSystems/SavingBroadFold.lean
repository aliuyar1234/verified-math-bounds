import CoveringSystems.SavingPrimeSchedule
import CoveringSystems.SavingFarRows.B100004

namespace CoveringSystems.SavingLedger.Broad
open DivisorModel RoughStage FarBand Census.Summary HeightAtoms

/-- The stored prices are rounded down to multiples of 1024. -/
def storePrice (x : Nat) := min (2^62) (x/1024)*1024

theorem storePrice_le (x : Nat) : storePrice x ≤ x :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)

def stepWidth (p a : Nat) :=
  1 + ((List.range 15).filter (fun i => 0 < FixedLaw.probability p a (i+1))).length

theorem stepWidth_le (p a : Nat) : stepWidth p a ≤ 60 := by
  unfold stepWidth
  have hh := List.length_filter_le (l:=List.range 15) (p:=fun i => decide (0 < FixedLaw.probability p a (i+1)))
  simp only [List.length_range] at hh
  omega

def calculateRow (g : Grid) (p a : Nat) (old : Columns) : Columns :=
  let k := stepWidth p a
  ⟨fun j i => storePrice (jetCost p a k g old i j),
   fun i => if i < g.size then storePrice (gainCost p a k g old i) else 0⟩

def calculateBlock (g : Grid) (keys : List (Nat × Nat)) (seed : Columns) : Columns :=
  keys.foldr (fun pair old => calculateRow g pair.1 pair.2 old) seed

theorem calculate_checked (g : Grid) (positive : ∀ i, i ≤ g.size → 0 < g.low i)
    (p a : Nat) (old : Columns) :
    rangeOK (test p a (stepWidth p a) g old (calculateRow g p a old)) 0 (g.size+1) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have within : i ≤ g.size := by have := (List.mem_range'_1.mp hi).2; omega
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (positive i within), ?_⟩
    by_cases active : i < g.size
    · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (by simpa only [calculateRow, ite_eq_left active] using storePrice_le (gainCost p a (stepWidth p a) g old i))))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true (by omega)))
  · apply List.all_eq_true.mpr
    intro j _
    exact decide_eq_true (storePrice_le _)

def firstPrime (bs : List PrimeStage) (endPrime : Nat) :=
  match bs with
  | [] => endPrime
  | b::_ => b.prime

theorem first_gt {bs : List PrimeStage} {lo endPrime}
    (ends : lo < endPrime) (each : ∀ b ∈ bs, lo < b.prime) : lo < firstPrime bs endPrime := by
  cases bs with
  | nil => exact ends
  | cons b tail => exact each b (by simp)

private theorem calculate_valid (front tail : List PrimeStage) (endPrime : Nat) (g : Grid) (seed : Columns)
    (sorted : g.sorted) (located : g.located) (positive : ∀ i, i ≤ g.size → 0 < g.low i)
    (valid : Valid g tail endPrime seed) (order : front.Pairwise (fun b c => b.prime < c.prime))
    (good : ∀ b ∈ front, PrimeIndex.IsPrime b.prime ∧ 29 ≤ b.prime ∧ b.prime < endPrime ∧
      b.δ = ((R4.caps b.prime).val : Rat)/10000 ∧ 60 ≤ b.depth) :
    Valid g (front++tail) (firstPrime front endPrime) (calculateBlock g (front.map StrikeGrid.schedulePair) seed) := by
  induction front with
  | nil => exact valid
  | cons b rest ih =>
    obtain ⟨prime, big, upper, rate, deep⟩ := good b (by simp)
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp order
    have old := ih ordered (fun c mem => good c (List.mem_cons_of_mem _ mem))
    let a := (R4.caps b.prime).val
    have cap : a ≤ 5000 := Nat.le_of_lt_succ (R4.caps b.prime).isLt
    exact one b prime big rfl rate cap deep (stepWidth_le ..) (first_gt upper later) _ sorted located old
      (calculate_checked g positive b.prime a _)

theorem scheduled_stage {lo hi H : Nat} (b : PrimeStage) (mem : b ∈ R4.between lo hi H) :
    lo < b.prime ∧ b.prime ≤ hi ∧ PrimeIndex.IsPrime b.prime ∧
      b.δ = ((R4.caps b.prime).val : Rat)/10000 ∧ b.depth=H := by
  obtain ⟨q, hq, entry⟩ := List.mem_filterMap.mp mem
  obtain ⟨lower, upper⟩ := List.mem_range'_1.mp hq
  obtain ⟨key, prime, rate⟩ := R4.entry_info entry
  have deep : b.depth=H := by unfold Schedule.entry at entry; split at entry <;> cases entry; rfl
  exact ⟨by omega, by omega, key ▸ prime, key ▸ rate, deep⟩

theorem scheduled_order (lo hi H : Nat) :
    (R4.between lo hi H).Pairwise (fun b c => b.prime < c.prime) := by
  apply List.pairwise_filterMap.mpr
  apply (List.pairwise_lt_range' 1).imp
  intro p q ord b hb c hc
  simpa only [(R4.entry_info hb).1,(R4.entry_info hc).1] using ord

/-- The broad recurrence follows the actual scheduled primes in an interval.
The bound at the start applies to its computed row as a function of height. -/
theorem scheduled_fold {lo hi H : Nat} (range : lo ≤ hi) (rough : 28 ≤ lo) (short : hi ≤ 100003)
    (depth : 60 ≤ H) (g : Grid) (seed : Columns) (sorted : g.sorted) (located : g.located)
    (positive : ∀ i, i ≤ g.size → 0 < g.low i)
    (valid : Valid g (R4.between hi 300000000 H) (hi+1) seed) :
    Valid g (R4.between lo 300000000 H) (lo+1) (calculateBlock g (Middle.keys lo hi) seed) := by
  let front := R4.between lo hi H
  have total := calculate_valid front _ (hi+1) g seed sorted located positive valid (scheduled_order lo hi H) (by
    intro b mem
    obtain ⟨l,u,prime,rate,deep⟩ := scheduled_stage b mem
    exact ⟨prime,by omega,by omega,rate,by omega⟩)
  have lim : lo+1 ≤ firstPrime front (hi+1) :=
    first_gt (by omega) (fun b hb => (scheduled_stage b hb).1)
  rw [←Middle.actual_keys short H, StrikeGrid.between_append range (by omega : hi ≤ 300000000) H]
  exact ⟨fun i ds iv reg => total.1 i ds iv (reg.weaken lim),
    fun j layer i within r rp ds reg len => total.2 j layer i within r rp ds (reg.weaken lim) len⟩

/-- A compact expression for the broad row at 29 from the checked 224 far bands. -/
theorem far_to_twenty_nine {H : Nat} (depth : 60 ≤ H) :
    Valid FarBand.Rows.grid (R4.between 28 300000000 H) 29
      (calculateBlock FarBand.Rows.grid (Middle.keys 28 100003) (fromFar FarBand.Rows.col100004)) := by
  apply scheduled_fold (by decide) (by decide) (by decide) depth _ _ FarBand.Rows.sorted FarBand.Rows.located
  · intro i bound
    exact Nat.lt_of_lt_of_le (by decide +kernel : 0 < FarBand.Rows.grid.low 0)
      (FarBand.Rows.sorted 0 i (Nat.zero_le _) bound)
  · exact far_start depth (FarBand.Rows.bound100004 (by omega))

end CoveringSystems.SavingLedger.Broad
