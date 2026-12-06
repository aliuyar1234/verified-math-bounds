import CoveringSystems.SavingReprice

namespace CoveringSystems.SavingLedger.Core
open DivisorModel PrimeStage Census.Summary

/-- Savings after a smooth product has passed the enumerated book. -/
def Beyond (ps : List Nat) (bs : List PrimeStage) (cut : Nat) (v : Nat → Nat) :=
  ∀ n ds, cut < n → History ps n ds → (v ds.length : Rat) ≤ (A : Rat)*saving 13225 bs ds

theorem Beyond.mono {ps bs cut v w} (bound : Beyond ps bs cut v)
    (le : ∀ h, w h ≤ v h) : Beyond ps bs cut w := by
  intro n ds over hist
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (le ds.length)) (bound n ds over hist)

theorem beyond_terminal {ps bs cut g row} (prime : ∀ p ∈ ps, PrimeIndex.IsPrime p)
    (order : ps.Pairwise (· < ·)) (small : ∀ p ∈ ps, p < 29)
    (checked : Broad.Valid g bs 29 row) :
    Beyond ps bs cut (fun h => 1024*g.gain row.gains h) := by
  intro n ds _ hist
  have pay := Broad.gain_lookup checked.1 ds (history_regular hist prime order small)
  have lower := Rat.mul_le_mul_of_nonneg_left pay (by decide : (0 : Rat) ≤ 1024)
  simp only [Rat.natCast_mul, Rat.natCast_ofNat]
  change 1024*(g.gain row.gains ds.length : Rat) ≤ 18014398509481984*saving 13225 bs ds
  change _ ≤ 1024*(17592186044416*saving 13225 bs ds) at lower
  grind only

private theorem load_from_key (b : PrimeStage) {n : Nat} {ds : List Nat}
    (mem : n ∈ ds) (enough : 13225 ≤ n*b.prime) :
    b.u ≤ linearValue (fun d => localLoad 13225 d b) ds := by
  have one : b.u ≤ localLoad 13225 n b := by
    change _ ≤ Geometric.finite 13225 n b.prime b.u (b.depth+1)
    rw [Geometric.finite_step, ite_eq_left enough]
    have hn : 0 ≤ Geometric.finite 13225 (n*b.prime) b.prime b.u b.depth :=
      weight_nonneg _ _ (fun _ => Rat.pow_nonneg (Rat.le_of_lt b.u_pos))
    have := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) hn
    grind only
  induction ds with
  | nil => simp at mem
  | cons d ds ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · have h := weight_nonneg ds (fun x => localLoad 13225 x b) (fun x => load_nonneg ..)
      simp only [linearValue, List.map_cons, List.sum_cons] at h ⊢
      grind only
    · have := ih tail
      have := load_nonneg 13225 d b
      simp only [linearValue, List.map_cons, List.sum_cons] at *
      grind only

private theorem full_step (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat)
    (sat : b.δ ≤ linearValue (fun d => localLoad 13225 d b) ds) :
    saving 13225 (b::bs) ds =
      mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun e => saving 13225 bs (extend b.prime ds e)) := by
  let L := linearValue (fun d => localLoad 13225 d b) ds
  have equal : Fibre.goodDensity b.δ L = Fibre.cap b.δ := by
    unfold Fibre.goodDensity
    split
    · exact congrArg Fibre.cap (Rat.le_antisymm (by assumption) sat)
    · rfl
  have pen : Bellman.penalty b.δ L = 0 := by
    unfold Bellman.penalty Fibre.charge
    split
    · have eq : L = b.δ := Rat.le_antisymm (by assumption) sat
      rw [eq]; grind only
    · grind only
  rw [saving_step, Exponent.law_mean]
  change min (Bellman.kernel (Fibre.goodDensity b.δ L) _ _ _ + (Fibre.cap b.δ-Fibre.goodDensity b.δ L)*_)
    (Bellman.kernel _ _ _ _ + Bellman.penalty b.δ L) = _
  rw [equal, pen]
  simp only [Rat.sub_self, Rat.zero_mul, Rat.add_zero, Bellman.kernel, extend]
  rw [Rat.min_def, ite_eq_left (Rat.le_refl)]

/-- At each later small prime the product itself supplies an admissible divisor.
The two saving branches then use the same fixed exponent law. -/
theorem beyond_step {ps bs cut v} (b : PrimeStage) {a k : Nat}
    (cap : a ≤ 5000) (rate : b.δ = (a : Rat)/10000) (small : b.δ ≤ b.u)
    (large : 13224 ≤ cut) (depth : k ≤ b.depth+1) (later : Beyond (ps++[b.prime]) bs cut v) :
    Beyond ps (b::bs) cut (fun h => FixedLaw.lower b.prime a k (fun e => v (h*(e+1)))) := by
  intro n ds over hist
  have prime := b.oneLt
  have enough : 13225 ≤ n*b.prime := by
    have := Nat.mul_le_mul_left n (show 1 ≤ b.prime by omega)
    simp only [Nat.mul_one] at this
    omega
  rw [full_step b bs ds (Rat.le_trans small (load_from_key b hist.member enough))]
  let f := fun e => saving 13225 bs (extend b.prime ds e)
  have receipt := FixedLaw.lower_sound b cap rate depth (fun e => v (ds.length*(e+1)))
    (fun e => f e*(A : Rat)) (fun e => Rat.mul_nonneg (saving_nonneg ..) Rat.natCast_nonneg)
    (by
      intro e _
      have le := Nat.mul_le_mul_left n (show 1 ≤ b.prime^e from Nat.pow_pos (by omega))
      simp only [Nat.mul_one] at le
      have bound := later _ _ (Nat.lt_of_lt_of_le over le) (hist.advance b.prime e)
      rw [length_extend, Rat.mul_comm (A : Rat)] at bound
      exact bound)
  rw [mass_mul_right, Rat.mul_comm _ (A : Rat)] at receipt
  exact receipt

/-- Use a second height price beyond the final enumerated child of a book row. -/
def tailChild (p cut : Nat) (next : Table) (u : Nodes) (i n h : Nat) (v : Nat → Nat) (e : Nat) :=
  if e ≤ u.count i then quote next (child u i e)
  else if cut < n*p^e then v (h*(e+1)) else 0

def tailAmount (ps : List Nat) (p a cut extra n : Nat) (next : Table) (u : Nodes) (v : Nat → Nat) (i : Nat) :=
  let f := tailChild p cut next u i n (heightOf ps.reverse n) v
  step D (endpoints p a (u.low i) (u.high i))
    (f 0) (positives p f 0 (min 60 (u.count i+extra))) (u.response i)

def tailPriceTest (ps : List Nat) (p a cut extra : Nat) (r next : Table) (u : Nodes) (v : Nat → Nat) (i : Nat) :=
  decide (min 60 (u.count i+extra) ≤ 60 ∧ r.value i ≤ tailAmount ps p a cut extra (r.key i) next u v i)

theorem propagate_tail {ps : List Nat} {b : PrimeStage} {bs : List PrimeStage}
    {a cut extra : Nat} {r next original originalNext : Table} {u : Nodes} {v : Nat → Nat}
    (keys : r.key = original.key) (size : r.size = original.size)
    (nextKeys : next.key = originalNext.key) (nextSize : next.size = originalNext.size)
    {originalNodes : Nodes} (counts : u.count = originalNodes.count) (links : u.links = originalNodes.links)
    (prime : ∀ p ∈ ps, PrimeIndex.IsPrime p) (order : ps.Pairwise (· < ·))
    (depth : 60 ≤ b.depth) (checked : rangeOK (check b.prime a original originalNext originalNodes) 0 original.size = true)
    (tests : rangeOK (tailPriceTest ps b.prime a cut extra r next u v) 0 r.size = true)
    (source : Sources ps b bs a r u) (future : Valid (ps++[b.prime]) bs next)
    (beyond : Beyond (ps++[b.prime]) bs cut v) : Valid ps (b::bs) r := by
  intro i hi ds history
  let n := r.key i
  let f := tailChild b.prime cut next u i n (heightOf ps.reverse n) v
  have terms := of_decide_eq_true (each tests i hi)
  obtain ⟨len, raw⟩ := terms
  have pointers := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (each checked i (size ▸ hi))).1).2
  have non (e : Nat) := Rat.mul_nonneg (Rat.natCast_nonneg (a:=A)) (saving_nonneg 13225 bs (extend b.prime ds e))
  have points (e : Nat) : (f e : Rat) ≤ (A : Rat)*saving 13225 bs (extend b.prime ds e) := by
    dsimp only [f, tailChild]; split
    · rename_i old
      have lint := List.all_eq_true.mp pointers e (List.mem_range.mpr (by rw [←counts]; omega))
      have link : child originalNodes i e = child u i e := by simp only [child, links]
      rw [link] at lint
      by_cases zero : child u i e = 0
      · simpa only [quote, ite_eq_left zero, Rat.natCast_ofNat] using non e
      · obtain ⟨idx, key⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp lint).resolve_left (fun H => zero (beq_iff_eq.mp H)))
        simp only [quote, ite_eq_right zero]
        apply future _ (nextSize ▸ idx)
        rw [nextKeys, key, ←keys]
        exact history.advance b.prime e
    · split
      · rename_i large
        have bound := beyond _ _ large (history.advance b.prime e)
        rw [length_extend, history.height prime order] at bound
        exact bound
      · exact non e
  have P := positives_sound b (fun e => (A : Rat)*saving 13225 bs (extend b.prime ds e)) non f 0
    (min 60 (u.count i+extra)) b.depth (Nat.le_trans len depth) (by intro e _ _; exact points e)
  simp only [Nat.zero_add] at P
  have exchange (e : Nat) : (A : Rat)*saving 13225 bs (extend b.prime ds e) =
      saving 13225 bs (extend b.prime ds e)*(A : Rat) := Rat.mul_comm ..
  rw [funext exchange, mass_mul_right, Rat.mul_comm _ (A : Rat)] at P
  obtain ⟨reply, bands⟩ := source i hi ds history
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr raw)
    (step_sound 13225 b bs ds (by decide : 0 < D) _ (A:=A) (points 0) P reply bands)

end CoveringSystems.SavingLedger.Core
