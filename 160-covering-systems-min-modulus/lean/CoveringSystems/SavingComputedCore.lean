import CoveringSystems.SavingProjectionFold
import CoveringSystems.SavingBeyondCutoff
import CoveringSystems.SavingRows.Responses
import CoveringSystems.SavingCases.P17.All
import CoveringSystems.SavingCases.P19.All
import CoveringSystems.SavingCases.P23.All
import CoveringSystems.SecantRemainder

noncomputable section
namespace CoveringSystems.SavingLedger.Computed
open DivisorModel Census.Summary Core Core.Calculated FarBand HeightAtoms
set_option maxRecDepth 8000

private noncomputable def smallPrimes : List Nat := [2,3,5,7,11,13,17,19,23]
private noncomputable def cutoff := 1000000000

private noncomputable def terminalPrice (i : Nat) :=
  let ds := decode smallPrimes.reverse (Terminal.table.key i)
  1024*(root.price ds.length (upTo ds)).gain

private theorem testedPrimes {ps : List Nat} (test : ps.all Schedule.primeTest=true) :
    ∀ q ∈ ps, PrimeIndex.IsPrime q :=
  fun q h => (Schedule.primeTest_spec q).mp (List.all_eq_true.mp test q h)

private theorem small_prime (q : Nat) (hq : q ∈ smallPrimes) : q < 29 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show smallPrimes.all (fun x => decide (x<29))=true from by decide +kernel) q hq)

theorem tail_eq (H : Nat) : tail H = R4.between 28 300000000 H := by
  have empty : R4.between 23 28 H=[] := List.map_eq_nil_iff.mp
    ((Middle.actual_keys (lo:=23) (by decide : 28≤100003) H).trans (by decide +kernel))
  unfold tail
  rw [StrikeGrid.between_append (by decide : 23≤28) (by decide : 28≤300000000), empty, List.nil_append]

private theorem terminal_good {H : Nat} (depth : 60 ≤ H) :
    Core.Valid smallPrimes (tail H) (withValues Terminal.table terminalPrice) := by
  rw [tail_eq]
  intro i _ ds history
  have pr := testedPrimes (ps:=smallPrimes) (by decide +kernel)
  have order : smallPrimes.Pairwise (· < ·) := by decide +kernel
  change History smallPrimes (Terminal.table.key i) ds at history
  have reg := history_regular history pr order small_prime
  have pay := ((root_good depth).2 ds reg (upTo ds) (by intro m _; rfl)).1
  change ((1024*(root.price (decode smallPrimes.reverse (Terminal.table.key i)).length
    (upTo (decode smallPrimes.reverse (Terminal.table.key i)))).gain : Nat) : Rat) ≤ _
  rw [history.decode_eq pr order, Rat.natCast_mul, Rat.natCast_ofNat]
  have x := Rat.mul_le_mul_of_nonneg_left pay (by decide : (0 : Rat) ≤ 1024)
  change _ ≤ 1024*(17592186044416*saving 13225 _ ds) at x
  change _ ≤ 18014398509481984*saving 13225 _ ds
  grind only

private noncomputable def heightPrice (h : Nat) :=
  if h ≤ 4096 then 1024*FarBand.Rows.grid.gain root.broad.gains h else 0

private theorem height_good {H : Nat} (depth : 60 ≤ H) : Beyond smallPrimes (tail H) cutoff heightPrice := by
  rw [tail_eq]
  apply Beyond.mono (beyond_terminal (testedPrimes (ps:=smallPrimes) (by decide +kernel))
    (by decide +kernel) small_prime (root_good depth).1)
  intro h; unfold heightPrice; split <;> omega

private noncomputable def lowerHeight (p a : Nat) (future : Nat → Nat) (h : Nat) :=
  if h ≤ 4096 then FixedLaw.lower p a 21 (fun e => future (h*(e+1))) else 0

private theorem lower_good {ps bs future} {a : Nat} (b : PrimeStage) (cap : a ≤ 5000)
    (rate : b.δ = (a:Rat)/10000) (small : b.δ ≤ b.u) (depth : 60 ≤ b.depth)
    (later : Beyond (ps++[b.prime]) bs cutoff future) :
    Beyond ps (b::bs) cutoff (lowerHeight b.prime a future) := by
  apply Beyond.mono (beyond_step b cap rate small (by decide) (by omega : 21 ≤ b.depth+1) later)
  intro h; unfold lowerHeight; split <;> omega

private noncomputable def prices (ps : List Nat) (p a : Nat) (r nextTable : Table) (u : Nodes)
    (reply future beyond : Nat → Nat) (i : Nat) :=
  tailAmount ps p a cutoff 2 (r.key i) (withValues nextTable future) (withReply u reply) beyond i

private theorem genericOverlay {ps : List Nat} (b : PrimeStage) {bs : List PrimeStage} {a cut extra : Nat}
    (r next : Table) (u : Nodes) (value reply future beyond : Nat → Nat)
    (prime : ∀ p ∈ ps, PrimeIndex.IsPrime p) (order : ps.Pairwise (· < ·)) (depth : 60 ≤ b.depth)
    (checked : rangeOK (check b.prime a r next u) 0 r.size = true)
    (numeric : rangeOK (tailPriceTest ps b.prime a cut extra (withValues r value) (withValues next future) (withReply u reply) beyond) 0 r.size=true)
    (source : Core.Sources ps b bs a (withValues r value) (withReply u reply))
    (later : Core.Valid (ps++[b.prime]) bs (withValues next future)) (heavy : Beyond (ps++[b.prime]) bs cut beyond) :
    Core.Valid ps (b::bs) (withValues r value) :=
  propagate_tail (ps:=ps) (b:=b) (bs:=bs) (a:=a) (cut:=cut) (extra:=extra)
    (r:=withValues r value) (next:=withValues next future) (original:=r) (originalNext:=next)
    (u:=withReply u reply) (v:=beyond) rfl rfl rfl rfl (originalNodes:=u) rfl rfl
    prime order depth checked numeric source later heavy

private theorem priced_test (ps : List Nat) (p a : Nat) (r nextTable : Table) (u : Nodes)
    (reply future beyond : Nat → Nat) :
    rangeOK (tailPriceTest ps p a cutoff 2 (withValues r (prices ps p a r nextTable u reply future beyond))
      (withValues nextTable future) (withReply u reply) beyond) 0 r.size = true := by
  apply List.all_eq_true.mpr
  intro i _
  exact decide_eq_true (And.intro (Nat.min_le_left 60 (u.count i+2))
    (Nat.le_refl (tailAmount ps p a cutoff 2 (r.key i) (withValues nextTable future) (withReply u reply) beyond i)))

private theorem priced {ps : List Nat} {b : PrimeStage} {bs a}
    (r nextTable : Table) (u : Nodes) (reply future beyond : Nat → Nat)
    (pr : ∀ q ∈ ps, PrimeIndex.IsPrime q) (order : ps.Pairwise (· < ·)) (depth : 60 ≤ b.depth)
    (original : rangeOK (check b.prime a r nextTable u) 0 r.size = true)
    (sources : Sources ps b bs a (withValues r (prices ps b.prime a r nextTable u reply future beyond)) (withReply u reply))
    (later : Core.Valid (ps++[b.prime]) bs (withValues nextTable future))
    (heavy : Beyond (ps++[b.prime]) bs cutoff beyond) :
    Core.Valid ps (b::bs) (withValues r (prices ps b.prime a r nextTable u reply future beyond)) :=
  genericOverlay (ps:=ps) (bs:=bs) (a:=a) (cut:=cutoff) (extra:=2) b r nextTable u
    (prices ps b.prime a r nextTable u reply future beyond) reply future beyond pr order depth original
    (priced_test ps b.prime a r nextTable u reply future beyond) sources later heavy

/-- Values at the terminal smooth keys and at heights outside the smooth book. -/
structure TerminalBound where
  smooth : Nat → Nat
  large : Nat → Nat

def TerminalBound.Valid (t : TerminalBound) (H : Nat) :=
  Core.Valid [2,3,5,7,11,13,17,19,23] (tail H) (withValues Terminal.table t.smooth) ∧
  Beyond [2,3,5,7,11,13,17,19,23] (tail H) 1000000000 t.large

private noncomputable def val23 (t : TerminalBound) := prices [2,3,5,7,11,13,17,19] 23 62 P23.table Terminal.table P23.nodes P23.nodes.response t.smooth t.large

private noncomputable def height23 (t : TerminalBound) := lowerHeight 23 62 t.large
private theorem height23Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) : Beyond [2,3,5,7,11,13,17,19] (suffix23 H) cutoff (height23 t) :=
  lower_good (ps:=[2,3,5,7,11,13,17,19]) (bs:=tail H) (future:=t.large) (a:=62) (stage23 H) (by decide : 62 ≤ 5000) rfl
    (by change (62:Rat)/10000 ≤ (23:Rat)⁻¹; decide +kernel) depth initial.2

private theorem val23Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [2,3,5,7,11,13,17,19] (suffix23 H) (withValues P23.table (val23 t)) := by
  apply priced (ps:=[2,3,5,7,11,13,17,19]) (bs:=tail H) P23.table Terminal.table P23.nodes P23.nodes.response t.smooth t.large (b:=stage23 H) (a:=62)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P23.checked _ initial.1 initial.2
  apply from_responses (b0:=stage23 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P23.allLoads (val23 t) P23.nodes.response (fun i => Nat.le_refl _)
  · exact responses23_all depth

private noncomputable def val19 (t : TerminalBound) := prices [2,3,5,7,11,13,17] 19 44 P19.table P23.table P19.nodes P19.nodes.response (val23 t) (height23 t)

private noncomputable def height19 (t : TerminalBound) := lowerHeight 19 44 (height23 t)
private theorem height19Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) : Beyond [2,3,5,7,11,13,17] (suffix19 H) cutoff (height19 t) :=
  lower_good (ps:=[2,3,5,7,11,13,17]) (bs:=suffix23 H) (future:=(height23 t)) (a:=44) (stage19 H) (by decide : 44 ≤ 5000) rfl
    (by change (44:Rat)/10000 ≤ (19:Rat)⁻¹; decide +kernel) depth (height23Good depth initial)

private theorem val19Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [2,3,5,7,11,13,17] (suffix19 H) (withValues P19.table (val19 t)) := by
  apply priced (ps:=[2,3,5,7,11,13,17]) (bs:=suffix23 H) P19.table P23.table P19.nodes P19.nodes.response (val23 t) (height23 t) (b:=stage19 H) (a:=44)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P19.checked _ (val23Good depth initial) (height23Good depth initial)
  apply from_responses (b0:=stage19 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P19.allLoads (val19 t) P19.nodes.response (fun i => Nat.le_refl _)
  · exact responses19_all depth

private noncomputable def val17 (t : TerminalBound) := prices [2,3,5,7,11,13] 17 46 P17.table P19.table P17.nodes P17.nodes.response (val19 t) (height19 t)

private noncomputable def height17 (t : TerminalBound) := lowerHeight 17 46 (height19 t)
private theorem height17Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) : Beyond [2,3,5,7,11,13] (suffix17 H) cutoff (height17 t) :=
  lower_good (ps:=[2,3,5,7,11,13]) (bs:=suffix19 H) (future:=(height19 t)) (a:=46) (stage17 H) (by decide : 46 ≤ 5000) rfl
    (by change (46:Rat)/10000 ≤ (17:Rat)⁻¹; decide +kernel) depth (height19Good depth initial)

private theorem val17Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [2,3,5,7,11,13] (suffix17 H) (withValues P17.table (val17 t)) := by
  apply priced (ps:=[2,3,5,7,11,13]) (bs:=suffix19 H) P17.table P19.table P17.nodes P17.nodes.response (val19 t) (height19 t) (b:=stage17 H) (a:=46)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P17.checked _ (val19Good depth initial) (height19Good depth initial)
  apply from_responses (b0:=stage17 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P17.allLoads (val17 t) P17.nodes.response (fun i => Nat.le_refl _)
  · exact responses17_all depth

private noncomputable def val13 (t : TerminalBound) := prices [2,3,5,7,11] 13 16 P13.table P17.table P13.nodes (fun _ => 0) (val17 t) (height17 t)

private noncomputable def height13 (t : TerminalBound) := lowerHeight 13 16 (height17 t)
private theorem height13Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) : Beyond [2,3,5,7,11] (suffix13 H) cutoff (height13 t) :=
  lower_good (ps:=[2,3,5,7,11]) (bs:=suffix17 H) (future:=(height17 t)) (a:=16) (stage13 H) (by decide : 16 ≤ 5000) rfl
    (by change (16:Rat)/10000 ≤ (13:Rat)⁻¹; decide +kernel) depth (height17Good depth initial)

private theorem val13Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [2,3,5,7,11] (suffix13 H) (withValues P13.table (val13 t)) := by
  apply priced (ps:=[2,3,5,7,11]) (bs:=suffix17 H) P13.table P17.table P13.nodes (fun _ => 0) (val17 t) (height17 t) (b:=stage13 H) (a:=16)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P13.checked _ (val17Good depth initial) (height17Good depth initial)
  apply from_responses (b0:=stage13 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P13.allLoads (val13 t) (fun _ => 0) (fun i => Nat.zero_le _)
  · intro i _ positive; change 0<0 at positive; omega

private noncomputable def val11 (t : TerminalBound) := prices [2,3,5,7] 11 11 P11.table P13.table P11.nodes (fun _ => 0) (val13 t) (height13 t)

private noncomputable def height11 (t : TerminalBound) := lowerHeight 11 11 (height13 t)
private theorem height11Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) : Beyond [2,3,5,7] (suffix11 H) cutoff (height11 t) :=
  lower_good (ps:=[2,3,5,7]) (bs:=suffix13 H) (future:=(height13 t)) (a:=11) (stage11 H) (by decide : 11 ≤ 5000) rfl
    (by change (11:Rat)/10000 ≤ (11:Rat)⁻¹; decide +kernel) depth (height13Good depth initial)

private theorem val11Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [2,3,5,7] (suffix11 H) (withValues P11.table (val11 t)) := by
  apply priced (ps:=[2,3,5,7]) (bs:=suffix13 H) P11.table P13.table P11.nodes (fun _ => 0) (val13 t) (height13 t) (b:=stage11 H) (a:=11)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P11.checked _ (val13Good depth initial) (height13Good depth initial)
  apply from_responses (b0:=stage11 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P11.allLoads (val11 t) (fun _ => 0) (fun i => Nat.zero_le _)
  · intro i _ positive; change 0<0 at positive; omega

private noncomputable def val7 (t : TerminalBound) := prices [2,3,5] 7 5 P07.table P11.table P07.nodes (fun _ => 0) (val11 t) (height11 t)

private noncomputable def height7 (t : TerminalBound) := lowerHeight 7 5 (height11 t)
private theorem height7Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) : Beyond [2,3,5] (suffix7 H) cutoff (height7 t) :=
  lower_good (ps:=[2,3,5]) (bs:=suffix11 H) (future:=(height11 t)) (a:=5) (stage7 H) (by decide : 5 ≤ 5000) rfl
    (by change (5:Rat)/10000 ≤ (7:Rat)⁻¹; decide +kernel) depth (height11Good depth initial)

private theorem val7Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [2,3,5] (suffix7 H) (withValues P07.table (val7 t)) := by
  apply priced (ps:=[2,3,5]) (bs:=suffix11 H) P07.table P11.table P07.nodes (fun _ => 0) (val11 t) (height11 t) (b:=stage7 H) (a:=5)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P07.checked _ (val11Good depth initial) (height11Good depth initial)
  apply from_responses (b0:=stage7 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P07.allLoads (val7 t) (fun _ => 0) (fun i => Nat.zero_le _)
  · intro i _ positive; change 0<0 at positive; omega

private noncomputable def val5 (t : TerminalBound) := prices [2,3] 5 2 P05.table P07.table P05.nodes (fun _ => 0) (val7 t) (height7 t)

private noncomputable def height5 (t : TerminalBound) := lowerHeight 5 2 (height7 t)
private theorem height5Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) : Beyond [2,3] (suffix5 H) cutoff (height5 t) :=
  lower_good (ps:=[2,3]) (bs:=suffix7 H) (future:=(height7 t)) (a:=2) (stage5 H) (by decide : 2 ≤ 5000) rfl
    (by change (2:Rat)/10000 ≤ (5:Rat)⁻¹; decide +kernel) depth (height7Good depth initial)

private theorem val5Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [2,3] (suffix5 H) (withValues P05.table (val5 t)) := by
  apply priced (ps:=[2,3]) (bs:=suffix7 H) P05.table P07.table P05.nodes (fun _ => 0) (val7 t) (height7 t) (b:=stage5 H) (a:=2)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P05.checked _ (val7Good depth initial) (height7Good depth initial)
  apply from_responses (b0:=stage5 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P05.allLoads (val5 t) (fun _ => 0) (fun i => Nat.zero_le _)
  · intro i _ positive; change 0<0 at positive; omega

private noncomputable def val3 (t : TerminalBound) := prices [2] 3 1 P03.table P05.table P03.nodes (fun _ => 0) (val5 t) (height5 t)

private noncomputable def height3 (t : TerminalBound) := lowerHeight 3 1 (height5 t)
private theorem height3Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) : Beyond [2] (suffix3 H) cutoff (height3 t) :=
  lower_good (ps:=[2]) (bs:=suffix5 H) (future:=(height5 t)) (a:=1) (stage3 H) (by decide : 1 ≤ 5000) rfl
    (by change (1:Rat)/10000 ≤ (3:Rat)⁻¹; decide +kernel) depth (height5Good depth initial)

private theorem val3Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [2] (suffix3 H) (withValues P03.table (val3 t)) := by
  apply priced (ps:=[2]) (bs:=suffix5 H) P03.table P05.table P03.nodes (fun _ => 0) (val5 t) (height5 t) (b:=stage3 H) (a:=1)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P03.checked _ (val5Good depth initial) (height5Good depth initial)
  apply from_responses (b0:=stage3 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P03.allLoads (val3 t) (fun _ => 0) (fun i => Nat.zero_le _)
  · intro i _ positive; change 0<0 at positive; omega

private noncomputable def val2 (t : TerminalBound) := prices [] 2 1 P02.table P03.table P02.nodes (fun _ => 0) (val3 t) (height3 t)

private theorem val2Good {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    Core.Valid [] (suffix2 H) (withValues P02.table (val2 t)) := by
  apply priced (ps:=[]) (bs:=suffix3 H) P02.table P03.table P02.nodes (fun _ => 0) (val3 t) (height3 t) (b:=stage2 H) (a:=1)
    (testedPrimes (by decide +kernel)) (by decide +kernel) depth P02.checked _ (val3Good depth initial) (height3Good depth initial)
  apply from_responses (b0:=stage2 0) (by decide +kernel) depth rfl (by decide +kernel)
  · exact replace_loads P02.allLoads (val2 t) (fun _ => 0) (fun i => Nat.zero_le _)
  · intro i _ positive; change 0<0 at positive; omega

/-- Price the checked smooth tree from any certified terminal prices. -/
noncomputable def priceFrom (t : TerminalBound) : Nat := val2 t 0

theorem priceFrom_lower {t : TerminalBound} {H : Nat} (depth : 60 ≤ H) (initial : t.Valid H) :
    (priceFrom t : Rat) ≤ (A : Rat)*saving 13225 (R4.finiteStages 300000000 H) [1] := by
  have eq : R4.finiteStages 300000000 H = suffix2 H :=
    (R4.split_prefix (by decide : 23 ≤ 300000000) H).trans (by rfl)
  rw [eq]
  exact val2Good depth initial 0 (by change 0 < P02.table.size; decide +kernel) [1] History.start

/-- The finite broad and projected recurrences provide prices at every terminal key. -/
noncomputable def reference : TerminalBound := ⟨terminalPrice, heightPrice⟩

theorem reference_valid {H : Nat} (depth : 60 ≤ H) : reference.Valid H :=
  ⟨terminal_good depth, height_good depth⟩

noncomputable def rootPrice : Nat := priceFrom reference

theorem rootPrice_lower {H : Nat} (depth : 60 ≤ H) :
    (rootPrice : Rat) ≤ (A : Rat)*saving 13225 (R4.finiteStages 300000000 H) [1] :=
  priceFrom_lower depth (reference_valid depth)

theorem cover_of_priceFrom {t : TerminalBound} (verified : ∀ H, 300000000 ≤ H → t.Valid H)
    (enough : 382242994889741 < priceFrom t)
    (S : List (Nat × Int)) (hmod : ∀ p ∈ S, 1 < p.1)
    (hdist : (S.map Prod.fst).Nodup)
    (hcov : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ (n - p.2)) :
    ∃ p ∈ S, p.1 ≤ 13224 := by
  apply R4.minimum_modulus_of_secant_saving _ S hmod hdist hcov
  intro H depth
  have lower := priceFrom_lower (t:=t) (H:=H) (by omega) (verified H depth)
  have strict : (382242994889741 : Rat) < (priceFrom t : Rat) := Rat.natCast_lt_natCast.mpr enough
  change (382242994889741 : Rat) < (A : Rat)*saving 13225 _ [1]
  grind only

theorem cover_of_rootPrice (enough : 382242994889741 < rootPrice)
    (S : List (Nat × Int)) (hmod : ∀ p ∈ S, 1 < p.1)
    (hdist : (S.map Prod.fst).Nodup)
    (hcov : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ (n - p.2)) :
    ∃ p ∈ S, p.1 ≤ 13224 :=
  cover_of_priceFrom (t:=reference) (fun _ depth => reference_valid (by omega)) enough S hmod hdist hcov

end CoveringSystems.SavingLedger.Computed
