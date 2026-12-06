import CoveringSystems.SavingBroadFold
import CoveringSystems.SavingMaskCutoff
import CoveringSystems.SavingProfileWindow

noncomputable section
namespace CoveringSystems.SavingLedger.Computed
open DivisorModel RoughStage FarBand Census.Summary HeightAtoms ProfileCell

abbrev virtualPrime (i : Nat) := 29+i
abbrev width := 100004

structure Bank where
  broad : Columns
  price : Nat → (Nat → Nat) → Cell

def heightBank (g : Grid) (row : Columns) : Bank :=
  ⟨row, fun h _ => broadCell g row h⟩

private def projected (g : Grid) (p a : Nat) (old : Bank) (now : Columns)
    (h : Nat) (f : Nat → Nat) : Cell :=
  let k := Broad.stepWidth p a
  let child := fun e => if e < 9 ∧ h*(e+1) ≤ 4096 then
      old.price (h*(e+1)) (firstLayer p e f)
    else broadCell g old.broad (h*(e+1))
  let v : Cell := ⟨Broad.storePrice (ProfileCell.gainCost p a h k (p-29) f f child),
    fun i j => Broad.storePrice (ProfileCell.jetCost p a h k virtualPrime f child i j)⟩
  combine (broadCell g now h) v

def next (g : Grid) (q : Nat × Nat) (old : Bank) : Bank :=
  let now := Broad.calculateRow g q.1 q.2 old.broad
  if 13219 < q.1 then heightBank g now else ⟨now, projected g q.1 q.2 old now⟩

def fold (g : Grid) (qs : List (Nat × Nat)) (seed : Columns) : Bank :=
  qs.foldr (next g) (heightBank g seed)

def Good (g : Grid) (bs : List PrimeStage) (p : Nat) (v : Bank) :=
  Broad.Valid g bs p v.broad ∧ ∀ ds, Regular p ds → ∀ f : Nat → Nat,
    (∀ m, m < 29^2 → f m = upTo ds m) →
    ProfileCell.Valid virtualPrime width bs ds (v.price ds.length f)

private theorem heightGood {g bs p row} (good : Broad.Valid g bs p row) :
    Good g bs p (heightBank g row) :=
  ⟨good, fun ds reg _ _ => broad_valid good _ _ (by intro i _; unfold virtualPrime; omega) ds reg⟩

private theorem nextGood (g : Grid) (sorted : g.sorted) (located : g.located)
    (positive : ∀ i, i ≤ g.size → 0 < g.low i) {b : PrimeStage} {bs : List PrimeStage} {a q : Nat} {old : Bank}
    (prime : PrimeIndex.IsPrime b.prime) (big : 29 ≤ b.prime) (small : b.prime < width)
    (cap : a ≤ 5000) (rate : b.δ = (a : Rat)/10000) (depth : 60 ≤ b.depth)
    (later : b.prime < q) (future : Good g bs q old) :
    Good g (b::bs) b.prime (next g (b.prime,a) old) := by
  let now := Broad.calculateRow g b.prime a old.broad
  have B : Broad.Valid g (b::bs) b.prime now :=
    Broad.one b prime big rfl rate cap depth (Broad.stepWidth_le ..) later bs sorted located future.1
      (Broad.calculate_checked g positive b.prime a old.broad)
  unfold next
  split
  · exact heightGood B
  · refine ⟨B, ?_⟩
    intro ds reg f agree
    let child (e : Nat) : Cell := if e < 9 ∧ ds.length*(e+1) ≤ 4096 then
      old.price (ds.length*(e+1)) (firstLayer b.prime e f)
      else broadCell g old.broad (ds.length*(e+1))
    have R (e : Nat) := (reg.extend prime e).weaken (by omega : b.prime+1 ≤ q)
    have kids (e : Nat) : ProfileCell.Valid virtualPrime width bs (extend b.prime ds e) (child e) := by
      unfold child
      split
      · rw [←length_extend]
        apply future.2 _ (R e)
        intro m little
        rw [firstLayer_eq big e m little ds reg.positive]
        simp only [firstLayer, agree m little, agree (m/b.prime) (Nat.lt_of_le_of_lt (Nat.div_le_self ..) little)]
      · rw [←length_extend]
        exact broad_valid future.1 _ _ (by intro i _; unfold virtualPrime; omega) _ (R e)
    have all (m : Nat) (hm : m < 29^2) : f m ≤ upTo ds m ∧ upTo ds m ≤ f m := by rw [agree m hm]; simp
    apply combine_valid (broad_valid B _ _ (by intro i _; unfold virtualPrime; omega) ds reg)
    apply ProfileCell.one b big depth rate cap (Broad.stepWidth_le ..) ds reg.positive f f all virtualPrime
      (by intro i _; unfold virtualPrime; omega) (show b.prime-29 < width by omega)
      (by unfold virtualPrime; omega) bs child (fun e _ => kids e)
    · exact Broad.storePrice_le _
    · intro i _ j _; exact Broad.storePrice_le _

private theorem foldGood (front tail : List PrimeStage) (endPrime : Nat) (g : Grid) (seed : Columns)
    (sorted : g.sorted) (located : g.located) (positive : ∀ i, i ≤ g.size → 0 < g.low i)
    (valid : Broad.Valid g tail endPrime seed) (order : front.Pairwise (fun b c => b.prime < c.prime))
    (bounds : ∀ b ∈ front, PrimeIndex.IsPrime b.prime ∧ 29 ≤ b.prime ∧ b.prime < endPrime ∧
      b.prime < width ∧ b.δ = ((R4.caps b.prime).val : Rat)/10000 ∧ 60 ≤ b.depth) :
    Good g (front++tail) (Broad.firstPrime front endPrime) (fold g (front.map StrikeGrid.schedulePair) seed) := by
  induction front with
  | nil => exact heightGood valid
  | cons b rest ih =>
    obtain ⟨pr,big,last,small,rate,deep⟩ := bounds b (by simp)
    obtain ⟨ahead,ordered⟩ := List.pairwise_cons.mp order
    exact nextGood g sorted located positive pr big small (Nat.le_of_lt_succ (R4.caps b.prime).isLt)
      rate deep (Broad.first_gt last ahead) (ih ordered (fun c h => bounds c (List.mem_cons_of_mem _ h)))

private theorem Good.weaken {g bs p q v} (proof : Good g bs q v) (low : p ≤ q) :
    Good g bs p v :=
  ⟨⟨fun i ds iv reg => proof.1.1 i ds iv (reg.weaken low),
    fun j layer i within r rp ds reg len => proof.1.2 j layer i within r rp ds (reg.weaken low) len⟩,
    fun ds reg f agree => proof.2 ds (reg.weaken low) f agree⟩

theorem scheduled {lo hi H : Nat} (range : lo ≤ hi) (rough : 28 ≤ lo) (short : hi ≤ 100003)
    (depth : 60 ≤ H) (g : Grid) (seed : Columns) (sorted : g.sorted) (located : g.located)
    (positive : ∀ i, i ≤ g.size → 0 < g.low i)
    (valid : Broad.Valid g (R4.between hi 300000000 H) (hi+1) seed) :
    Good g (R4.between lo 300000000 H) (lo+1) (fold g (Middle.keys lo hi) seed) := by
  let front := R4.between lo hi H
  have proof := foldGood front _ (hi+1) g seed sorted located positive valid
    (Broad.scheduled_order lo hi H) (by
      intro b hb
      obtain ⟨l,u,pr,rate,deep⟩ := Broad.scheduled_stage b hb
      exact ⟨pr,by omega,by omega,by unfold width; omega,rate,by omega⟩)
  have low : lo+1 ≤ Broad.firstPrime front (hi+1) :=
    Broad.first_gt (by omega) (fun b hb => (Broad.scheduled_stage b hb).1)
  rw [←Middle.actual_keys short H,
    StrikeGrid.between_append range (by omega : hi ≤ 300000000) H]
  exact proof.weaken low

/-- The input to the numerical comparison is independent of the schedule depth. -/
def root : Bank := fold FarBand.Rows.grid (Middle.keys 28 100003) (Broad.fromFar FarBand.Rows.col100004)

theorem root_good {H : Nat} (depth : 60 ≤ H) :
    Good FarBand.Rows.grid (R4.between 28 300000000 H) 29 root :=
  scheduled (by decide : 28 ≤ 100003) (by decide) (by decide) depth
    FarBand.Rows.grid _ FarBand.Rows.sorted FarBand.Rows.located
    (fun i bound => Nat.lt_of_lt_of_le (by decide +kernel : 0 < FarBand.Rows.grid.low 0)
      (FarBand.Rows.sorted 0 i (Nat.zero_le _) bound))
    (Broad.far_start depth (FarBand.Rows.bound100004 (by omega)))

end CoveringSystems.SavingLedger.Computed
