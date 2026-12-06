import CoveringSystems.SavingWordCounts
import CoveringSystems.SavingSparseProjection

noncomputable section
namespace CoveringSystems.SavingLedger.ProfileCell.Sparse
open DivisorModel RoughStage RoughStage.WordCounts FarBand Census.Summary PackedLanes

structure Domain where
  limit : Nat
  rates : Nat

def Domain.Ask (d : Domain) (m r : Nat) := m≤d.limit ∧ r≤get d.rates m

structure Key where
  height : Nat
  cut : Nat
  counts : Nat
  requests : Nat

def Key.Known (s : Key) (domain : Domain) := CutoffCounts domain.Ask s.cut s.height (get s.counts)

structure Book where
  size : Nat
  domain : Domain
  key : Nat → Key
  price : Nat → Cell

def Book.Valid (book : Book) (labels : Nat → Nat) (width p : Nat) (bs : List PrimeStage) :=
  ∀ i, i<book.size → ∀ ds, Regular p ds → (book.key i).Known book.domain ds →
    ProfileCell.Valid labels width bs ds (book.price i)

def heightValid (values : Nat → Cell) (labels : Nat → Nat) (width p : Nat) (bs : List PrimeStage) :=
  ∀ ds, Regular p ds → ProfileCell.Valid labels width bs ds (values ds.length)

def edgeTest (p e : Nat) (after : Domain) (src dst : Key) :=
  let n:=src.cut+1
  let extended:=grow p e src.cut src.counts (src.cut/p+1) (closedStripe p n)
  decide (dst.height=src.height*(e+1) ∧ dst.height<32768 ∧ src.cut<841 ∧ dst.cut≤src.cut ∧
    dst.counts%radix^(dst.cut+1)=extended%radix^(dst.cut+1)) &&
    dropOK n (dst.cut+1) dst.height extended (after.rates%radix^n)

theorem edge_sound {p e ds} {before after : Domain} {src dst : Key} (rough : 29≤p)
    (reg : Regular p ds) (ord : ∀ m r, after.Ask m r → before.Ask m r)
    (rates : ∀ m, m<841 → get after.rates m<16384)
    (parent : src.Known before ds) (checked : edgeTest p e after src dst=true) :
    dst.Known after (extend p ds e) := by
  obtain ⟨header,drop⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨height,small,cut,shrinks,eq⟩:=of_decide_eq_true header
  change dropOK (src.cut+1) (dst.cut+1) dst.height _ (after.rates%radix^(src.cut+1))=true at drop
  rw [height,prefix_pack] at drop
  unfold Key.Known; rw [height]
  apply WordCounts.edge parent rough reg.positive cut shrinks ord (fun _ _ h => h.2)
    (fun m hi => Nat.lt_succ_of_le (Nat.div_le_div_right hi)) (fun j _ => closedStripe_eq (by omega) _ j)
    (by omega) _ eq drop
  intro m hm
  have pLow:=Nat.le_trans (Nat.div_le_self m p) hm
  have a:=parent.known m hm
  have b:=parent.known (m/p) pLow
  have c:=reg.count m
  have d:=reg.count (m/p)
  have t:=rates m (by omega)
  unfold firstLayer
  split <;> omega

structure Params where
  p : Nat
  a : Nat
  width : Nat
  rank : Nat
  terms : Nat

def Params.surplus (s : Params) := (s.a*s.p+9999)/10000

def linked (links : Nat → Nat) (next : Book) (fallback : Nat → Cell) (h e : Nat) : Cell :=
  let tag:=links e
  if tag=0 then fallback (h*(e+1)) else next.price (tag-1)

def linkTest (s : Params) (next : Book) (src : Key) (links : Nat → Nat) (e : Nat) :=
  let tag:=links e
  tag==0 || (decide (tag-1<next.size) && edgeTest s.p e next.domain src (next.key (tag-1)))

def offer (s : Params) (labels : Nat → Nat) (src : Key) (child : Nat → Cell) :=
  let h:=src.height
  let lo:=lowCount src.cut (get src.counts)
  let hi:=highCount src.cut h (13224/s.p) s.surplus (get src.counts)
  cell (natGain s.p s.a h s.terms s.rank lo hi child) (src.requests.testBit ·)
    (fun i j => jetCost s.p s.a h s.terms labels hi child i j)

def priceTest (s : Params) (full : Nat) (labels : Nat → Nat) (src : Key)
    (child : Nat → Cell) (base value : Cell) :=
  let x:=offer s labels src child
  decide (value.gain≤max base.gain x.gain) && rangeOK (fun i =>
    rangeOK (fun j => decide (value.jet i j≤max (base.jet i j) (x.jet (min i (s.width-1)) j))) 0 3) 0 full

/-- The stored cell contains only improvements over the height price, with two
fields per requested direction. The remaining fields follow from the row rule. -/
def represented (s : Params) (src : Key) (base stored : Cell) : Cell :=
  combine base (repeatLast s.width (cell stored.gain (src.requests.testBit ·) stored.jet))

def compactTest (s : Params) (labels : Nat → Nat) (src : Key) (child : Nat → Cell) (stored : Cell) :=
  let offer:=offer s labels src child
  decide (stored.gain≤offer.gain) && rangeOK (fun i =>
    if src.requests.testBit i then rangeOK (fun j => decide (stored.jet i j≤offer.jet i j)) 0 2 else true) 0 s.width

private theorem max_same {x y : Nat} (c : Nat) (le : x≤y) : max c x≤max c y := by omega

theorem compact_prices {s : Params} {labels : Nat → Nat} {src : Key} {child : Nat → Cell} {stored : Cell}
    (positive : 0<s.width) (base : Cell) (full : Nat) (tested : compactTest s labels src child stored=true) :
    priceTest s full labels src child base (represented s src base stored)=true := by
  obtain ⟨pay,points⟩:=Bool.and_eq_true_iff.mp tested
  have amount:=of_decide_eq_true pay
  unfold priceTest
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (max_same _ amount),?_⟩
  apply List.all_eq_true.mpr; intro i _; apply List.all_eq_true.mpr; intro j _
  apply decide_eq_true; apply max_same
  let rank:=min i (s.width-1)
  have within : rank<s.width := by have := Nat.min_le_right i (s.width-1); omega
  by_cases active : src.requests.testBit rank=true
  · have row:=each points rank within
    change (if src.requests.testBit rank then _ else true)=true at row
    rw [ite_eq_left active] at row
    have bound:=of_decide_eq_true (each row (min j 1) (by have := Nat.min_le_right j 1;omega))
    change (if src.requests.testBit rank then stored.jet rank (min j 1) else 0) ≤ _
    rw [ite_eq_left active]
    change stored.jet rank (min j 1) ≤ (offer s labels src child).jet rank j
    simpa only [offer,cell,active,ite_true,Nat.min_assoc,Nat.min_self] using bound
  · change (if src.requests.testBit rank then _ else 0) ≤ _
    rw [ite_eq_right active]; exact Nat.zero_le _

def calculated (s : Params) (labels : Nat → Nat) (src : Key) (child : Nat → Cell) (base : Cell) :=
  combine base (repeatLast s.width (offer s labels src child))

theorem calculated_prices (s : Params) (full : Nat) (labels : Nat → Nat) (src : Key)
    (child : Nat → Cell) (base : Cell) : priceTest s full labels src child base (calculated s labels src child base)=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (Nat.le_refl _),?_⟩
  apply List.all_eq_true.mpr; intro i _; apply List.all_eq_true.mpr; intro j _
  exact decide_eq_true (Nat.le_refl _)

/-- A whole block can apply this row rule at successive actual primes. The
child identities carry their divisor-count proofs as well as their prices. -/
theorem rowWithEdges {s : Params} {labels : Nat → Nat} {full q : Nat} {b : PrimeStage} {bs : List PrimeStage}
    {before : Domain} {next : Book} {fallback base : Nat → Cell} {src : Key} {value : Cell}
    (links : Nat → Nat) (bp : b.prime=s.p) (prime : PrimeIndex.IsPrime s.p) (big : 29≤s.p)
    (depth : 60≤b.depth) (rate : b.δ=(s.a:Rat)/10000) (cap : s.a≤5000) (short : s.terms≤60)
    (pos : 0<s.width) (width : s.width≤full) (rank : s.rank<s.width) (label : labels s.rank≤s.p)
    (positive : ∀ i, i<full → 0<labels i) (monotone : ∀ i j, i≤j → j<full → labels i≤labels j)
    (later : s.p<q) (ask : before.Ask (13224/s.p) s.surplus)
    (future : next.Valid labels full q bs) (outside : heightValid fallback labels full q bs)
    (broad : heightValid base labels full s.p (b::bs))
    (geometry : ∀ e, e≤s.terms → links e≠0 → ∀ ds, Regular s.p ds → src.Known before ds →
      links e-1<next.size ∧ (next.key (links e-1)).Known next.domain (extend s.p ds e))
    (numeric : priceTest s full labels src (linked links next fallback src.height) (base src.height) value=true)
    (ds : List Nat) (reg : Regular s.p ds) (key : src.Known before ds) :
    ProfileCell.Valid labels full (b::bs) ds value := by
  let child:=linked links next fallback src.height
  have eachChild (e : Nat) (he : e≤s.terms) : ProfileCell.Valid labels s.width bs (extend b.prime ds e) (child e) := by
    have ext := (reg.extend prime e).weaken (by omega : s.p+1≤q)
    have fullChild : ProfileCell.Valid labels full bs (extend s.p ds e) (child e) := by
      by_cases kept : links e=0
      · change ProfileCell.Valid labels full bs _ (if links e=0 then _ else _)
        rw [ite_eq_left kept,←key.length,←length_extend]
        exact outside _ ext
      · obtain ⟨bound,target⟩ := geometry e he kept ds reg key
        change ProfileCell.Valid labels full bs _ (if links e=0 then _ else _)
        rw [ite_eq_right kept]; exact future _ bound _ ext target
    rw [bp]; exact ⟨fullChild.1,fun i hi => fullChild.2 i (by omega)⟩
  have projected : ProfileCell.Valid labels s.width (b::bs) ds (offer s labels src child) := by
    unfold offer
    apply one (b:=b) (h:=src.height) (f:=get src.counts) (k:=s.terms)
      key (bp ▸ reg) (bp ▸ ask) (bp ▸ big) depth rate cap short (fun i hi => positive i (by omega)) rank (bp ▸ label) child eachChild
    · rw [bp]; exact Nat.le_refl _
    · intro i _ _ j _; rw [bp]; exact Nat.le_refl _
  obtain ⟨pay,jets⟩:=Bool.and_eq_true_iff.mp numeric
  apply finish pos monotone (by simpa only [key.length] using broad ds reg) projected (of_decide_eq_true pay)
  intro i hi j hj; exact of_decide_eq_true (each (each jets i hi) j hj)

theorem row {s : Params} {labels : Nat → Nat} {full q : Nat} {b : PrimeStage} {bs : List PrimeStage}
    {before : Domain} {next : Book} {fallback base : Nat → Cell} {src : Key} {value : Cell}
    (links : Nat → Nat) (bp : b.prime=s.p) (prime : PrimeIndex.IsPrime s.p) (big : 29≤s.p)
    (depth : 60≤b.depth) (rate : b.δ=(s.a:Rat)/10000) (cap : s.a≤5000) (short : s.terms≤60)
    (pos : 0<s.width) (width : s.width≤full) (rank : s.rank<s.width) (label : labels s.rank≤s.p)
    (positive : ∀ i, i<full → 0<labels i) (monotone : ∀ i j, i≤j → j<full → labels i≤labels j)
    (later : s.p<q) (ask : before.Ask (13224/s.p) s.surplus)
    (ord : ∀ m r, next.domain.Ask m r → before.Ask m r) (rates : ∀ m, m<841 → get next.domain.rates m<16384)
    (future : next.Valid labels full q bs) (outside : heightValid fallback labels full q bs)
    (broad : heightValid base labels full s.p (b::bs))
    (geometry : rangeOK (linkTest s next src links) 0 (s.terms+1)=true)
    (numeric : priceTest s full labels src (linked links next fallback src.height) (base src.height) value=true)
    (ds : List Nat) (reg : Regular s.p ds) (key : src.Known before ds) :
    ProfileCell.Valid labels full (b::bs) ds value := by
  apply rowWithEdges links bp prime big depth rate cap short pos width rank label positive monotone later ask future outside broad _ numeric ds reg key
  intro e he kept xs regular known
  have checked:=each geometry e (by omega)
  obtain ⟨bound,ok⟩:=Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp checked).resolve_left (by simp [kept]))
  exact ⟨of_decide_eq_true bound,edge_sound big regular ord rates known ok⟩

end CoveringSystems.SavingLedger.ProfileCell.Sparse
