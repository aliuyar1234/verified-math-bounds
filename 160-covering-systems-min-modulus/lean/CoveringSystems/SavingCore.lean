import CoveringSystems.ResponseLayers
import CoveringSystems.CensusRows

namespace CoveringSystems.SavingLedger.Core
open DivisorModel PrimeStage HeightAtoms

abbrev D : Nat := 2^64
abbrev A : Nat := 2^54

structure Table where
  size : Nat
  key : Nat → Nat
  value : Nat → Nat

inductive History : List Nat → Nat → List Nat → Prop where
  | start : History [] 1 [1]
  | advance {primes n ds} : History primes n ds → (q e : Nat) →
      History (primes++[q]) (n*q^e) (extend q ds e)

def Valid (primes : List Nat) (bs : List PrimeStage) (r : Table) :=
  ∀ i,i<r.size → ∀ ds,History primes (r.key i) ds →
    (r.value i:Rat)≤(A:Rat)*saving 13225 bs ds

def goodRatio (a z : Nat) : Nat × Nat :=
  if a*A≤10000*z then (10000,10000-a) else (A,A-z)

def endpoints (p a lo hi : Nat) : Endpoints :=
  let l := goodRatio a lo
  let h := goodRatio a hi
  let d := 10000-a
  ⟨D*l.1/(p*l.2),StrikeGrid.ceilQuot (D*h.1) (p*h.2),
   D*10000/(p*d),StrikeGrid.ceilQuot (D*10000) (p*d),
   D*(10000*h.2-h.1*d)/(d*h.2),(a*A-10000*hi)/d⟩

structure Nodes where
  low : Nat → Nat
  high : Nat → Nat
  response : Nat → Nat
  count : Nat → Nat
  links : Nat → Nat

def child (u : Nodes) (i e : Nat) := field 20 (u.links i) e
def quote (t : Table) (index : Nat) := if index=0 then 0 else t.value (index-1)

def check (p a : Nat) (r next : Table) (u : Nodes) (i : Nat) : Bool :=
  let k := u.count i
  let ptr := child u i
  let f := fun e => quote next (ptr e)
  decide (k≤60) && (List.range (k+1)).all (fun e => ptr e==0 ||
    decide (ptr e-1<next.size ∧ next.key (ptr e-1)=r.key i*p^e)) &&
  decide (r.value i≤step D (endpoints p a (u.low i) (u.high i)) (f 0) (positives p f 0 k) (u.response i))

def Local (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) (ep : Endpoints) (resp : Nat) : Prop :=
  let L := linearValue (fun d => localLoad 13225 d b) ds
  let g := Fibre.goodDensity b.δ L
  ((resp:Rat)≤(A:Rat)*(b.u*(mass (Exponent.positiveLaw b.u b.depth)
      (fun e => scalarCost 13225 bs (extend b.prime ds e))-scalarCost 13225 bs ds))) ∧
  (ep.goodLo:Rat)≤g*b.u*(D:Rat) ∧ g*b.u*(D:Rat)≤(ep.goodHi:Rat) ∧ ep.goodHi≤D ∧
  (ep.fullLo:Rat)≤Fibre.cap b.δ*b.u*(D:Rat) ∧ Fibre.cap b.δ*b.u*(D:Rat)≤(ep.fullHi:Rat) ∧ ep.fullHi≤D ∧
  (ep.discount:Rat)≤(Fibre.cap b.δ-g)*(D:Rat) ∧ (ep.penalty:Rat)≤(A:Rat)*Bellman.penalty b.δ L

def Sources (primes : List Nat) (b : PrimeStage) (bs : List PrimeStage) (a : Nat) (r : Table) (u : Nodes) :=
  ∀ i,i<r.size → ∀ ds,History primes (r.key i) ds →
    Local b bs ds (endpoints b.prime a (u.low i) (u.high i)) (u.response i)

theorem propagate {primes : List Nat} {b : PrimeStage} {bs : List PrimeStage} {p a : Nat} {r next : Table} {u : Nodes}
    (prime : b.prime=p) (depth : 60≤b.depth)
    (test : Census.Summary.rangeOK (check p a r next u) 0 r.size=true)
    (source : Sources primes b bs a r u) (future : Valid (primes++[p]) bs next) : Valid primes (b::bs) r := by
  subst p
  intro i hi ds history
  obtain ⟨head,raw⟩ := Bool.and_eq_true_iff.mp (Census.Summary.each test i hi)
  obtain ⟨terms,pointers⟩ := Bool.and_eq_true_iff.mp head
  let k := u.count i
  let ptr := child u i
  let f := fun e => quote next (ptr e)
  have non (e : Nat) := Rat.mul_nonneg (Rat.natCast_nonneg (a:=A)) (saving_nonneg 13225 bs (extend b.prime ds e))
  have points (e : Nat) (he : e≤k) : (f e:Rat)≤(A:Rat)*saving 13225 bs (extend b.prime ds e) := by
    have link := List.all_eq_true.mp pointers e (List.mem_range.mpr (by omega))
    by_cases zero : ptr e=0
    · simpa only [f,quote,ite_eq_left zero,Rat.natCast_ofNat] using non e
    · obtain ⟨idx,key⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp link).resolve_left (fun H => zero (beq_iff_eq.mp H)))
      simp only [f,quote,ite_eq_right zero]
      apply future _ idx
      rw [key]; exact history.advance b.prime e
  have P := positives_sound b (fun e => (A:Rat)*saving 13225 bs (extend b.prime ds e)) non f 0 k b.depth
    (Nat.le_trans (of_decide_eq_true terms) depth) (by intro e _ he; exact points e (by omega))
  simp only [Nat.zero_add] at P
  have exchange (v : Nat) : (A:Rat)*saving 13225 bs (extend b.prime ds v)=saving 13225 bs (extend b.prime ds v)*(A:Rat) := Rat.mul_comm ..
  rw [funext exchange,mass_mul_right,Rat.mul_comm _ (A:Rat)] at P
  obtain ⟨res,bands⟩ := source i hi ds history
  have stepBound := step_sound 13225 b bs ds (by decide : 0<D) _ (A:=A) (points 0 (Nat.zero_le _)) P res bands
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (of_decide_eq_true raw)) stepBound

end CoveringSystems.SavingLedger.Core
