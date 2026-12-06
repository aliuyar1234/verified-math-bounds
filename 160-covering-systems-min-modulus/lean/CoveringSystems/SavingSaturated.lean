import CoveringSystems.SavingCore

namespace CoveringSystems.SavingLedger.Core
open DivisorModel PrimeStage

theorem History.member {primes n ds} (h : History primes n ds) : n∈ds := by
  induction h with
  | start => simp
  | advance _ q e ih => exact extended_member ih q e

private theorem load_first (b : PrimeStage) {n : Nat} (h : 13225≤n*b.prime) : b.u≤localLoad 13225 n b := by
  change _ ≤ Geometric.finite 13225 n b.prime b.u (b.depth+1)
  rw [Geometric.finite_step,ite_eq_left h]
  have z : 0≤Geometric.finite 13225 (n*b.prime) b.prime b.u b.depth :=
    weight_nonneg _ _ (fun _ => Rat.pow_nonneg (Rat.le_of_lt b.u_pos))
  have := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) z; grind only

private theorem load_sum (b : PrimeStage) {n : Nat} (ds : List Nat) (mem : n∈ds) :
    localLoad 13225 n b≤linearValue (fun d => localLoad 13225 d b) ds := by
  induction ds with
  | nil => simp at mem
  | cons d ds ih =>
    rcases List.mem_cons.mp mem with rfl|sub
    · have h := weight_nonneg ds (fun x => localLoad 13225 x b) (fun x => load_nonneg ..)
      simp only [linearValue,List.map_cons,List.sum_cons]; grind only
    · have h := ih sub; have z := load_nonneg 13225 d b
      simp only [linearValue,List.map_cons,List.sum_cons] at h ⊢; grind only

def saturatedCheck (p a : Nat) :=
  let δ := (a:Rat)/10000
  let u := (p:Rat)⁻¹
  let w := Fibre.cap δ*u*(D:Rat)
  let c := endpoints p a A A
  decide (δ≤u ∧ a≤10000 ∧ (c.goodLo:Rat)≤w ∧ w≤(c.goodHi:Rat) ∧ c.goodHi≤D ∧
    (c.fullLo:Rat)≤w ∧ w≤(c.fullHi:Rat) ∧ c.fullHi≤D ∧ c.discount=0 ∧ c.penalty=0)

def saturationAt (p a : Nat) (r : Table) (u : Nodes) (i : Nat) := decide
  (r.key i*p<13225 ∨ (a*A≤10000*u.low i ∧ a*A≤10000*u.high i ∧ u.response i=0))

private theorem endpoints_full {p a lo hi : Nat} (small : a≤10000)
    (low : a*A≤10000*lo) (high : a*A≤10000*hi) : endpoints p a lo hi=endpoints p a A A := by
  have h := Nat.mul_le_mul_right A small
  have h1 := Nat.sub_eq_zero_of_le high
  have h2 := Nat.sub_eq_zero_of_le h
  simp only [endpoints,goodRatio,ite_eq_left low,ite_eq_left high,ite_eq_left h,h1,h2]

def SmallSources (primes : List Nat) (b : PrimeStage) (bs : List PrimeStage) (a : Nat) (r : Table) (u : Nodes) :=
  ∀ i,i<r.size → r.key i*b.prime<13225 → ∀ ds,History primes (r.key i) ds →
    Local b bs ds (endpoints b.prime a (u.low i) (u.high i)) (u.response i)

theorem all_sources {primes : List Nat} {b : PrimeStage} {bs : List PrimeStage} {a : Nat} {r : Table} {u : Nodes}
    (cap : b.δ=(a:Rat)/10000) (base : saturatedCheck b.prime a=true)
    (checks : Census.Summary.rangeOK (saturationAt b.prime a r u) 0 r.size=true)
    (small : SmallSources primes b bs a r u) : Sources primes b bs a r u := by
  intro i hi ds history
  by_cases near : r.key i*b.prime<13225
  · exact small i hi near ds history
  obtain ⟨le,num,gL,gH,gD,fL,fH,fD,discount,penalty⟩ := of_decide_eq_true base
  obtain ⟨low,high,zero⟩ := (of_decide_eq_true (Census.Summary.each checks i hi)).resolve_left near
  rw [endpoints_full num low high,zero]
  let L := linearValue (fun d => localLoad 13225 d b) ds
  have h := Rat.le_trans (load_first b (n:=r.key i) (by omega)) (load_sum b ds history.member)
  have threshold : b.δ≤L := Rat.le_trans (cap ▸ le) h
  have good : Fibre.goodDensity b.δ L=Fibre.cap b.δ := by
    unfold Fibre.goodDensity
    split
    · have eq : L=b.δ := Rat.le_antisymm (by assumption) threshold; rw [eq]
    · rfl
  have pen : Bellman.penalty b.δ L=0 := by
    unfold Bellman.penalty Fibre.charge
    split
    · have eq : L=b.δ := Rat.le_antisymm (by assumption) threshold; rw [eq]; grind only
    · grind only
  have response := Rat.mul_nonneg (Rat.natCast_nonneg (a:=A)) (positive_increment 13225 b bs ds)
  unfold Local
  change _ ∧ _≤Fibre.goodDensity b.δ L*b.u*_ ∧ _
  rw [good,pen]
  simp only [cap] at *
  refine ⟨response,gL,gH,gD,fL,fH,fD,?_,?_⟩
  · rw [discount]; grind only
  · rw [penalty]; grind only

end CoveringSystems.SavingLedger.Core
