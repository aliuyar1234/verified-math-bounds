import CoveringSystems.SavingSmooth

namespace CoveringSystems.SavingLedger
open Core PrimeIndex DivisorModel Census.Summary

private theorem extended_mem {q x : Nat} {ds : List Nat} (e : Nat) (hit : x∈extend q ds e) :
    ∃ d∈ds,∃ v,v≤e ∧ x=d*q^v := by
  induction e with
  | zero => exact ⟨x,hit,0,Nat.le_refl _,by simp⟩
  | succ e ih =>
    rcases List.mem_append.mp hit with old|new
    · obtain ⟨d,mem,v,le,eq⟩:=ih old; exact ⟨d,mem,v,by omega,eq⟩
    · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp new
      exact ⟨d,mem,e+1,Nat.le_refl _,rfl⟩

private theorem fresh_powers {p d t e f : Nat} (pp : 1<p) (fresh : p.Coprime d) (lt : e<f) :
    d*p^e≠t*p^f := by
  intro eq
  have pow : p^f=p^(f-e)*p^e := by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rw [pow,←Nat.mul_assoc] at eq
  have reduced:=Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0<p)) eq
  have dvd : p∣d := reduced ▸ Nat.dvd_trans (Nat.div_pow_of_pos p (f-e) (by omega)) (Nat.dvd_mul_left ..)
  have gcd := Nat.gcd_eq_left dvd
  change Nat.gcd p d=1 at fresh; omega

theorem nodup_extend {p : Nat} (hp : 1<p) (ds : List Nat) (unique : ds.Nodup) (fresh : ∀ d∈ds,p.Coprime d) (e : Nat) :
    (extend p ds e).Nodup := by
  induction e with
  | zero => exact unique
  | succ e ih =>
    apply List.nodup_append.mpr
    have pos := Nat.pow_pos (by omega : 0<p) (n:=e+1)
    have mapped : (ds.map (·*p^(e+1))).Nodup := by
      apply List.pairwise_map.mpr
      exact unique.imp (fun ne eq => ne (Nat.eq_of_mul_eq_mul_right pos eq))
    refine ⟨ih,mapped,?_⟩
    intro x hx y hy
    obtain ⟨d,mem,j,le,rfl⟩:=extended_mem e hx
    obtain ⟨t,_,rfl⟩:=List.mem_map.mp hy
    exact fresh_powers hp (fresh d mem) (by omega)

structure Regular (next : Nat) (ds : List Nat) : Prop where
  positive : ∀ d∈ds,0<d
  unit : 1∈ds
  unique : ds.Nodup
  fresh : ∀ q,next≤q → IsPrime q → ∀ d∈ds,q.Coprime d

theorem Regular.weaken {p q ds} (R : Regular p ds) (le : p≤q) : Regular q ds :=
  ⟨R.positive,R.unit,R.unique,fun r h => R.fresh r (Nat.le_trans le h)⟩

theorem Regular.extend {p ds} (R : Regular p ds) (prime : IsPrime p) (e : Nat) : Regular (p+1) (DivisorModel.extend p ds e) := by
  have pp:=prime.two
  refine ⟨positive_extend (by omega) R.positive e,(sublist_extend ds p e).subset R.unit,
    nodup_extend pp ds R.unique (R.fresh p (Nat.le_refl _) prime) e,?_⟩
  intro q hq hprime x hx
  obtain ⟨d,mem,j,_,rfl⟩:=extended_mem e hx
  exact (R.fresh q (by omega) hprime d mem).mul_right ((distinct_coprime hprime prime (by omega)).pow_right j)

theorem Regular.count {p ds} (R : Regular p ds) (m : Nat) : upTo ds m≤m := by
  unfold upTo; rw [List.countP_eq_length_filter]
  have sub : (ds.filter (fun d => decide (d≤m)))⊆List.range' 1 m := by
    intro d mem; obtain ⟨inDs,small⟩:=List.mem_filter.mp mem; have := of_decide_eq_true small
    have := R.positive d inDs
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have H:=List.Nodup.length_le_of_subset ((List.filter_sublist ..).nodup R.unique) sub
  simpa only [List.length_range'] using H

theorem history_regular {ps n ds} (hist : History ps n ds) (primes : ∀ p∈ps,IsPrime p)
    (ord : ps.Pairwise (·<·)) {q : Nat} (after : ∀ p∈ps,p<q) : Regular q ds := by
  induction hist generalizing q with
  | start => exact ⟨by simp,by simp,by simp,by simp⟩
  | @advance ps n ds hist p e ih =>
    have pairs:=List.pairwise_append.mp ord
    have R:=ih (fun r hr => primes r (List.mem_append_left _ hr)) pairs.1 (q:=p)
      (fun r hr => pairs.2.2 r hr p (by simp))
    exact (R.extend (primes p (by simp)) e).weaken (by have := after p (by simp); omega)

end CoveringSystems.SavingLedger
