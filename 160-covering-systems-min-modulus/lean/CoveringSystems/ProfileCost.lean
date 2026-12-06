import CoveringSystems.FiniteCut

namespace CoveringSystems.DivisorModel
open PrimeStage

/-- All large divisors have the same column at this prime and at subsequent primes. -/
structure Profile where
  height : Nat
  small : List Nat
  deriving DecidableEq, Repr

def keep (K p : Nat) (ds : List Nat) := ds.filter (fun d => decide (d*p < K))

def profile (K p : Nat) (ds : List Nat) : Profile := ⟨ds.length,keep K p ds⟩

private theorem keep_map (K p q t : Nat) (hpq : p ≤ q) (ht : 1 ≤ t) (ds : List Nat) :
    keep K q ((keep K p ds).map (·*t)) = keep K q (ds.map (·*t)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h : d*p ≤ d*t*q := Nat.mul_le_mul
      (by simpa using Nat.mul_le_mul_left d ht) hpq
    by_cases h1 : d*p < K <;> by_cases h2 : d*t*q < K <;>
      first | omega | simpa [keep,h1,h2] using ih

private theorem keep_keep (K p q : Nat) (hpq : p ≤ q) (ds : List Nat) :
    keep K q (keep K p ds) = keep K q ds := by
  simpa using keep_map K p q 1 hpq (by decide) ds

private theorem keep_extend (K p : Nat) (hp : 0 < p) (ds : List Nat) (v : Nat) :
    keep K p (extend p (keep K p ds) v) = keep K p (extend p ds v) := by
  induction v with
  | zero => exact keep_keep K p p (Nat.le_refl _) ds
  | succ v ih =>
    simp only [extend,keep,List.filter_append] at ih ⊢
    rw [ih]
    exact congrArg (_ ++ ·) (keep_map K p p _ (Nat.le_refl _) (Nat.pow_pos hp) ds)

private theorem full_column {K p d : Nat} {b : PrimeStage} (hp : b.prime=p)
    (h : K ≤ d*p) : localLoad K d b = localLoad 0 1 b := by
  subst p
  have ha (e : Fin (b.depth+1)) : K ≤ d*b.prime^(e.val+1) := by
    have := Nat.pow_le_pow_right (by have := b.oneLt; omega : 0 < b.prime)
      (by omega : 1 ≤ e.val+1)
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (by simpa using this))
  simp [localLoad,ha]

def profileLoad (K : Nat) (b : PrimeStage) (s : Profile) : Rat :=
  let full := localLoad 0 1 b
  (s.height : Rat)*full-(s.small.map (fun d => full-localLoad K d b)).sum

theorem profileLoad_exact (K : Nat) (b : PrimeStage) (ds : List Nat) :
    profileLoad K b (profile K b.prime ds) = (ds.map (fun d => localLoad K d b)).sum := by
  induction ds with
  | nil => simp [profileLoad, profile,keep,Rat.zero_mul]; decide +kernel
  | cons d ds ih =>
    by_cases h : d*b.prime < K
    · simp [profileLoad,profile,keep,h,Rat.natCast_add] at ih ⊢; grind only
    · have he := full_column (b := b) rfl (Nat.le_of_not_gt h)
      simp [profileLoad,profile,keep,h,he,Rat.natCast_add] at ih ⊢; grind only

private theorem keep_large (K p v : Nat) (ds : List Nat) (positive : ∀ d ∈ ds, 0 < d)
    (h : K ≤ p^v*p) : keep K p (ds.map (· * p^v)) = [] := by
  unfold keep; apply List.filter_eq_nil_iff.mpr
  intro n hn
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
  have hh := Nat.mul_le_mul_right p (Nat.mul_le_mul_right (p^v) (show 1 ≤ d from positive d hd))
  simp only [Nat.one_mul] at hh
  simp [Nat.not_lt.mpr (Nat.le_trans h hh)]

theorem keep_capped (K p e c : Nat) (ds : List Nat) (hp : 0 < p)
    (positive : ∀ d ∈ ds, 0 < d) (hc : K ≤ p^(c+1)*p) :
    keep K p (extend p ds (min e c)) = keep K p (extend p ds e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    by_cases h : e < c
    · rw [Nat.min_eq_left (by omega)]
    · have he : c ≤ e := by omega
      have hh := Nat.mul_le_mul_right p (Nat.pow_le_pow_right hp (by omega : c+1 ≤ e+1))
      have drop := keep_large K p (e+1) ds positive (Nat.le_trans hc hh)
      rw [Nat.min_eq_right (by omega)] at ih ⊢
      simpa only [extend,keep,List.filter_append,show
        ((ds.map (·*p^(e+1))).filter fun d => decide (d*p<K))=[] from drop,List.append_nil] using ih

/-- Before 29 keep at most fourteen powers. From 29 keep one, and from 116 keep none.
The height still records the full exponent. -/
def powerCap (p : Nat) := if 116 ≤ p then 0 else if 29 ≤ p then 1 else 14

private theorem powerCap_ok {p : Nat} (h : 2 ≤ p) : 13225 ≤ p^(powerCap p+1)*p := by
  by_cases h1 : 116 ≤ p
  · have := Nat.mul_le_mul h1 h1; simpa [powerCap,h1] using Nat.le_trans (by decide : 13225 ≤ 116*116) this
  · by_cases h2 : 29 ≤ p
    · have := Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) h2
      simpa [powerCap,h1,h2] using Nat.le_trans (by decide : 13225 ≤ 29^2*29) this
    · have := Nat.mul_le_mul (Nat.pow_le_pow_left h 15) h
      simpa [powerCap,h1,h2] using Nat.le_trans (by decide : 13225 ≤ 2^15*2) this

def advanceProfile (p e : Nat) (s : Profile) : Profile :=
  ⟨s.height*(e+1),keep 13225 p (extend p s.small (min e (powerCap p)))⟩

theorem advanceProfile_exact (b : PrimeStage) (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) (v : Nat) :
    advanceProfile b.prime v (profile 13225 b.prime ds) =
      profile 13225 b.prime (extend b.prime ds v) := by
  have hp : 0 < b.prime := by have := b.oneLt; omega
  have hpos : ∀ d ∈ keep 13225 b.prime ds, 0 < d := fun d h => hd d (List.mem_filter.mp h).1
  simp only [advanceProfile,profile,length_extend]
  rw [keep_capped _ _ v _ _ hp hpos (powerCap_ok b.oneLt), keep_extend _ _ hp]

def profileCost : (bs : List PrimeStage) → Profile → Rat
  | [], _ => 0
  | b::bs, s =>
    let t : Profile := ⟨s.height,keep 13225 b.prime s.small⟩
    Bellman.joint b.δ (profileLoad 13225 b t) b.u (profileCost bs t)
      (mass (Exponent.positiveLaw b.u b.depth) (fun v => profileCost bs (advanceProfile b.prime v t)))

theorem profileCost_exact (bs : List PrimeStage) (ord : bs.Pairwise (fun b c => b.prime ≤ c.prime))
    (p : Nat) (lo : ∀ b ∈ bs, p ≤ b.prime) (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) :
    profileCost bs (profile 13225 p ds) = jointCost 13225 bs ds := by
  induction bs generalizing p ds with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨lb,os⟩ := List.pairwise_cons.mp ord
    have lower := lo b (by simp)
    have hpos := positive_extend (p := b.prime) (by have := b.oneLt; omega) hd
    let t := profile 13225 b.prime ds
    have he : (⟨ds.length,keep 13225 b.prime (keep 13225 p ds)⟩ : Profile) = t := by
      simp only [t,profile,keep_keep _ _ _ lower]
    change Bellman.joint _ _ _ (profileCost bs _) _ = Bellman.joint _ _ _ _ _
    rw [show (⟨(profile 13225 p ds).height,keep 13225 b.prime (profile 13225 p ds).small⟩ : Profile) = t from he]
    dsimp only [t]
    rw [profileLoad_exact,ih os b.prime lb ds hd]
    congr 1
    apply mass_congr
    intro v; rw [advanceProfile_exact b ds hd v,ih os b.prime lb _ (hpos v)]

end CoveringSystems.DivisorModel

namespace CoveringSystems.R4
open DivisorModel

theorem finite_profile_obstruction {S : List (Nat × Int)} (hm : ∀ p ∈ S, 1 < p.1)
    (hd : (S.map Prod.fst).Nodup) (hc : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n-p.2)
    (hk : ∀ p ∈ S, 13225 ≤ p.1) {H : Nat} (hH : period S ≤ H) (hl : 300000000 ≤ H) :
    1 ≤ profileCost (finiteStages 300000000 H) ⟨1,[1]⟩+remainder 300000000 H := by
  have he := profileCost_exact _ ((finiteStages_sorted 300000000 H).imp Nat.le_of_lt)
    0 (fun _ _ => Nat.zero_le _) [1] (by simp)
  have init : profile 13225 0 [1] = ⟨1,[1]⟩ := rfl
  rw [init] at he
  rw [he]; exact finite_obstruction hm hd hc hk hH hl

end CoveringSystems.R4
