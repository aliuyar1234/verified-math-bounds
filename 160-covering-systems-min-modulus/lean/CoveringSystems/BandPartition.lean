import CoveringSystems.BandClasses

namespace CoveringSystems.BandSieve

def doubles (ds : List Nat) := ds.countP (·==2)
def triples (ds : List Nat) := ds.countP (·==3)
def outside (d : Nat) := decide (d<1 ∨ 4≤d)
def bad (ds : List Nat) := ds.countP outside

private theorem addmark (d : Nat) (a : Rat) (h : 0≤a) : 0≤flag (d==1)*a ∧ 0≤flag (d==2)*a ∧ 0≤flag (d==3)*a := by
  have H (v : Bool) : 0≤flag v*a := by cases v <;> simp [flag,Rat.zero_mul,Rat.one_mul,h]
  exact ⟨H _,H _,H _⟩

private theorem nonnegative (ds : List Nat) (k : Nat) : 0≤selectTwo ds k ∧ 0≤selectThree ds k := by
  induction ds generalizing k with
  | nil => cases k <;> simp only [selectTwo,selectThree] <;> decide +kernel
  | cons d ds ih =>
    cases k with
    | zero =>
      exact ⟨(addmark d _ (ih 0).1).1,Rat.add_nonneg (addmark d _ (ih 0).2).1 (addmark d _ (ih 0).1).2.2⟩
    | succ k =>
      exact ⟨Rat.add_nonneg (addmark d _ (ih _).1).1 (addmark d _ (ih k).1).2.1,
        Rat.add_nonneg (Rat.add_nonneg (addmark d _ (ih _).2).1 (addmark d _ (ih k).2).2.1) (addmark d _ (ih _).1).2.2⟩

private theorem noThree (ds : List Nat) (good : bad ds=0) (three : triples ds=0) :
    selectTwo ds (doubles ds)=1 ∧ ds.prod=2^doubles ds := by
  induction ds with
  | nil => decide +kernel
  | cons d ds ih =>
    have tail : bad ds=0 := by simp only [bad,List.countP_cons] at good ⊢; split at good <;> omega
    have tr : triples ds=0 := by simp only [triples,List.countP_cons] at three ⊢; split at three <;> omega
    have small : d=1 ∨ d=2 := by
      by_cases h : d<1 ∨ 4≤d
      · simp [bad,List.countP_cons,outside] at good; omega
      · by_cases eq : d=3
        · simp [triples,eq] at three
        · omega
    have ⟨weight,prod⟩ := ih tail tr
    rcases small with rfl|rfl
    · simp [doubles] at weight prod ⊢
      cases h : ds.countP (·==2) <;> simp [h,selectTwo,flag,Rat.one_mul,Rat.zero_mul,Rat.add_zero] at weight prod ⊢ <;> exact ⟨weight,prod⟩
    · simp [doubles] at weight prod ⊢
      simp [selectTwo,flag,Rat.zero_mul,Rat.zero_add,weight,prod,Nat.pow_succ,Nat.mul_comm]

private theorem exactlyOne (ds : List Nat) (good : bad ds=0) (three : triples ds=1) :
    selectThree ds (doubles ds)=1 ∧ ds.prod=3*2^doubles ds := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    have tail : bad ds=0 := by simp only [bad,List.countP_cons] at good ⊢; split at good <;> omega
    have small : d=1 ∨ d=2 ∨ d=3 := by
      by_cases h : d<1 ∨ 4≤d
      · simp [bad,List.countP_cons,outside] at good; omega
      · omega
    rcases small with rfl|rfl|rfl
    · have tr : triples ds=1 := by simpa [triples,List.countP_cons] using three
      have ⟨weight,prod⟩ := ih tail tr
      simp [doubles] at weight prod ⊢
      cases h : ds.countP (·==2) <;> simp [h,selectThree,flag,Rat.one_mul,Rat.zero_mul,Rat.add_zero] at weight prod ⊢ <;> exact ⟨weight,prod⟩
    · have tr : triples ds=1 := by simpa [triples,List.countP_cons] using three
      have ⟨weight,prod⟩ := ih tail tr
      simp [doubles] at weight prod ⊢
      simp [selectThree,flag,Rat.zero_mul,Rat.zero_add,Rat.add_zero,weight,prod,Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm]
    · have tr : triples ds=0 := by simpa [triples,List.countP_cons] using three
      have ⟨weight,prod⟩ := noThree ds tail tr
      simp [doubles] at weight prod ⊢
      cases h : ds.countP (·==2) <;> simp [h,selectThree,flag,Rat.one_mul,Rat.zero_mul,Rat.zero_add,prod] at * <;> assumption

private theorem member_le_sum {is : List Nat} (f : Nat → Rat) (pos : ∀ i,0≤f i) {j : Nat} (mem : j∈is) :
    f j≤(is.map f).sum := by
  have nn (xs : List Nat) : 0≤(xs.map f).sum := by
    induction xs with
    | nil => exact Rat.le_refl
    | cons x xs ih => exact Rat.add_nonneg (pos _) ih
  induction is with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|inside
    · have := nn xs; simp only [List.map_cons,List.sum_cons]; grind only
    · have := ih inside; have := pos x; simp only [List.map_cons,List.sum_cons]; grind only

def pricedCases (m : Nat) (f : Nat → Rat) (ds : List Nat) : Rat :=
  ((List.range (m+1)).map fun j => selectTwo ds j*f (2^j)+selectThree ds j*f (3*2^j)).sum

theorem pointwise_cases (m : Nat) (ds : List Nat) (f : Nat → Rat) (hf : ∀ d,0≤f d) {M : Rat}
    (upper : ∀ d,f d≤M) :
    f ds.prod ≤ pricedCases m f ds+
      (flag (decide (1≤bad ds))+flag (decide (2≤triples ds))+flag (decide (m+1≤doubles ds)))*M := by
  let row (j : Nat) := selectTwo ds j*f (2^j)+selectThree ds j*f (3*2^j)
  have non (j : Nat) := Rat.add_nonneg (Rat.mul_nonneg (nonnegative ds j).1 (hf (2^j))) (Rat.mul_nonneg (nonnegative ds j).2 (hf (3*2^j)))
  change f ds.prod ≤ ((List.range (m+1)).map row).sum+_
  have h0 := Rat.le_trans (hf 1) (upper 1)
  have sum0 : 0≤((List.range (m+1)).map row).sum := Rat.le_trans (non 0)
    (member_le_sum row non (List.mem_range.mpr (by omega : 0<m+1)))
  by_cases a : 1≤bad ds <;> by_cases b : 2≤triples ds <;> by_cases c : m+1≤doubles ds <;>
    simp only [a,b,c,decide_true,decide_false,flag,ite_true,ite_false,Bool.false_eq_true] <;>
    try (have := upper ds.prod; solve | grind only)
  have mem := member_le_sum row non (List.mem_range.mpr (by omega : doubles ds<m+1))
  have good : bad ds=0 := by omega
  by_cases t : triples ds=0
  · have ⟨w,p⟩ := noThree ds good t
    have nn := Rat.mul_nonneg (nonnegative ds (doubles ds)).2 (hf (3*2^doubles ds))
    simp only [row,w,Rat.one_mul] at mem
    rw [p]; grind only
  · have ⟨w,p⟩ := exactlyOne ds good (by omega)
    have nn := Rat.mul_nonneg (nonnegative ds (doubles ds)).1 (hf (2^doubles ds))
    simp only [row,w,Rat.one_mul] at mem
    rw [p]; grind only

end CoveringSystems.BandSieve
