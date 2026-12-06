import CoveringSystems.BandPartition

namespace CoveringSystems.BandSieve
open DivisorModel

private theorem average_sum (ms : List Law) (is : List Nat) (f : Nat → List Nat → Rat) :
    average ms (fun ds => (is.map (fun j => f j ds)).sum)=(is.map (fun j => average ms (f j))).sum := by
  induction is with
  | nil => simp only [List.map_nil,List.sum_nil,avg_constant,Rat.mul_zero]
  | cons i is ih => simp only [List.map_cons,List.sum_cons,avg_add,ih]

theorem priced_average (ms : List Law) (m : Nat) (f : Nat → Rat) :
    average ms (pricedCases m f)=
      ((List.range (m+1)).map fun j => twos (ms.map lawWeights) j*f (2^j)+
          oneThree (ms.map lawWeights) j*f (3*2^j)).sum := by
  unfold pricedCases
  rw [average_sum]
  simp only [avg_add,avg_scale,two_exact,three_exact]

def exceptions (laws : List Law) (m : Nat) :=
  average laws (fun ds => flag (decide (1≤bad ds)))+
  average laws (fun ds => flag (decide (2≤triples ds)))+
  average laws (fun ds => flag (decide (m+1≤doubles ds)))

theorem band_hinge_majorant (pre bs : List PrimeStage) (m : Nat) {t : Rat} (ht : 0≤t)
    (u v : Nat → Rat) (s : Rat)
    (hu : ∀ j, j≤m → twos ((bs.map sizeLaw).map lawWeights) j≤u j)
    (hv : ∀ j, j≤m → oneThree ((bs.map sizeLaw).map lawWeights) j≤v j)
    (hs : exceptions (bs.map sizeLaw) m ≤ s) :
    heightHinge (pre++bs) 1 t ≤
      ((List.range (m+1)).map (fun j => u j*heightHinge pre 1 (t/((2^j:Nat):Rat))+
        v j*heightHinge pre 1 (t/((3*2^j:Nat):Rat)))).sum+s*heightHinge pre 1 0 := by
  let laws := bs.map sizeLaw
  let f (d : Nat) := heightHinge pre 1 (t/(d:Rat))
  let M := heightHinge pre 1 0
  have pos (d : Nat) : 0≤f d := by
    have H := expectation_ordered pre (ds:=[1]) (by simp) (f:=fun _ => 0)
      (g:=fun ds => max 0 (1*(ds.length:Rat)-t/(d:Rat))) (by intro ds _; grind)
    rwa [expectation_constant] at H
  have maxf (d : Nat) : f d≤M := by
    have non : 0≤t/(d:Rat) := by
      by_cases z : d=0
      · simp [z,Rat.div_def,Rat.inv_zero,Rat.mul_zero]
      · exact Rat.mul_nonneg ht (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
    apply expectation_ordered pre (by simp)
    intro xs _; grind
  have h := avg_mono laws (by intro m hm; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm; exact sizeLaw_positive b)
    _ _ (fun ds => pointwise_cases m ds f pos maxf)
  rw [band_hinge pre bs ht]
  change average laws (fun ds => f ds.prod)≤_
  apply Rat.le_trans h
  simp only [avg_add,avg_scale,priced_average]
  have bound := FixedLaw.sum_bound (l:=List.range (m+1))
    (f:=fun j => twos (laws.map lawWeights) j*f (2^j)+oneThree (laws.map lawWeights) j*f (3*2^j))
    (g:=fun j => u j*f (2^j)+v j*f (3*2^j)) (by
      intro j hj; have le : j≤m := by have := List.mem_range.mp hj; omega
      have l := Rat.mul_le_mul_of_nonneg_right (hu j le) (pos (2^j))
      have r := Rat.mul_le_mul_of_nonneg_right (hv j le) (pos (3*2^j))
      change _ ≤ _ at l r; dsimp only [laws] at *; grind only)
  have ex := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_trans (pos 1) (maxf 1))
  change _+exceptions laws m*M ≤ _
  change _ ≤ s*M at ex
  change _ ≤ ((List.range (m+1)).map (fun j => u j*f (2^j)+v j*f (3*2^j))).sum+s*M
  grind only

end CoveringSystems.BandSieve
