module

public import Track175.TraceIdentity

@[expose] public section

namespace Track175.ScalarBook
open Elimination Words Gram
set_option maxHeartbeats 550000

theorem square_slot {n i j : ℕ} {M : Rows} (h : squareRows n M) (hi : i < n) (hj : j < n-i) :
    ∃ r a, M[i]? = some r ∧ r[j]? = some a := by
  induction n generalizing i M with
  | zero => omega
  | succ n ih =>
    cases M with
    | nil => simp [squareRows] at h
    | cons r rs =>
      rw [squareRows,Bool.and_eq_true,decide_eq_true_eq] at h
      cases i with
      | zero =>
        have hu : j < r.length := by omega
        exact ⟨r,r[j],rfl,List.getElem?_eq_getElem hu⟩
      | succ i =>
        simpa only [List.getElem?_cons_succ] using ih h.2 (by omega : i < n) (by omega)

theorem row_slot {a z : ℤ} {v b : List ℤ} {hs : List Prefix} {k : ℕ}
    (h : (matrixRow a (fun _ => 0) v b hs)[k]? = some z) :
    z = (v[k]?.getD 0 - b[k]?.getD 0)*(2*S) + (if k = 0 then a else 0) := by
  let f (x y : ℤ) := (x-y)*(2*S)
  have he : (List.zipWith f v b)[k]? = some (z - (if k = 0 then a else 0)) := by
    unfold matrixRow at h
    change (match List.zipWith f v b, hs with
      | x::xs, _::qs => (x+a+2*(0:ℤ)) :: List.zipWith (fun y _ => y + (0:ℤ)) xs qs
      | _,_ => [])[k]? = some z at h
    cases hv : List.zipWith f v b with
    | nil => simp [hv] at h
    | cons x xs =>
      cases hs with
      | nil => simp [hv] at h
      | cons q qs =>
        rw [hv] at h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq,mul_zero,add_zero] at h
          simp [← h]
        | succ k =>
          rw [List.getElem?_cons_succ] at h
          obtain ⟨y,_,hy,_,he⟩ := List.getElem?_zipWith_eq_some.mp h
          simp only [add_zero] at he
          simpa only [List.getElem?_cons_succ, Nat.succ_ne_zero,ite_false,sub_zero,← he] using hy
  obtain ⟨x,y,hx,hy,hz⟩ := List.getElem?_zipWith_eq_some.mp he
  rw [hx,hy,Option.getD_some,Option.getD_some]
  exact (eq_sub_iff_add_eq.mp hz).symm

theorem constant_entry (l : ℕ) {i j : ℕ} (hi : i < 18) (hj : j < 18) :
    rowAt (constantPart l) i j = 2*S*(rowAt (degreeMatrix l) i j -
      (if l = 0 then rowAt covariance i j else 0) + (if i = j then gAt i else 0)) := by
  let k := min i j
  let t := max i j - min i j
  have hk : k < 18 := by unfold k; omega
  have ht : t < 18-k := by unfold t k; omega
  obtain ⟨r,a,hr,ha⟩ := square_slot (constant_shape l) hk ht
  have hrow := hr
  rw [constantPart,matrix,List.getElem?_zipWith_eq_some] at hr
  obtain ⟨⟨d,w⟩,⟨v,b⟩,hw,hv,rfl⟩ := hr
  obtain ⟨hd,_⟩ := List.getElem?_zip_eq_some.mp hw
  obtain ⟨hv,hb⟩ := List.getElem?_zip_eq_some.mp hv
  simp only [diagList,List.getElem?_map,List.getElem?_range' hk,one_mul,zero_add,
    Option.map_some,Option.some.injEq] at hd
  change (degreeMatrix l)[k]? = some v at hv
  change (subtractAt l)[k]? = some b at hb
  have h0 : rowAt (constantPart l) i j =
      (rowAt (degreeMatrix l) i j - rowAt (subtractAt l) i j)*(2*S) +
        (if t = 0 then diagAt k else 0) := by
    unfold rowAt
    change (((constantPart l)[k]?.getD [])[t]?.getD 0) =
      (((degreeMatrix l)[k]?.getD [])[t]?.getD 0 - ((subtractAt l)[k]?.getD [])[t]?.getD 0) *
        (2*S) + (if t = 0 then diagAt k else 0)
    rw [hrow,hv,hb,Option.getD_some,Option.getD_some,Option.getD_some,ha,Option.getD_some,hd]
    exact row_slot ha
  have hz : rowAt (subtractAt l) i j = if l = 0 then rowAt covariance i j else 0 := by
    unfold subtractAt
    split
    · rfl
    · have hZ : (List.range 18).all (fun u =>
          (List.range 18).all (fun v => decide (rowAt zeroRows u v = 0))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hZ i
        (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  rw [h0,hz]
  by_cases he : i = j
  · subst j
    simp only [k,t,min_self,max_self,Nat.sub_self,ite_true,diagAt,gAt]
    ring
  · rw [ite_eq_right (by unfold t; omega : t ≠ 0),ite_eq_right he]
    ring

end Track175.ScalarBook
