import Domination.DistanceThree
import Domination.Regular

namespace Domination

def support (l : List (Fin n)) := (List.finRange n).filter fun x => x ∈ l

@[simp] theorem mem_support (l : List (Fin n)) (x : Fin n) : x ∈ support l ↔ x ∈ l := by simp [support]

theorem support_nodup (l : List (Fin n)) : (support l).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange n)

theorem support_length (l : List (Fin n)) : (support l).length ≤ l.length :=
  (support_nodup l).length_le_of_subset (fun x hx => (mem_support l x).mp hx)

@[simp] theorem covers_support (G : SimpleGraph n) (l : List (Fin n)) (x : Fin n) :
    covers G (support l) x = covers G l x := by
  apply Bool.eq_iff_iff.mpr
  simp [covers_iff]

def ClosedWhite (G : SimpleGraph n) (D H : List (Fin n)) : Prop :=
  H ⊆ white G D ∧ ∀ x ∈ H, ∀ y ∈ white G D, G.adj x y = true → y ∈ H

theorem closed_block_drop (r : Row) (G : SimpleGraph n) (D H A : List (Fin n))
    (hmin : ∀ u, r.params.d ≤ degree G u) (k t : Nat)
    (ht : ∀ x, covers G D x = true → 0 < whiteDegree G (newlyCovered G D A) x →
      t*whiteDegree G (newlyCovered G D A) x ≤
        r.params.b (whiteDegree G (white G D) x) - r.params.b (whiteDegree G (white G (A++D)) x))
    (hH : H.Nodup) (closed : ClosedWhite G D H) (hw : ∀ x ∈ H, whiteDegree G (white G D) x ≤ k)
    (cover : ∀ x ∈ H, covers G A x = true) :
    potential r.params G (A++D) + H.length*(r.params.w+(r.params.d-k)*t) ≤ potential r.params G D := by
  let U := newlyCovered G D A
  let unit := r.params.w+(r.params.d-k)*t
  let f (x : Fin n) := (r.params.w-r.params.b (whiteDegree G (white G (A++D)) x))+
    (r.params.d-whiteDegree G (white G D) x)*t
  have ha (x) (hx : x ∈ H) : whiteDegree G (white G (A++D)) x = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro y hy hxy
    have hc := cover y (closed.2 x hx y ((white_sublist G A D).subset hy) hxy)
    have hm := (mem_white G (A++D) y).mp hy
    simp [hc] at hm
  have lp (x) (hx : x ∈ H) : unit ≤ f x := by
    have hh := hw x hx
    have hd := Nat.mul_le_mul_right t (show r.params.d-k ≤ r.params.d-whiteDegree G (white G D) x by omega)
    simp only [f,unit,ha x hx,r.blue_zero,Nat.sub_zero]
    omega
  have hs : H ⊆ U.filter (fun x => decide (x ∈ H)) := by
    intro x hx
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨closed.1 hx,cover x hx⟩,by simp [hx]⟩
  have hn := Nat.mul_le_mul_right unit (hH.length_le_of_subset hs)
  have he := sumOver_indicator U (fun x => decide (x ∈ H)) unit
  have hl : sumOver U (fun x => if x ∈ H then unit else 0) ≤ sumOver U f := by
    apply sumOver_le
    intro x _
    by_cases h : x ∈ H
    · simpa only [h,↓reduceIte] using lp x h
    · simp [h]
  simp only [decide_eq_true_eq] at he
  rw [he] at hl
  have hb := uniform_drop r G D A t hmin ht
  change _ + sumOver U f ≤ _ at hb
  change _ + H.length*unit ≤ _
  omega

theorem good_covered_block (r : Row) (G : SimpleGraph n) (D H C : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ u, r.params.d ≤ degree G u) (k : Nat)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (hne : H ≠ []) (hH : H.Nodup) (closed : ClosedWhite G D H) (hC : C ⊆ H)
    (hw : ∀ x ∈ H, whiteDegree G (white G D) x ≤ k)
    (cover : ∀ x ∈ H, covers G C x = true)
    (price : r.params.T*C.length ≤ H.length*(r.params.w+(r.params.d-k)*r.params.stageRate k)) :
    GoodMove r.params G D (support C) := by
  have hc : ∀ x ∈ H, covers G (support C) x = true := by simpa using cover
  have hb := closed_block_drop r G D H (support C) hmin k _ (fun x hx _ =>
    stage_rate_valid r G D (support C) k hcap x hx) hH closed hw hc
  have len := Nat.mul_le_mul_left r.params.T (support_length C)
  refine ⟨?_,?_,by omega⟩
  · intro he
    rw [he] at hc
    have hh : ¬ ∀ x, x ∉ H := fun h => hne (List.eq_nil_iff_forall_not_mem.mpr h)
    obtain ⟨x,hx⟩ := Classical.not_forall.mp hh
    have hv := hc x (Classical.not_not.mp hx)
    simp [covers] at hv
  · exact List.nodup_append.mpr ⟨support_nodup C,hD,fun x hx y hy he =>
      fresh_white G D x (closed.1 (hC ((mem_support C x).mp hx))) (he ▸ hy)⟩

end Domination
