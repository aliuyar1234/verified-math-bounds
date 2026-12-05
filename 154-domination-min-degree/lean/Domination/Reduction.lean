import Domination.SmallRegular

namespace Domination

theorem four_eleven_good (r : Row) (G : SimpleGraph n) (D H : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x)
    (hcap : 4 < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ 5)
    (h : RegularBlock G D H 4) (m : H.length=11) : ∃ A, GoodMove r.params G D A := by
  obtain ⟨v,hv,x,hx,common⟩ := h.four_eleven_pair m
  have size := h.pair_footprint hv hx
  rw [common] at size
  let R := H.filter (fun u => !(covers G [v,x] u))
  have he := complementary_length H (covers G [v,x])
  change _+R.length=_ at he
  have nR : R.length=2 := by omega
  obtain ⟨a,b,eq⟩ : ∃ a b, R=[a,b] := by
    generalize R=l at nR ⊢
    cases l with
    | nil => simp at nR
    | cons a l => cases l with
      | nil => simp at nR
      | cons b l =>
        have hz : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at nR; omega)
        exact ⟨a,b,by simp [hz]⟩
  have sub : R ⊆ H := List.filter_sublist.subset
  obtain ⟨u,hu,hua,hub⟩ := h.diameter a (sub (by simp [eq])) b (sub (by simp [eq]))
  let C := [v,x]++[u]
  have cover (z) (hz : z ∈ H) : covers G C z = true := by
    unfold C
    rw [covers_append]
    cases hh : covers G [v,x] z with
    | true => rfl
    | false =>
      have hzR : z ∈ R := List.mem_filter.mpr ⟨hz,by simp [hh]⟩
      rw [eq] at hzR
      have hh : z=a ∨ z=b := by simpa using hzR
      obtain rfl | rfl := hh <;> assumption
  have hC : C ⊆ H := by simpa [C] using And.intro hv (And.intro (RegularBlock.second_nonadj hx).1 hu)
  have price : r.params.T*C.length ≤ H.length*(r.params.w+(r.params.d-4)*r.params.stageRate 4) := by
    rw [m]
    change r.params.T*3 ≤ 11*(r.params.w+(r.params.d-4)*r.params.stageRate 4)
    cases r <;> decide +kernel
  exact ⟨support C,good_covered_block r G D H C hD hmin 4 hcap h.nonempty h.nodup h.closed
    hC (fun u hu => Nat.le_of_eq (h.regular u hu)) cover price⟩

theorem regular_component_good (r : Row) (G : SimpleGraph n) (D H : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x) (k : Nat) (hk3 : 3 ≤ k) (hkd : k ≤ r.params.d)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (h : RegularBlock G D H k) : ∃ A, GoodMove r.params G D A := by
  by_cases sparse : (k=3 ∧ H.length=8) ∨ (k=4 ∧ H.length=12)
  · exact h.sparse_exception_good r hD hmin hcap hkd sparse
  by_cases small : k=4 ∧ H.length=9
  · obtain ⟨rfl,m⟩ := small
    exact False.elim (h.no_four_nine m)
  by_cases eleven : k=4 ∧ H.length=11
  · obtain ⟨rfl,m⟩ := eleven
    exact four_eleven_good r G D H hD hmin hcap h m
  exact regular_ordinary_good r G D H hD hmin k hk3 hkd hcap h
    (fun e => sparse (Or.inl ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩))
    (fun e => small ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)
    (fun e => eleven ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)
    (fun e => sparse (Or.inr ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩))

/-- The full descending induction of Section 2, with no supplied
    classification, recurrence, or exceptional-graph hypothesis. -/
theorem degree_reduction (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x) (none : ∀ A, ¬ GoodMove r.params G D A) :
    (∀ x ∈ white G D, whiteDegree G (white G D) x ≤ 2) ∧
    (∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ 3) := by
  let W := white G D
  let whites (k : Nat) := ∀ x ∈ W, whiteDegree G W x ≤ k
  let blues (k : Nat) := ∀ x, covers G D x = true → whiteDegree G W x ≤ k
  have d4 : 4 ≤ r.params.d := by cases r <;> decide
  have first : whites r.params.d := by
    intro x hx
    by_cases large : r.params.d+1 ≤ whiteDegree G W x
    · exact False.elim (none [x] (large_white_good r G D hD x hx large))
    · omega
  suffices reduce : ∀ k, 2 ≤ k → k ≤ r.params.d → whites k →
      (k+2 ≤ r.params.d → blues (k+2)) → whites 2 ∧ blues 3 by
    exact reduce r.params.d (by omega) (by omega) first (by intro h; omega)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk hkd hw next
    have cap (hlt : k < r.params.d) : blues (k+1) := by
      intro x hx
      by_cases large : k+2 ≤ whiteDegree G W x
      · exact False.elim (none [x] (stage_blue_good r G D hD hmin k hk hlt hw next x hx large))
      · omega
    by_cases stop : k=2
    · subst k
      exact ⟨hw,cap (by omega)⟩
    have hk3 : 3 ≤ k := by omega
    have down : whites (k-1) := by
      intro x hx
      have bound := hw x hx
      by_cases he : whiteDegree G W x = k
      · have block := regular_block_of_no_move r G D hD hmin k hk3 hkd hw cap none x hx he
        obtain ⟨A,hA⟩ := regular_component_good r G D _ hD hmin k hk3 hkd cap block
        exact False.elim (none A hA)
      · omega
    apply ih (k-1) (by omega) (by omega) (by omega) down
    intro hlt
    simpa only [show k-1+2=k+1 by omega] using cap (by omega)

end Domination
