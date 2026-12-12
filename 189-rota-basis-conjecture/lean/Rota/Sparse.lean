import Rota.Reduction

/-! Counting and closure facts for the five rows of occurrences. -/
namespace Rota.Reduction
open Set Matroid Initial Function

variable {M : Board} {S T H : Set Point}

theorem extend_bij {α β : Type} [Fintype α] [Finite β] {A : Set α} {B : Set β}
    (size : B.ncard = Fintype.card α) {f : α → β} (hm : MapsTo f A B) (hi : InjOn f A) :
    ∃ g : α → β, BijOn g univ B ∧ ∀ i ∈ A, g i = f i := by
  classical
  let t := (Set.toFinite B).toFinset
  have ht : (t : Set β) = B := by simp [t]
  have hc : Fintype.card α = t.card := by rw [← size,← ncard_coe_finset,ht]
  rw [← ht] at hm
  obtain ⟨e,he⟩ := hm.exists_equiv_extend_of_card_eq hc hi
  refine ⟨fun i => (e i).val,?_,he⟩
  rw [← ht]
  refine ⟨fun i _ => (e i).property, (Subtype.val_injective.comp e.injective).injOn, ?_⟩
  intro b hb
  exact ⟨e.symm ⟨b,hb⟩,mem_univ _,by simp⟩

theorem extend_perm {α : Type} [Fintype α] {A : Set α} {f : α → α} (hi : InjOn f A) :
    ∃ e : Equiv.Perm α, ∀ i ∈ A, e i = f i := by
  obtain ⟨g,b,hg⟩ := extend_bij (B := univ) (by simp [Nat.card_eq_fintype_card])
    (mapsTo_univ _ _) hi
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp (injOn_univ.mp b.injOn)), hg⟩

theorem Input.ground (h : Input M) (X : Set Point) : X ⊆ M.E :=
  fun x _ => (h.2 x.1).subset_ground (mem_row_iff.mpr rfl)

theorem Input.inside (h : Input M) (X : Set Point) : X ⊆ M.closure X :=
  M.subset_closure _ (h.ground _)

noncomputable def rk (M : Board) (S : Set Point) := (M.eRk S).toNat

theorem cast_rk (M : Board) (S : Set Point) : (rk M S : ℕ∞) = M.eRk S :=
  ENat.natCast_toNat (eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _)))

theorem rk_mono (M : Board) (s : S ⊆ T) : rk M S ≤ rk M T := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rk,cast_rk]
  exact M.eRk_mono s

theorem rk_cl (M : Board) (S : Set Point) : rk M (M.closure S) = rk M S := by
  rw [rk,rk,M.eRk_closure_eq]

theorem rk_ind (hi : M.Indep S) : rk M S = S.ncard := by
  rw [← Nat.cast_inj (R := ℕ∞),cast_rk,hi.eRk_eq_encard,(Set.toFinite _).cast_ncard_eq]

theorem ind_le (hi : M.Indep S) (sub : S ⊆ T) : S.ncard ≤ rk M T := by
  rw [← rk_ind hi]; exact rk_mono M sub

theorem same_span (sub : S ⊆ T) (le : rk M T ≤ rk M S) :
    M.closure S = M.closure T := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rk,cast_rk] at le
  exact (M.isRkFinite_of_finite (Set.toFinite _)).closure_eq_closure_of_subset_of_eRk_ge_eRk sub le

theorem span_of_inside (sub : S ⊆ M.closure T) (le : rk M T ≤ rk M S) :
    M.closure S = M.closure T := by
  rw [same_span sub (by rw [rk_cl]; exact le),M.closure_closure]

theorem low_inter {k : ℕ} (a : rk M S = k) (b : rk M T = k)
    (ne : M.closure S ≠ M.closure T) :
    rk M (M.closure S ∩ M.closure T) < k := by
  by_contra! hle
  exact ne ((span_of_inside inter_subset_left (a.le.trans hle)).symm.trans
    (span_of_inside inter_subset_right (b.le.trans hle)))

theorem Sparse.not_three (hs : Sparse M) (h : Input M)
    {i j k : Color} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (lo : 1 ≤ rk M H) (hi : rk M H ≤ 4)
    (a : rk M H ≤ (row i ∩ H).ncard) (b : rk M H ≤ (row j ∩ H).ncard)
    (c : rk M H ≤ (row k ∩ H).ncard) : False := by
  let f : Color → Color := Split.five i j k i i
  have hf : InjOn f {x | x < 3} := by
    intro x hx y hy he
    have e : ∀ t : Color, t < 3 → t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases e x hx with rfl|rfl|rfl <;> rcases e y hy with rfl|rfl|rfl <;>
      norm_num [f,Split.five] at he ⊢ <;> grind
  obtain ⟨p,hp⟩ := extend_perm hf
  have sat (x : Color) (hx : x < 3) : M.IsBasis (row (p x) ∩ H) H := by
    rw [hp x hx]
    have hn : rk M H ≤ (row (f x) ∩ H).ncard := by
      have e : ∀ t : Color, t < 3 → t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases e x hx with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
    have hI := (h.2 (f x)).subset (inter_subset_left (t := H))
    apply (isBasis_iff_indep_encard_eq_of_finite (Set.toFinite _) (h.ground H)).mpr
    refine ⟨inter_subset_right,hI,?_⟩
    rw [← (Set.toFinite _).cast_ncard_eq,← cast_rk, Nat.cast_inj]
    exact le_antisymm (ind_le hI inter_subset_right) hn
  have he := cast_rk M H
  rcases (show rk M H = 1 ∨ rk M H = 2 ∨ rk M H = 3 ∨ rk M H = 4 by omega) with e|e|e|e
  · exact hs.1 ⟨H,p,.inl (by rw [← he,e]; rfl),sat⟩
  · exact hs.2 ⟨H,p,.inl (by rw [← he,e]; rfl),sat⟩
  · exact hs.2 ⟨H,p,.inr (by rw [← he,e]; rfl),sat⟩
  · exact hs.1 ⟨H,p,.inr (by rw [← he,e]; rfl),sat⟩

end Rota.Reduction
