import Rota.Ends.Orient

namespace Rota.Ends
open Set Initial Reduction Matroid Function
variable {M : Board} {K T A B D : Part} {v : Tip → Point} {o : Order}

def Safe (M : Board) (K T A B : Part) (v : Tip → Point) (o : Order) :=
  ∀ D, Projection M K T A B D → ¬ Fails M D v o

variable (f : Interval M K T A B) (tv : ∀ i, v i ∈ T)
include f tv

/-- Either all projections agree on the relevant ranks, or every
obstructed orientation needs at least two private outside occurrences. -/
theorem choose_order (adm : ∀ z, Admissible M K T v z) : ∃ o, Safe M K T A B v o := by
  by_contra hn
  unfold Safe at hn
  push Not at hn
  choose D proj fail using hn
  rcases le_or_gt (rk M K + 2) (rk M (A ∩ B)) with big|sm
  · choose p hp using nonloop f (proj 0) (fail 0)
    obtain ⟨i,j,k,z,a,b,ij,ae,be⟩ := join_edge p
    have more := different f tv (proj 0) (adm 0) (fail 0) ij
      (edge_mem _ _ i (p i)) (edge_mem _ _ j (p j)) (hp i) (hp j)
    rw [ae,be] at more
    have sub : ({v (endAt z k a),v (endAt z k b)} : Part) ⊆ pair v z k :=
      insert_subset_iff.mpr ⟨edge_mem _ _ _ _,singleton_subset_iff.mpr (edge_mem _ _ _ _)⟩
    have le := rk_mono M (union_subset_union_right (D 0) sub)
    have one := fixed_rank f (proj 0) big (pair_inside tv z k)
    have two := fixed_rank f (proj z) big (pair_inside tv z k)
    rw [fail z k] at two
    omega
  have inj : Injective D := by
    intro o z eq
    by_contra ne
    obtain ⟨skip,ok⟩ := only_one f (adm o) sm
    obtain ⟨i,j,k,a,b,hi,jk,ea,eb⟩ := split_edge o z ne skip
    have xa := edge_mem v z j a
    have xb := edge_mem v z k b
    rw [← ea] at xa
    rw [← eb] at xb
    have bad := different f tv (proj z) (adm z) (fail z) jk xa xb (ok i hi false) (ok i hi true)
    have ub := fail o i
    rw [eq] at ub
    exact (lt_irrefl _ (bad.trans_le ub.le)).elim
  have many (z) : (D z \ T).Nontrivial :=
    one_lt_ncard_iff_nontrivial.mp (small_meet f (proj z) sm)
  choose x hx y hy ne using many
  let pick (p : Order × Bool) := if p.2 then x p.1 else y p.1
  have hit (p : Order × Bool) : pick p ∈ D p.1 \ T := by
    unfold pick; split
    · exact hx _
    exact hy _
  have unique : Injective pick := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have ae := hit (a,i)
    rw [eq] at ae
    have ab : a = b := inj (unique_outside f (proj a) (proj b) ae (hit (b,j)))
    subst b
    cases i <;> cases j <;> simp [pick,ne,Ne.symm (ne a)] at eq ⊢
  have le := ncard_le_ncard_of_injOn pick (s := univ) (t := Tᶜ)
    (fun p _ => (hit p).2) unique.injOn
  have total := ncard_add_ncard_compl T
  have bound := f.many
  rw [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at le
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin] at total
  omega

omit tv in
theorem double_loop {i : Row} (d : Projection M K T A B D) (sub : pair v o i ⊆ A ∩ B) :
    ¬ Fails M D v o := by
  intro fail
  rw [← loops f d] at sub
  have eq := fail i
  rw [union_eq_self_of_subset_right (sub.trans inter_subset_left)] at eq
  omega

omit tv in
theorem crossing (d : Projection M K T A B D) {U V X Y : Part} {i : Row}
    (cut : M.closure (D ∪ U) ∩ T = U) (out : D ∩ T ⊆ V)
    (px : X ⊆ U) (nx : ¬ X ⊆ V) (ny : ¬ Y ⊆ U) (yt : Y ⊆ T)
    (ut : U ⊆ T) (pr : rk M (D ∪ U) = rk M D + 1) (eq : pair v o i = X ∪ Y) :
    ¬ Fails M D v o := by
  intro fail
  have grow := strict (Y := X) f.input d.cd (fun sub => nx ((subset_inter sub (px.trans ut)).trans out))
  have sp := same_span (M := M) (union_subset_union_right D px) (by omega)
  have no : ¬ Y ⊆ M.closure (D ∪ U) :=
    fun sub => ny ((subset_inter sub yt).trans cut.subset)
  have more := strict f.input (M.closure_closure _) no
  rw [← sp,left_cl,rk_cl,union_assoc,← eq,fail i] at more
  omega

end Rota.Ends
