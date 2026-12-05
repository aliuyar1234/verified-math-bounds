import AcyclicIndex.Route
import AcyclicIndex.Extensions
import AcyclicIndex.Counting

namespace AcyclicIndex.Codegree
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

noncomputable def Z (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) : ℝ := (colorings L S).card

private theorem charge (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) (e : Sym2 V)
    (n : Nat) (es : List (Sym2 V)) (hlen : es.length = n+2) {β : ℝ} (hb : 0 < β)
    (step : ∀ U ⊆ S, ∀ g ∈ U, β * Z L (U.erase g) ≤ Z L U) :
    ((fiber L S e es).card : ℝ) ≤ Z L S / β^n := by
  classical
  by_cases hn : (fiber L S e es).Nonempty
  · obtain ⟨fc,hfc⟩ := hn
    obtain ⟨_,nd,hsub,_⟩ := mem_filter.mp hfc
    match es with
    | [] | [_] => simp at hlen
    | p::q::rest =>
      have hr : rest.length = n := by simp at hlen; omega
      have sub : rest.toFinset ⊆ S := by
        intro x hx
        apply hsub
        simpa using Or.inr (Or.inr (List.mem_toFinset.mp hx)) 
      have hcard : rest.toFinset.card = n :=
        (List.toFinset_card_of_nodup (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).trans hr
      have hle := card_le_card sub
      have index : S.card - (S \ rest.toFinset).card = n := by
        rw [card_sdiff_of_subset sub]; omega
      have hiter := iterated_deletion (Z L) hb.le S (S \ rest.toFinset) sdiff_subset step
      rw [index] at hiter
      apply (le_div_iff₀ (pow_pos hb n)).mpr
      rw [mul_comm]
      apply le_trans _ hiter
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb.le _)
      unfold Z
      exact_mod_cast fiber_bound L S e p q rest
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    unfold Z
    positivity

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem count_step (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) {u v : V}
    (adj : G.Adj u v) (sub : S ⊆ G.edgeFinset) (missing : s(u,v) ∉ S)
    {b : ℝ} (hb : 1 < b) (hd : 0 < G.maxDegree-1)
    (hlist : threshold (G.maxDegree-1 : Nat) (capped G) b ≤ ((L s(u,v)).card : ℝ))
    (ih : ∀ U ⊆ S, ∀ g ∈ U, (b*(G.maxDegree-1 : Nat))*Z L (U.erase g) ≤ Z L U) :
    (b*(G.maxDegree-1 : Nat)) * Z L S ≤ Z L (insert s(u,v) S) := by
  classical
  let d : Nat := G.maxDegree-1
  let m := capped G
  let N := Fintype.card V
  let flaws (j : Nat) (xs : List V) := fiber L S s(u,v) (links u (xs++[v]))
  let pool (j : Nat) := (completions G v u v (2*j+3)).biUnion (flaws j)
  let A := eligible G L S u v
  let B := successes G L S u v
  have cover : A ⊆ B ∪ (range N).biUnion pool := by
    rintro ⟨f,c⟩ h
    obtain ⟨hf,hc⟩ := keyed_mem.mp h
    obtain ⟨hc,legal⟩ := mem_sdiff.mp hc
    by_cases ok : Acyclic (Function.update f s(u,v) (some c))
    · exact mem_union_left _ (mem_filter.mpr ⟨h,ok⟩)
    · obtain ⟨j,hj,xs,hxs,_,hit⟩ := long_obstruction G adj sub missing hf hc legal ok
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨xs,hxs,hit⟩⟩)
  have hc : A.card ≤ (colorings L (insert s(u,v) S)).card + ∑ j ∈ range N, (pool j).card :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add (successes_bound G L S sub missing) card_biUnion_le))
  have db : (0 : ℝ) < d := by exact_mod_cast hd
  have bp : 0 < b*(d:ℝ) := mul_pos (by linarith) db
  have hz : 0 ≤ Z L S := by unfold Z; positivity
  have hp (j : Nat) : ((pool j).card : ℝ) ≤ (m : ℝ)*Z L S*(1/b)^(2*j+3) := by
    let n := 2*j+3
    let codes := completions G v u v n
    have hc' : (pool j).card ≤ ∑ xs ∈ codes, (flaws j xs).card := card_biUnion_le
    calc
      _ ≤ ∑ xs ∈ codes, ((flaws j xs).card : ℝ) := by exact_mod_cast hc'
      _ ≤ ∑ _xs ∈ codes, Z L S / (b*d)^n := by
        apply sum_le_sum
        intro xs hxs
        have len := completion_length G n hxs
        exact charge L S _ n _ (by simp [len]) bp ih
      _ = (codes.card : ℝ) * (Z L S / (b*d)^n) := by simp
      _ ≤ ((d : ℝ)^n*m) * (Z L S / (b*d)^n) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hz (pow_nonneg bp.le _))
        exact_mod_cast completion_bound G v adj.symm n
      _ = _ := by
        change ((d:ℝ)^n*m)*(Z L S/(b*d)^n) = (m:ℝ)*Z L S*(1/b)^n
        rw [mul_pow,div_pow,one_pow]
        field_simp [ne_of_gt db, show b ≠ 0 by linarith]
  have hsum : (∑ j ∈ range N, ((pool j).card : ℝ)) ≤
      ((m:ℝ)*Z L S) * (1/(b*(b^2-1))) := by
    apply (sum_le_sum (fun j (_ : j ∈ range N) => hp j)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (cycle_series hb N) (mul_nonneg (by positivity) hz)
  have hAR : (A.card : ℝ) ≤ Z L (insert s(u,v) S) + ∑ j ∈ range N, ((pool j).card : ℝ) := by
    unfold Z
    exact_mod_cast hc
  have hlow : Z L S * ((L s(u,v)).card : ℝ) ≤ A.card + 2*(d:ℝ)*Z L S := by
    unfold Z A d
    exact_mod_cast eligible_lower G L S adj
  change 2*(d:ℝ)+b*d+(m:ℝ)/(b*(b^2-1)) ≤ _ at hlist
  change (b*(d:ℝ))*Z L S ≤ _
  have hx := mul_le_mul_of_nonneg_right hlist hz
  simp only [div_eq_mul_inv, one_mul] at hx hsum
  linarith only [hAR,hsum,hlow,hx]

theorem deletion_ratio (G : SimpleGraph V) [DecidableRel G.Adj] (L : Sym2 V → Finset C)
    (delta : 2 ≤ G.maxDegree) {b : ℝ} (hb : 1 < b)
    (lists : ∀ e ∈ G.edgeFinset, threshold (G.maxDegree-1 : Nat) (capped G) b ≤ ((L e).card : ℝ))
    (H : Finset (Sym2 V)) (sub : H ⊆ G.edgeFinset) :
    ∀ e ∈ H, (b*(G.maxDegree-1 : Nat))*Z L (H.erase e) ≤ Z L H := by
  classical
  induction H using Finset.strongInduction with
  | _ H ih =>
    rintro ⟨u,v⟩ he
    have adj : G.Adj u v := by simpa using sub he
    have hr := count_step G L (H.erase s(u,v)) adj ((erase_subset ..).trans sub)
      (Finset.notMem_erase _ _) hb (by omega) (lists _ (sub he)) (fun U hU =>
        ih U (Finset.ssubset_of_subset_of_ssubset hU (erase_ssubset he)) (hU.trans ((erase_subset ..).trans sub)))
    simpa [insert_erase he] using hr

theorem acyclic_list_coloring (G : SimpleGraph V) [DecidableRel G.Adj] (L : Sym2 V → Finset C)
    (delta : 2 ≤ G.maxDegree) {b : ℝ} (hb : 1 < b)
    (lists : ∀ e ∈ G.edgeFinset, threshold (G.maxDegree-1 : Nat) (capped G) b ≤ ((L e).card : ℝ)) :
    ∃ f : Painting V C, Listed L f ∧ Supports G.edgeFinset f ∧ Proper f ∧ Acyclic f := by
  classical
  have db : 0 < G.maxDegree-1 := by omega
  have bp : 0 < b*(G.maxDegree-1 : Nat) := mul_pos (by linarith) (by exact_mod_cast db)
  have ih := iterated_deletion (Z L) bp.le G.edgeFinset ∅ (empty_subset _)
    (deletion_ratio G L delta hb lists)
  have hzero : (0:ℝ) < Z L ∅ := by
    unfold Z
    exact_mod_cast Finset.card_pos.mpr ⟨_,empty_coloring L⟩
  have hpos : (0:ℝ) < Z L G.edgeFinset := lt_of_lt_of_le (mul_pos (pow_pos bp _) hzero) ih
  unfold Z at hpos
  obtain ⟨f,h⟩ : (colorings L G.edgeFinset).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  exact ⟨f,mem_colorings.mp h⟩

end AcyclicIndex.Codegree
