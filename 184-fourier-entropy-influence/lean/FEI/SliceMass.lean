module

public import FEI.Ladder
public import FEI.Sperner
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Powerset

/-! Conditional pivotal densities on predecessor cubes. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a : Cube}

private theorem toFamily (a : Cube) :
    ∃ e : a.X ≃ Finset (Fin a.n), ∀ s t, a.sub s t ↔ e s ⊆ e t := by
  induction a with
  | unit =>
    let e : Unit ≃ Finset (Fin 0) :=
      { toFun := fun _ => ∅
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := by intro s; ext i; exact Fin.elim0 i }
    exact ⟨e,fun _ _ => iff_of_true trivial (Subset.refl _)⟩
  | bit =>
    let e : Bool ≃ Finset (Fin 1) :=
      { toFun := fun x => if x then {0} else ∅
        invFun := fun s => decide (0 ∈ s)
        left_inv := by intro x; cases x <;> simp
        right_inv := by
          intro s
          ext i
          rw [Subsingleton.elim i (0 : Fin 1)]
          by_cases h : (0 : Fin 1) ∈ s <;> simp [h] }
    refine ⟨e, ?_⟩
    change ∀ x y : Bool, (x = true → y = true) ↔ e x ⊆ e y
    intro x y
    cases x <;> cases y <;> simp [e]
  | pair a b ha hb =>
    obtain ⟨e,he⟩ := ha
    obtain ⟨f,hf⟩ := hb
    let g : (a.X × b.X) ≃ Finset (Fin (a.n+b.n)) :=
      ((e.prodCongr f).trans Finset.sumEquiv.symm.toEquiv).trans finSumFinEquiv.finsetCongr
    refine ⟨g, ?_⟩
    rintro ⟨s,t⟩ ⟨u,v⟩
    change (a.sub s u ∧ b.sub t v) ↔
      ((e s).disjSum (f t)).map finSumFinEquiv.toEmbedding ⊆
        ((e u).disjSum (f v)).map finSumFinEquiv.toEmbedding
    simp only [he,hf,map_subset_map,disjSum_subset,toLeft_disjSum,toRight_disjSum]

private theorem cap_eq_middle (d : ℕ) :
    cap d = (d.choose (d/2) : ℝ) / 2^d := by
  rcases Nat.even_or_odd d with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [cap,show (j+j+1)/2 = j by omega,show (j+j)/2 = j by omega,← two_mul,
      central,Nat.centralBinom_eq_two_mul_choose,pow_mul]
    norm_num
  · have hs : (2*j+1).choose (j+1) = (2*j+1).choose j := by
      simpa only [show 2*j+1-j = j+1 by omega] using
        (Nat.choose_symm (show j ≤ 2*j+1 by omega))
    rw [cap,show (2*j+1+1)/2 = j+1 by omega,show (2*j+1)/2 = j by omega,
      central,Nat.centralBinom_eq_two_mul_choose,show 2*(j+1) = 2*j+1+1 by omega,
      Nat.choose_succ_succ',hs,Nat.cast_add,pow_succ,pow_succ,pow_mul]
    norm_num
    ring

private theorem density {d : ℕ} (e : a.X ≃ Finset (Fin d)) {f : Fn a} (hf : Boolean f) :
    avg f = ((univ.filter fun s => f (e.symm s) = 1).card:ℝ) / 2^d := by
  rw [avg,Fintype.card_congr e,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,← e.symm.sum_comp f,natCast_card_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases hf (e.symm i) with h|h <;> simp [h]

private theorem sq_jensen (d : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : (∑ j ∈ range (d+1), w j) ≤ 1) :
    (∑ j ∈ range (d+1), w j * (d.choose j:ℝ))^2 ≤
      ∑ j ∈ range (d+1), w j * (d.choose j:ℝ)^2 := by
  let c := ∑ j ∈ range (d+1), w j * (d.choose j:ℝ)
  have he (j : ℕ) : 2*c*(w j * (d.choose j:ℝ)) - c^2*w j ≤ w j * (d.choose j:ℝ)^2 := by
    linarith only [mul_nonneg (hw j) (sq_nonneg ((d.choose j:ℝ) - c))]
  have hh := sum_le_sum (s := range (d+1)) (fun j _ => he j)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hh
  change 2*c*c - c^2*_ ≤ _ at hh
  apply le_trans _ hh
  change c^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg c)]

private theorem linear_density {u v : Fn a} (h : SwapSlice u v)
    {A L : ℝ} (hA : 0 ≤ A) (hl : ∀ j ≤ a.n, (a.n.choose j:ℝ)^2 ≤
      L * 2^a.n * (a.n.choose j:ℝ) + A * 2^a.n * (∑ k ∈ range (a.n-j), (a.n.choose k:ℝ))) :
    (avg v - avg u)^2 ≤ L * (avg v - avg u) + A * avg u := by
  obtain ⟨e,he⟩ := toFamily a
  let C := univ.filter (fun s => diff u v (e.symm s) = 1)
  let B := univ.filter (fun s => u (e.symm s) = 1)
  have hc {s} (hs : s ∈ C) : v (e.symm s) = 1 ∧ u (e.symm s) = 0 := by
    have hh := (mem_filter.mp hs).2
    unfold diff at hh
    rcases h.low (e.symm s) with l|l <;> rcases h.high (e.symm s) with k|k
    · norm_num [l,k] at hh
    · exact ⟨k,l⟩
    · norm_num [l,k] at hh
    · norm_num [l,k] at hh
  have hd : Disjoint C B := by
    apply disjoint_left.mpr
    intro s hs ht
    have := (mem_filter.mp ht).2
    linarith only [this,(hc hs).2]
  have hu : ∀ s ∈ C, ∀ t, s ⊂ t → t ∈ B := by
    intro s hs t hst
    obtain ⟨ht,hn⟩ := Finset.ssubset_iff_subset_ne.mp hst
    refine mem_filter.mpr ⟨mem_univ _,h.swap _ _ ?_ (e.symm.injective.ne hn) (hc hs).1⟩
    rwa [he,e.apply_symm_apply,e.apply_symm_apply]
  obtain ⟨w,hw,hs,hm,hb⟩ := sperner_masses C B hd hu
  have hsq : (C.card:ℝ)^2 ≤ L * 2^a.n * (C.card:ℝ) + A * 2^a.n * (B.card:ℝ) := by
    rw [hm]
    apply (sq_jensen _ w hw hs).trans
    apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ A * (2:ℝ)^a.n by positivity)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    linarith only [mul_le_mul_of_nonneg_left (hl j hj') (hw j)]
  have hec : avg v - avg u = (C.card:ℝ) / 2^a.n := by
    rw [← avg_sub]
    apply density e (f := diff u v)
    intro x
    have hm' := h.mono x
    rcases h.low x with l|l <;> rcases h.high x with k|k
    · norm_num [diff,l,k]
    · norm_num [diff,l,k]
    · norm_num [l,k] at hm'
    · norm_num [diff,l,k]
  have heb : avg u = (B.card:ℝ) / 2^a.n := density e h.low
  rw [hec,heb]
  field_simp
  linarith only [hsq]

theorem SwapSlice.cap_bound {u v : Fn a} (h : SwapSlice u v) :
    (avg v - avg u)^2 ≤ cap a.n * (avg v - avg u) := by
  suffices hh : (avg v - avg u)^2 ≤ cap a.n * (avg v - avg u) + 0 * avg u by simpa using hh
  apply linear_density h le_rfl
  intro j _
  rw [cap_eq_middle,div_mul_cancel₀ _ (by positivity),zero_mul,zero_mul,add_zero,sq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_middle j a.n

theorem SwapSlice.slope_bound {u v : Fn a} (h : SwapSlice u v) {A : ℝ} (hA : SlopeOK a.n A) :
    (avg v - avg u)^2 ≤ 1/2^a.n * (avg v - avg u) + A * avg u := by
  apply linear_density h hA.1
  intro j hj
  rw [div_mul_cancel₀ _ (by positivity)]
  have hh := hA.2 (a.n-j) (Nat.sub_le _ _)
  rw [Nat.choose_symm hj] at hh
  linarith only [hh]

end FEI
