module

public import HerzogSchonheim.FourAxes

/-! # Two exclusions in the first residual and the mass bound without the fifth prime -/

public section
namespace HerzogSchonheim.Exponents
open Subgroup MulAction Equiv
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {H : Subgroup G} {p n : ℕ}

theorem MaxBoth.no_ten (h : Pad G n p) (hh : MaxBoth.{u,v} n p H)
    (hG : ∀ U : Subgroup H, U ≠ ⊤ → 7 ≤ U.index)
    (A : Subgroup H) (hs : Smooth235 A.normalCore.index) (ha : A.index = 10) : False := by
  let X := H ⧸ A
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  have hc : Nat.card X = 10 := ha
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at ha;omega
  have hpr : IsPreprimitive H X := primitive_of_min (by decide : Nat.Prime 7)
    hG hn (by omega)
  let f := toPermHom H X
  let e : MulActionHom (⇑f.rangeRestrict) X X := ⟨id,fun _ _ => rfl⟩
  have hpr' : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := e) Function.surjective_id
  have he : A.normalCore.index = Nat.card f.range := by rw [normalCore_eq_ker,index_ker]
  let π := f.rangeRestrict
  have hsur : Function.Surjective π := f.rangeRestrict_surjective
  rw [he] at hs
  have hm (V : Subgroup f.range) (hv : V ≠ ⊤) : 8 ≤ V.index := by
    have hi : (V.comap π).index = V.index := index_comap_of_surjective V hsur
    have hl := hG (V.comap π) (fun ht => hv (index_eq_one.mp (hi.symm.trans (index_eq_one.mpr ht))))
    rw [hi] at hl
    have hu : ¬7 ∣ V.index := fun hd => by have := hs 7 (by decide) (hd.trans V.index_dvd_card);omega
    omega
  have : IsSimpleGroup f.range := primitive_simple hs (.inl hc) hm
  have ht := ten_small hc hs hm
  have hq : ¬p ∣ Nat.card f.range := fun hd => by have := hs p h.prime hd;have := h.large;omega
  have hd : 360 ∣ n := (by decide : 360 ∣ 5040).trans h.full
  have hb : UnitBound.{u,v} (psi n) f.range :=
    simple360_psi ht (ten_clean hc hs hm (.inl ht)) h.pos hd ((by decide : 70 ∣ 5040).trans h.full)
  obtain ⟨z,hz⟩ := exists_ne (1 : f.range)
  obtain ⟨x,rfl⟩ := hsur z
  exact hz (hh.trivial h hq (by rw [ht];exact hd)
    (simple360_theta ht (ten_clean hc hs hm (.inl ht)) h.pos hd) hb π x)

theorem MaxBoth.no_normal (h : Pad G n p) (hh : MaxBoth.{u,v} n p H)
    (A : Subgroup H) (ha : A.index = 7) (hN : A.Normal) : False := by
  let := Fintype.ofFinite (H ⧸ A)
  have hd : Nat.card (H ⧸ A) ∣ n := A.index_dvd_card.trans (H.card_subgroup_dvd_card.trans h.hd)
  have hq : ¬p ∣ Nat.card (H ⧸ A) := fun he => h.large.not_ge
    ((Nat.le_of_dvd (show 0 < A.index by omega) he).trans_eq ha)
  have hp : (Nat.card (H ⧸ A)).Prime := by change A.index.Prime;rw [ha];decide
  have ht : A = ⊤ := by
    refine top_unique fun x _ => (QuotientGroup.eq_one_iff _).mp ?_
    exact hh.trivial h hq hd (fun {_} => prime_comparison (h.th.of_dvd hd) hp)
      (fun {_} => prime_comparison (h.ps.of_dvd hd) hp) (QuotientGroup.mk' A) x
  rw [ht,index_top] at ha
  contradiction

open Finset Table
variable {ι : Type v} {U : ι → Subgroup G} {S : Finset ι}

omit [Finite G] in
theorem four_mass [Fintype G] [H.Normal] (h : Pad G n p) (hl : Last n p)
    (hk : MaxBoth.{u,v} n p H) (hi : Set.InjOn (fun i => (U i).index) S)
    (hd : ∀ i ∈ S, ¬p ∣ (U i).index) (g : ι → G) :
    (Nat.card G:ℚ) * (6/35 * mass U S) ≤
      ∑ x : G, density (theta n) (S.filter (Touch U g H x)) (fun i => (U i).relIndex H) := by
  let := Fintype.ofFinite (G ⧸ H)
  have hu := Comparison.upper (G := G) (N := H) (w := fun _ => 1) hk.1.1.choose_spec.2 S U g
  have hf (i : ι) := (U i).index_dvd_card.trans h.hd
  have hm := weighted_step (fun i _ => (h.th.2 _ (hf i)).1) (fun _ _ => zero_le_one) hu
    (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [one_mul,reward_unit] at hm
  rw [four_equal hl hd] at hm
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hm
  have hh := reward_lower hi (fun i he => (four_fit hl (hf i) (hd i he)).1)
    (fun i he => (four_fit hl (hf i) (hd i he)).2) (fun _ => 1)
  simpa only [reward_unit,four_base,one_div,mass] using hh

end HerzogSchonheim.Exponents
