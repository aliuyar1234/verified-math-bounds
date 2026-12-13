module

public import HerzogSchonheim.TenSwaps
import all HerzogSchonheim.Clean

/-! # Centralizers in a ten-point action -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

omit [IsPreprimitive M X] [DecidableEq X] in
theorem commute_fix {u t : M} (h : Commute u t) (ht : orderOf t = 3)
    (hu : (fixedBy X u).ncard = 2) : fixedBy X u ⊆ fixedBy X t := by
  intro x hx
  let P := zpowers t
  have hh : orbit P x ⊆ fixedBy X u := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
    have he : g.val • fixedBy X u = fixedBy X u := by
      rw [← hk]
      exact smul_zpow_fixedBy_eq_of_commute h k
    exact he ▸ Set.smul_mem_smul_set (a := g.val) hx
  have hl := Set.ncard_le_ncard hh
  have hd := (stabilizer P x).index_dvd_card
  rw [index_stabilizer,show P = _ from rfl,Nat.card_zpowers,ht] at hd
  rw [hu] at hl
  have he : orbit P x = {x} := by
    symm
    refine Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (mem_orbit_self _)) ?_
    rw [Set.ncard_singleton]
    exact ((Nat.prime_three.eq_one_or_self_of_dvd _ hd).resolve_right (by omega)).le
  have hi : t • x ∈ orbit P x := ⟨⟨t,mem_zpowers _⟩,rfl⟩
  rw [he] at hi
  exact hi

theorem ten_no_large (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (hm : Nat.card M = 2160) : False := by
  obtain ⟨t,ho,hf⟩ := ten_four hc hs hG hm
  let F := fixedBy X t
  let D := fixingSubgroup M F
  have hD : t ∈ D := (mem_fixingSubgroup_iff M).mpr fun _ hx => hx
  have hd : Nat.card D = 3 := by
    obtain ⟨s,hi,hh⟩ := Set.exists_subset_card_eq (show 2 ≤ F.ncard by rw [show F.ncard = 4 from hf];decide)
    obtain ⟨x,hx,hx'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (show s.ncard < F.ncard by
      rw [hh,show F.ncard = 4 from hf];decide)
    have hle : D ≤ fixingSubgroup M (insert x s) := fixingSubgroup_antitone M X (Set.insert_subset hx hi)
    have hu := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hle)
    rw [(ten_large_orbit hc hs hG hm hh hx').2] at hu
    have hl := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le (zpowers_le.mpr hD))
    rw [Nat.card_zpowers,ho] at hl
    omega
  have hN : stabilizer M F ≤ normalizer (D : Set M) := fun g hg =>
    mem_normalizer_iff_map_conj_eq.mpr (SubMulAction.fixingSubgroup_map_conj_eq (mem_stabilizer_iff.mp hg))
  have h8 := (ten_eight hc hs hG hm ho hf).trans (card_dvd_of_le hN)
  let C := centralizer (D : Set M)
  have he := h8.trans (central_bound D hd)
  rw [inf_of_le_left (centralizer_le_normalizer _)] at he
  have h4 : 4 ∣ Nat.card C := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) he
  have he (c : C) : Commute t c.val := mem_centralizer_iff.mp c.property _ hD
  have ht : 4 ∣ Fᶜ.ncard := by
    apply orbit_closed (G := C) (S := fun k => 4 ∣ k) (dvd_zero _) (fun _ _ => dvd_add)
    · rintro x hx _ ⟨c,rfl⟩
      have hh : c.val • Fᶜ = Fᶜ := movedBy_mem_fixedBy_of_commute (he c)
      exact hh ▸ Set.smul_mem_smul_set (a := c.val) hx
    intro x hx
    have hn : ¬2 ∣ Nat.card (stabilizer C x) := by
      intro h
      obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 2 h
      have he := ten_fix_two hc hs hG u.val.val (by rw [orderOf_coe,orderOf_coe,hu])
      exact hx (commute_fix (show Commute u.val.val t from
        (show Commute t u.val.val from mem_centralizer_iff.mp u.val.property _ hD).symm)
        ho he (mem_stabilizer_iff.mp u.property))
    rw [← index_stabilizer]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right
      (by rw [index_mul_card];exact h4)
  rw [Set.ncard_compl,hc,show F.ncard = 4 from hf] at ht
  contradiction

theorem ten_clean (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (hm : Nat.card M = 360 ∨ Nat.card M = 720) :
    Clean M := by
  intro g
  refine ⟨fun ho => ?_,(ten_orders hc hs
    (fun t => even_image (fun V h => (by decide : 7 ≤ 8).trans (hG V h)) M.subtype t) g).2⟩
  have hu := ten_fix_two hc hs hG (g^3) (by rw [orderOf_pow' _ (by decide),ho];decide)
  have ht : orderOf (g^2) = 3 := by rw [orderOf_pow' _ (by decide),ho];decide
  have hh := commute_fix ((Commute.refl g).pow_pow 3 2) ht hu
  have hi := ten_pair hc hs hG hu
  have hd := card_dvd_of_le (zpowers_le.mpr (show g^2 ∈ fixingSubgroup M (fixedBy X (g^3)) from
    (mem_fixingSubgroup_iff M).mpr fun _ hx => hh hx))
  rw [Nat.card_zpowers,ht] at hd
  omega

end HerzogSchonheim.Exponents

