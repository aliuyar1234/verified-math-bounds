module

public import HerzogSchonheim.Admission
import all HerzogSchonheim.RankThree

/-! # Double transitivity for the primitive images of degrees twenty-eight and thirty -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

private theorem suborbit_big [IsPreprimitive G X] [Nontrivial X] {x : X} (hp : p.Prime)
    (hx : ¬p ∣ (stabilizer G x).index) (ha : p ∣ (stabilizer G x).normalCore.index)
    (hc : (Nat.card X = 28 ∨ Nat.card X = 30) ∧ p = 13)
    {y z : X} (hy : x ≠ y) (hz : x ≠ z) : y ∈ orbit (stabilizer G x) z := by
  by_contra hn
  let A := stabilizer G x
  let U := orbit A y
  let V := orbit A z
  have hd : Disjoint U V := sep hn
  have hxy : x ∉ U := outside hy
  have hxz : x ∉ V := outside hz
  have hne : x ∉ U ∪ V := fun h => (Set.mem_union _ _ _ |>.mp h).elim hxy hxz
  have hmin (w : X) (hw : x ≠ w) := subdegree_min hp hw hx ha
  have h1 : p ≤ U.ncard := hmin y hy
  have h2 : p ≤ V.ncard := hmin z hz
  have eq : insert x (U ∪ V) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => by_contradiction fun hw => ?_
    have h3 : p ≤ (orbit A w).ncard := hmin w (fun e => hw (by rw [← e];simp))
    have h4 : Disjoint (orbit A w) (U ∪ V) := by
      exact Disjoint.union_right (sep (fun h => hw (.inr (.inl h)))) (sep (fun h => hw (.inr (.inr h))))
    have hh := Set.ncard_le_card (orbit A w ∪ (U ∪ V))
    rw [Set.ncard_union_eq h4,Set.ncard_union_eq hd] at hh
    omega
  have he := congrArg Set.ncard eq
  rw [Set.ncard_univ,Set.ncard_insert_of_notMem hne,Set.ncard_union_eq hd] at he
  have hs : (U.ncard < V.ncard ∧ Nat.Coprime U.ncard V.ncard) ∨
      (V.ncard < U.ncard ∧ Nat.Coprime V.ncard U.ncard) := by
    have check : ∀ a ∈ Finset.Icc 13 16, ∀ b ∈ Finset.Icc 13 16,
        (a + b = 27 ∨ a + b = 29) →
        (a < b ∧ Nat.Coprime a b) ∨ (b < a ∧ Nat.Coprime b a) := by decide +kernel
    exact check _ (Finset.mem_Icc.mpr (by omega)) _ (Finset.mem_Icc.mpr (by omega)) (by omega)
  rcases hs with ⟨hlt,hco⟩ | ⟨hlt,hco⟩
  · exact no_two hy hz hn (hp.one_lt.trans_le h1) hlt hco he
  rw [add_comm U.ncard] at he
  exact no_two hz hy (fun h => hn (mem_orbit_symm.mp h)) (hp.one_lt.trans_le h2) hlt hco he

theorem orbit_other [IsPreprimitive G X] [Nontrivial X] {x : X}
    (hx : ¬13 ∣ (stabilizer G x).index) (ha : 13 ∣ (stabilizer G x).normalCore.index)
    (hc : Nat.card X = 28 ∨ Nat.card X = 30) {y : X} (hy : x ≠ y) :
    (orbit (stabilizer G x) y).ncard = Nat.card X - 1 := by
  have he : orbit (stabilizer G x) y = ({x}ᶜ : Set X) := by
    ext z
    constructor
    · intro hz h
      exact outside hy ((show z = x from h) ▸ hz)
    intro hz
    exact suborbit_big (by decide : Nat.Prime 13) hx ha ⟨hc,rfl⟩ (Ne.symm hz) hy
  rw [he,Set.ncard_compl,Set.ncard_singleton]

omit [Finite G] in
theorem orbit_closed {S : ℕ → Prop} (hz : S 0) (ha : ∀ a b, S a → S b → S (a+b)) (s : Set X) (hs : ∀ x ∈ s, orbit G x ⊆ s)
    (ht : ∀ x ∈ s, S (orbit G x).ncard) : S s.ncard := by
  suffices ∀ m : ℕ, ∀ t : Set X, t.ncard = m → (∀ x ∈ t, orbit G x ⊆ t) →
      (∀ x ∈ t, S (orbit G x).ncard) → S m from this _ s rfl hs ht
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t he hi hh
    rcases t.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
    · rw [h0,Set.ncard_empty] at he
      exact he ▸ hz
    let r := t \ orbit G x
    have hu : r.ncard + (orbit G x).ncard = m := by
      rw [← he]
      exact Set.ncard_sdiff_add_ncard_of_subset (hi _ hx)
    have hp : 0 < (orbit G x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
    have hr : S r.ncard := by
      refine ih _ (by omega) r rfl ?_ (fun y hy => hh _ hy.1)
      intro y hy z hz
      exact ⟨hi _ hy.1 hz,fun hz' => hy.2 (mem_orbit_trans (mem_orbit_symm.mp hz) hz')⟩
    exact hu ▸ ha _ _ hr (hh _ hx)

theorem short_primitive {A B : Subgroup G} {a b : G}
    (ha : A.index = 28 ∨ A.index = 30) (hb : B.index = 30 ∨ B.index = 32 ∨ B.index = 40)
    (hne : A.index ≠ B.index) (hp : 13 ∣ A.normalCore.index)
    (hc : IsPreprimitive G (G ⧸ A)) (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : False := by
  let Y := G ⧸ A
  let x : Y := QuotientGroup.mk (1:G)
  have he : stabilizer G x = A := stabilizer_quotient _
  have hx : Nat.card Y = A.index := rfl
  have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let T := B.subgroupOf A
  let s := orbit B x
  have hl : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  have hu : s.ncard < A.index := Set.ncard_lt_card (intransitive_of_disjoint hd x)
  have hs : T.index * A.index = s.ncard * B.index := by
    have hh := index_inf (H := B) (K := A)
    rw [inf_comm,index_inf] at hh
    change A.relIndex B * B.index = T.index * A.index at hh
    have ht : A.relIndex B = s.ncard := by
      rw [← he,relIndex,stabilizer_subgroupOf,index_stabilizer]
    rwa [ht,eq_comm] at hh
  have hoff : A.index-1 ∣ (s.ncard-1)*T.index := by
    let V := s \ {x}
    have hv : V.ncard = s.ncard - 1 := by
      have hh := Set.ncard_sdiff_add_ncard_of_subset (show ({x} : Set Y) ⊆ s from
        Set.singleton_subset_iff.mpr (mem_orbit_self _))
      rw [Set.ncard_singleton] at hh
      unfold V
      omega
    rw [← hv]
    apply orbit_closed (G := T) (S := fun t => A.index-1 ∣ t*T.index)
      (by simp) (fun u v h1 h2 => by rw [add_mul];exact dvd_add h1 h2)
    · intro y hy z hz
      obtain ⟨g,rfl⟩ := hz
      have hh : g.val.val • x = x := mem_stabilizer_iff.mp (he.symm ▸ g.val.property : g.val.val ∈ stabilizer G x)
      exact ⟨mem_orbit_trans (show g • y ∈ orbit B y from ⟨⟨_,g.property⟩,rfl⟩) hy.1,
        fun h => hy.2 (MulAction.injective g.val.val ((show g.val.val • y = x from h).trans hh.symm))⟩
    intro y hy
    have hy' : (orbit A y).ncard = A.index - 1 := by
      have hh := orbit_other (G := G) (x := x) (by rw [he];omega) (by rwa [he])
        (by omega) (Ne.symm (show y ≠ x from hy.2))
      rwa [he,hx] at hh
    have hh := index_dvd_of_le (inf_le_left : stabilizer A y ⊓ T ≤ stabilizer A y)
    rwa [index_inf,relIndex,stabilizer_subgroupOf,index_stabilizer,index_stabilizer,hy'] at hh
  have ht : A.index * (A.index-1) ∣ (s.ncard-1)*(s.ncard*B.index) := by
    rw [← hs,mul_comm T.index,← mul_assoc,mul_comm _ A.index,mul_assoc]
    exact mul_dvd_mul_left _ hoff
  have hv := orbit_multiple B x
  rw [hx] at hv
  exact (by decide +kernel : ∀ m ∈ [28,30], ∀ k ∈ [30,32,40], m ≠ k → ∀ r ∈ Finset.Ico 1 m,
    m ∣ r*k → ¬m*(m-1) ∣ (r-1)*(r*k)) _ (by simpa using ha) _ (by simpa using hb) hne _
    (Finset.mem_Ico.mpr ⟨hl,hu⟩) hv ht

end HerzogSchonheim
