module

public import HerzogSchonheim.Propagate
import all HerzogSchonheim.RankThree

/-! # The subdegree obstruction in a primitive action of degree eighteen -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

omit [Finite G] in
private theorem remainder (x : X) (s : Set X) (h : x ∉ s) (hs : stabilizer G x ≤ stabilizer G s)
    (hc : Nat.card X = 18) (hl : 10 ≤ s.ncard)
    (hdeg : ∀ y, x ≠ y → (orbit (stabilizer G x) y).ncard ∈ [5,6,10,12,15,16]) :
    s.ncard = 17 ∨ ∃ z, x ≠ z ∧ s.ncard + (orbit (stabilizer G x) z).ncard = 17 := by
  by_cases he : insert x s = Set.univ
  · have := congrArg Set.ncard he
    rw [Set.ncard_univ,Set.ncard_insert_of_notMem h] at this
    exact .inl (by omega)
  obtain ⟨z,hz⟩ : ∃ z, z ∉ insert x s := by
    by_contra! hh
    exact he (Set.eq_univ_of_forall hh)
  have hn : x ≠ z := fun e => hz (.inl e.symm)
  let A := stabilizer G x
  have large (w : X) (hw : x ≠ w) : 5 ≤ (orbit A w).ncard :=
    (by decide : ∀ k ∈ [5,6,10,12,15,16], 5 ≤ k) _ (hdeg w hw)
  have hd (w : X) (hw : w ∉ s) : Disjoint (orbit A w) s := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨g,rfl⟩ hh
    have hu : g.val • s = s := mem_stabilizer_iff.mp (hs g.property)
    exact hw ((Set.smul_mem_smul_set_iff (a := g.val)).mp (hu.symm ▸ (show g.val • w ∈ s from hh)))
  have hz' : z ∉ s := fun h => hz (.inr h)
  have hu : insert x (orbit A z ∪ s) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => by_contradiction fun hw => ?_
    have hw' : x ≠ w := fun e => hw (.inl e.symm)
    have hdis : Disjoint (orbit A w) (orbit A z ∪ s) :=
      Disjoint.union_right (sep (fun h => hw (.inr (.inl h)))) (hd w (fun h => hw (.inr (.inr h))))
    have hh := Set.ncard_le_card (orbit A w ∪ (orbit A z ∪ s))
    rw [Set.ncard_union_eq hdis,Set.ncard_union_eq (hd z hz')] at hh
    have := large w hw'
    have := large z hn
    omega
  have hh := congrArg Set.ncard hu
  rw [Set.ncard_univ,Set.ncard_insert_of_notMem (show x ∉ orbit A z ∪ s from
    fun hu => Or.elim hu (outside hn) h),Set.ncard_union_eq (hd z hz')] at hh
  exact .inr ⟨z,hn,by change s.ncard + (orbit A z).ncard = 17;omega⟩

omit [Finite G] in
private theorem eighteen_degrees [IsPreprimitive G X] [Nontrivial X] (x : X)
    (hc : Nat.card X = 18)
    (hdeg : ∀ y, x ≠ y → (orbit (stabilizer G x) y).ncard ∈ [5,6,10,12,15,16]) : False := by
  let A := stabilizer G x
  have hs (y : X) : A ≤ stabilizer G (orbit A y) := fun g h =>
    mem_stabilizer_iff.mpr (smul_orbit (⟨g,h⟩ : A) _)
  have pair (y z : X) (hy : x ≠ y) (hz : x ≠ z) (hne : z ∉ orbit A y) :
      let a := (orbit A y).ncard
      let b := (orbit A z).ncard
      a+b = 17 ∨ ∃ w, x ≠ w ∧ a+b+(orbit A w).ncard = 17 := by
    have hh : A ≤ stabilizer G (orbit A y ∪ orbit A z) := by
      intro g h
      apply mem_stabilizer_iff.mpr
      rw [Set.smul_set_union,mem_stabilizer_iff.mp (hs y h),mem_stabilizer_iff.mp (hs z h)]
    have he := Set.ncard_union_eq (sep hne).symm
    have hu := remainder x (orbit A y ∪ orbit A z)
      (fun h => Or.elim h (outside hy) (outside hz)) hh hc (by
        rw [he]
        have hmin : ∀ k ∈ [5,6,10,12,15,16], 5 ≤ k := by decide
        exact Nat.add_le_add (hmin _ (hdeg _ hy)) (hmin _ (hdeg _ hz))) hdeg
    rw [he] at hu
    exact hu
  obtain ⟨y,hy,h5⟩ : ∃ y, x ≠ y ∧ (orbit A y).ncard = 5 := by
    by_contra! hn
    obtain ⟨y,hy⟩ := exists_ne x
    have hj (z : X) (hz : x ≠ z) : (orbit A z).ncard ∈ [6,10,12,15,16] :=
      (List.mem_cons.mp (hdeg z hz)).resolve_left (hn z hz)
    have h1 := hj y hy.symm
    obtain ⟨z,hz⟩ : ∃ z, z ∉ insert x (orbit A y) := by
      by_contra! h
      have hh := congrArg Set.ncard (Set.eq_univ_of_forall h)
      rw [Set.ncard_univ,Set.ncard_insert_of_notMem (outside hy.symm)] at hh
      change (orbit A y).ncard + 1 = Nat.card X at hh
      simp at h1
      omega
    have hne : x ≠ z := fun h => hz (.inl h.symm)
    have h2 := hj z hne
    rcases pair y z hy.symm hne (fun h => hz (.inr h)) with h | ⟨w,hw,h⟩
    · simp at h1 h2
      omega
    have h3 := hj w hw
    simp at h1 h2 h3
    omega
  apply no_short_suborbit (G := G) hy (by rw [h5];decide) (by rw [h5,hc];decide)
  intro z hz hne
  have h2 := hdeg z hz
  change (orbit A z).ncard ∈ _ at h2
  have hh : (orbit A z).ncard = 6 ∨ (orbit A z).ncard = 12 := by
    rcases pair y z hy hz hne with h | ⟨w,hw,h⟩
    · omega
    have h3 := hdeg w hw
    change (orbit A w).ncard ∈ _ at h3
    simp at h2 h3
    omega
  change (orbit A y).ncard < (orbit A z).ncard ∧ _
  rcases hh with hh | hh <;> rw [h5,hh] <;> decide

end HerzogSchonheim
