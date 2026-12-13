module

public import HerzogSchonheim.CutChoices
public import HerzogSchonheim.SupportCount

/-! # The degree-fifteen estimate without assuming that five divides a point stabilizer -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Finset Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {A : Subgroup G}

def cutPlan (p : ℕ) (R : List ℕ) : Plan :=
  if R = [48] then .leaf [15,20,48]
  else if R = [27,36] then .split [3,p] (.leaf [15,27,36,20*p]) (.leaf [15,20,36,54])
  else if R = [27,96] then .split [3,p] (.leaf [15,27,96,20*p]) (.leaf [15,20,54,96])
  else .split [3,p] (.leaf [15,36,81,96,20*p]) (.leaf [15,20,36,96,162])

set_option maxHeartbeats 15000000 in
theorem cut_plan : ∀ q ∈ [11,13,17,19,23], ∀ R ∈ [[48],[27,36],[27,96],[36,81,96]],
    (cutPlan q R).check q (15::20::R) = true := by decide +kernel

theorem single_image (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 15) (hs : Smooth235 A.normalCore.index) : ¬25 ∣ A.normalCore.index := by
  let X := G ⧸ A
  have hc : Nat.card X = 15 := ha
  have hpr : IsPreprimitive G X := primitive_fifteen hG ha
  let f := toPermHom G X
  let e : MulActionHom (⇑f.rangeRestrict) X X := ⟨id,fun _ _ => rfl⟩
  have hpr' : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := e) Function.surjective_id
  have he : A.normalCore.index = Nat.card f.range := by rw [normalCore_eq_ker,index_ker]
  rw [he] at hs ⊢
  exact single_five hs (.inr hc)

def NoPureTen (G : Type*) [Group G] : Prop :=
  ∀ A : Subgroup G, Smooth235 A.normalCore.index → A.index ≠ 10

theorem Inside.fifteen_pure (W : Inside n p U g) (ht : NoPureTen G)
    {i : ι} (hi : (U i).index = 15) (hs : Smooth235 (U i).normalCore.index) : InnerPrice n U := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 G := Classical.arbitrary _
  obtain ⟨L,hL,hk⟩ := cut_choices P (show Nat.card (G ⧸ U i) = 15 from hi)
  apply Plan.sound W _ (cut_plan p W.mem L hL)
  intro j
  by_cases hh : i = j
  · subst j
    exact ⟨15,by simp,by rw [hi]⟩
  let B := U j ⊔ (U i).normalCore
  have hd : B.index ∣ (U j).index := index_dvd_of_le le_sup_left
  have he : B.index ∣ (U i).normalCore.index := index_dvd_of_le le_sup_right
  by_cases h5 : 5 ∣ B.index
  · have h25 : ¬25 ∣ B.index := fun h => single_image W.sev hi hs (h.trans he)
    have h10 : B.index ≠ 10 := ht B (fun q hp h => hs q hp
      (h.trans (index_dvd_of_le (normal_le_normalCore.mpr le_sup_right))))
    have hq (q : ℕ) (hp : q.Prime) (h : q ∣ B.index) : q ∈ [2,3,5] := by
      simpa using hs q hp (h.trans he)
    obtain ⟨a,ha,had⟩ := reach_sound (L := [15,20,25]) (miss := [10]) (m := 8) (k := 3)
      (by decide : 0 < 5) (by decide +kernel) hq (W.proj_min (i := i) j) (by simp [h10]) h5
    refine ⟨a,?_,had.trans hd⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> first | contradiction | simp
  obtain ⟨k,hk',hd'⟩ := fifteen_cut P W.min hi hs (project_disjoint (W.part.disjoint hh)) h5
  obtain ⟨a,ha,had⟩ := hk k hk'
  exact ⟨a,by simp [ha],had.trans (hd'.trans hd)⟩

end HerzogSchonheim.Exponents

