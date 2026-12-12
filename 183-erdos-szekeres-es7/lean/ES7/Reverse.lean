import ES7.Reduction
import ES7.Ranks

/-! Reflection transports a terminal condition at the left endpoint to
one at the right. Reversing the three inputs cancels the determinant sign. -/
noncomputable section
namespace ES7
open Finset
def mirror : Point →ₗ[ℝ] Point where
  toFun x := (-x.1,x.2)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' t x := by ext <;> simp

@[simp] theorem mirror_twice (x : Point) : mirror (mirror x) = x := by
  change (- -x.1,x.2) = x
  simp

theorem mirror_inj : Function.Injective mirror := Function.LeftInverse.injective mirror_twice

theorem mirror_det (x y z : Point) : det (mirror x) (mirror y) (mirror z) = -det x y z := by
  change det (-x.1,x.2) (-y.1,y.2) (-z.1,z.2) = _
  unfold det
  ring

variable {S : Finset Point}

theorem GeneralPosition.mirror (h : GeneralPosition S) : GeneralPosition (S.image ES7.mirror) := by
  intro a ha b hb c hc ab ac bc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  rw [mirror_det]
  exact neg_ne_zero.mpr (h x hx y hy z hz (mt (congrArg ES7.mirror) ab)
    (mt (congrArg ES7.mirror) ac) (mt (congrArg ES7.mirror) bc))

theorem mirror_avoid (h : ¬ HasHeptagon S) : ¬ HasHeptagon (S.image mirror) := by
  rintro ⟨T,ts,tl,ci⟩
  have mm : T.image mirror ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (ts hy)
    simpa using hz
  refine h ⟨T.image mirror,mm,by rw [card_image_of_injective _ mirror_inj,tl],?_⟩
  have ci' := (convexIndependent_set_iff_inter_convexHull_subset (𝕜 := ℝ) (s := (↑T : Set Point))).mp ci
  apply (convexIndependent_set_iff_inter_convexHull_subset (𝕜 := ℝ) (s := (↑(T.image mirror) : Set Point))).mpr
  intro U hu x hx
  have rev : ∀ y ∈ T.image mirror, mirror y ∈ T := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    simpa using hz
  have hsub : mirror '' U ⊆ (↑T : Set Point) := by
    rintro _ ⟨y,hy,rfl⟩
    exact rev y (hu hy)
  have hc : mirror x ∈ convexHull ℝ (mirror '' U) := by
    rw [← mirror.image_convexHull]
    exact Set.mem_image_of_mem mirror hx.2
  obtain ⟨y,hy,hyx⟩ := ci' _ hsub ⟨rev x hx.1,hc⟩
  exact mirror_inj hyx ▸ hy

namespace Frame
def reverse (F : Frame S) : Frame (S.image mirror) where
  o := mirror F.o
  Q := F.Q.image Neg.neg
  pt := fun i => mirror (F.pt (-i))
  root := mem_image_of_mem _ F.root
  mem := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [neg_neg]
    exact mem_image_of_mem _ (F.mem j hj)
  different := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [neg_neg]
    exact fun e => F.different j hj (mirror_inj e)
  inj := by
    intro i hi j hj h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    simp only [neg_neg] at h
    exact congrArg Neg.neg (F.inj hx hy (mirror_inj h))
  left := by
    intro i hi j hj h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    simp only [neg_neg,mirror_det,swap _ (F.pt y) (F.pt x),neg_neg]
    exact F.left y hy x hx (neg_lt_neg_iff.mp h)
  size := by
    rw [card_image_of_injective _ neg_injective,card_image_of_injective _ mirror_inj,F.size]

variable {F : Frame S} {c : Bool} {T U : Finset ℝ} {a b d : ℝ} {n : ℕ}

theorem reverse_turn : F.reverse.turn c a b d ↔ F.turn c (-d) (-b) (-a) := by
  change 0 < side c * det (mirror (F.pt (-a))) (mirror (F.pt (-b))) (mirror (F.pt (-d))) ↔ _
  rw [mirror_det,cyclic,cyclic (F.pt (-b)),swap,neg_neg]
  rfl

theorem reverse_chain (h : F.chain c T) : F.reverse.chain c (T.image Neg.neg) := by
  intro a ha b hb d hd ab bd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  rw [reverse_turn,neg_neg,neg_neg,neg_neg]
  exact h z hz y hy x hx (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab)

theorem reverse_has (h : F.reverse.Has c (T.image Neg.neg) n) : F.Has c T n := by
  obtain ⟨W,hw,sz,ch⟩ := h
  refine ⟨W.image Neg.neg,?_,by rw [card_image_of_injective _ neg_injective,sz],?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hw hy)
    simpa using hz
  intro a ha b hb d hd ab bd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  exact reverse_turn.mp (ch z hz y hy x hx (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab))

end Frame

structure Window where
  S : Finset Point
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  c : Bool
  K : Finset ℝ
  W : Finset ℝ
  x : ℝ
  bal : F.Balanced K
  sub : W ⊆ K
  size : W.card = 24
  no : ¬ F.Has (!c) W 5
  last : x ∈ W
  mx : ∀ i ∈ W, i ≤ x
  cup : F.Starts c K 5 x

theorem to_window {F : Frame S} {K W : Finset ℝ} {c : Bool} {x : ℝ}
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (pat : F.T24Pattern K W c x) :
    Nonempty Window := by
  obtain ⟨bal,sub,sz,no,hx,(⟨mx,cup⟩ | ⟨mn,cup⟩)⟩ := pat
  · exact ⟨⟨S,gp,avoid,F,c,K,W,x,bal,sub,sz,no,hx,mx,cup⟩⟩
  refine ⟨⟨S.image mirror,gp.mirror,mirror_avoid avoid,F.reverse,c,K.image Neg.neg,W.image Neg.neg,
    -x,⟨image_mono Neg.neg bal.1,fun d h => bal.2 d (Frame.reverse_has h)⟩,image_mono Neg.neg sub,
    by rw [card_image_of_injective _ neg_injective,sz],fun h => no (Frame.reverse_has h),
    mem_image_of_mem _ hx,?_,?_⟩⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact neg_le_neg (mn j hj)
  obtain ⟨U,hu,ul,ch,xu,mx⟩ := cup
  refine ⟨U.image Neg.neg,image_mono Neg.neg hu,by rw [card_image_of_injective _ neg_injective,ul],
    Frame.reverse_chain ch,mem_image_of_mem _ xu,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact neg_le_neg (mx _ hj)

end ES7
