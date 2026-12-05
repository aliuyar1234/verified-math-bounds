import AmbidextrousSofa.CoreBox

namespace AmbidextrousSofa.Ordered
open Set

private theorem gradient_path_bounds {α : Type*} (s v d : α → ℝ) (a : α) (xs : List α)
    (step : ∀ i j, i ∈ a::xs → j ∈ a::xs → s i<s j → 0≤v j-v i ∧ d j-d i ∈ Icc 0 (s j-s i))
    (ord : (a::xs).Pairwise (fun i j => s i<s j)) :
    firstVariation s v d (a::xs) ∈ Icc 0 (v ((a::xs).getLast (by simp))-v a) := by
  induction xs generalizing a with
  | nil => simp [firstVariation]
  | cons b xs ih =>
    have hab := (List.pairwise_cons.mp ord).1 b (by simp)
    obtain ⟨hb,hd₁,hd₂⟩ := step a b (by simp) (by simp) hab
    obtain ⟨hl,hr⟩ := ih b (fun i j hi hj => step i j (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj))
      (List.pairwise_cons.mp ord).2
    have hg : (v b-v a)*(d b-d a)/(s b-s a) ∈ Icc 0 (v b-v a) :=
      ⟨div_nonneg (mul_nonneg hb hd₁) (sub_nonneg.mpr hab.le),
        (div_le_iff₀ (sub_pos.mpr hab)).mpr (mul_le_mul_of_nonneg_left hd₂ hb)⟩
    rw [firstVariation,List.getLast_cons_cons]
    constructor <;> linarith [hg.1,hg.2]

private theorem sides_gradient {N} (T n B C f g : Fin (N+1) → ℝ) (hs : n (Fin.last N)=T 0)
    (hf : g (Fin.last N)=f 0) :
    edgeGradient T n B C f g =
      firstVariation T B f (List.finRange (N+1))+firstVariation n C g (List.finRange (N+1)).reverse := by
  rw [← edgeGradient_eq,D_bridge T n _ _ hs,D_bridge T n _ _ hs,D_bridge T n _ _ hs, hf]
  rw [dirichlet_expansion T B f,dirichlet_expansion n C g]
  ring

private theorem path_box {α : Type*} (s v d : α → ℝ) (ls : List α) (nonempty : ls≠[]) (z : ℝ)
    (bounds : ∀ i,v i ∈ Icc 0 z)
    (incr : ∀ i j,s i<s j → 0≤v j-v i ∧ d j-d i ∈ Icc 0 (s j-s i))
    (ord : ls.Pairwise (fun i j => s i<s j)) : firstVariation s v d ls ∈ Icc 0 z := by
  obtain ⟨a,xs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have hh := gradient_path_bounds s v d a xs (fun i j _ _ h => incr i j h) ord
  exact ⟨hh.1,by linarith [hh.2,(bounds a).1,(bounds ((a::xs).getLast (by simp))).2]⟩

theorem ell_box {S s m e z} (b : CaseBody S s m e z) (side reflect : Bool) :
    let ps := List.ofFn (orientedCore s z side reflect)
    edgeGradient coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG ∈ Icc 0 (2*z) := by
  let ps := List.ofFn (orientedCore s z side reflect)
  have fmatch : coreG (Fin.last 43)=coreF 0 := by
    have hh := (Schedule.table (retainedIndex (Fin.last 43))).2.2.2.2
    have he : (retainedIndex (Fin.last 43)).rev=retainedIndex 0 := by decide
    unfold coreF coreG
    rw [← hh,he]
  have monoQ (right : Bool) : Monotone (support (quarterGraph ps right)) :=
    support_monotone (quarterGraph_compact ps right) (quarterGraph_nonempty ps right)
      (by rintro _ ⟨x,hx,rfl⟩;exact hx.1)
  have hl := path_box coreSlope (coreLeft ps) coreF (List.finRange 44) (by simp) z
    (fun i => (core_right_left_nonneg b side reflect i).1) (by
      intro i j h
      obtain ⟨h₁,h₂,_,_⟩ := core_increment (core_ok.leftOrder.lt_iff_lt.mp h)
      exact ⟨sub_nonneg.mpr (monoQ false h.le),h₁,h₂⟩)
    ((List.pairwise_lt_finRange _).imp (fun h => core_ok.leftOrder h))
  have hr := path_box coreCot (coreRight ps) coreG (List.finRange 44).reverse (by simp) z
    (fun i => (core_right_left_nonneg b side reflect i).2) (by
      intro i j h
      obtain ⟨_,_,h₁,h₂⟩ := core_increment (core_ok.rightOrder.lt_iff_gt.mp h)
      exact ⟨sub_nonneg.mpr (monoQ true h.le),h₁,h₂⟩)
    (List.pairwise_reverse.mpr ((List.pairwise_lt_finRange _).imp (fun h => core_ok.rightOrder h)))
  dsimp only
  rw [sides_gradient coreSlope coreCot _ _ coreF coreG core_bridge_symmetry fmatch]
  change _+_ ∈ Icc 0 (2*z)
  exact ⟨add_nonneg hl.1 hr.1,by linarith [hl.2,hr.2]⟩

end AmbidextrousSofa.Ordered
