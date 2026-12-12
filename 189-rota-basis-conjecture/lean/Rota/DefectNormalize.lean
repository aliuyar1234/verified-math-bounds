import Rota.DefectChoice
import Rota.TwoSpecial
import Rota.FifteenMatroid

/-! Sort the rows by the two deletion tests followed by the two outside tests.
All of the counts here are counts of occurrences. -/
namespace Rota.Fifteen.Two
open Set Matroid Initial Reduction Function

variable {M : Board} {Y Z B : Set Point} {f : Pos → Point}

def dels (M : Board) (Y : Set Point) := {x ∈ Y | M.Indep (Y \ {x})}

theorem two_dels (h : Input M) (r : rk M Y = 4) (sz : Y.ncard = 5) :
    2 ≤ (dels M Y).ncard := by
  have one (x : Point) (hx : x ∈ Y) : ∃ y ∈ dels M Y, y ≠ x := by
    have single := (h.2 x.1).subset (singleton_subset_iff.mpr (show x ∈ row x.1 from mem_row_iff.mpr rfl))
    obtain ⟨J,hJ,hxJ⟩ := single.subset_isBasis'_of_subset (singleton_subset_iff.mpr hx)
    have card : J.ncard = 4 := by
      rw [← r,← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq,cast_rk,hJ.eRk_eq_encard]
    obtain ⟨y,e⟩ := ncard_eq_one.mp (show (Y \ J).ncard = 1 by rw [ncard_sdiff hJ.subset,sz,card])
    have m : y ∈ Y \ J := e.symm ▸ mem_singleton _
    have eq : Y \ {y} = J := by rw [← e]; have := hJ.subset; grind
    exact ⟨y,⟨m.1,by rw [eq]; exact hJ.indep⟩,fun he => m.2 (he.symm ▸ hxJ (mem_singleton x))⟩
  obtain ⟨a,ha⟩ := (ncard_pos (Set.toFinite Y)).mp (by omega)
  obtain ⟨b,hb,_⟩ := one a ha
  obtain ⟨c,hc,ne⟩ := one b hb.1
  exact (one_lt_ncard (Set.toFinite _)).mpr ⟨c,hc,b,hb,ne⟩

def stack (f : Pos → Point) (k : Fin 3) := range fun i => f (i,k)

theorem stack_inj (fi : Injective f) (j : Fin 3) : Injective fun i => f (i,j) :=
  fun _ _ e => congrArg Prod.fst (fi e)

theorem stack_mem (f : Pos → Point) (i j) : f (i,j) ∈ stack f j := ⟨i,rfl⟩

theorem stack_disjoint (fi : Injective f) {i j : Fin 3} (ne : i ≠ j) (x : Color) :
    f (x,i) ∉ stack f j := by
  rintro ⟨u,hu⟩
  exact ne (congrArg Prod.snd (fi hu.symm))

theorem stack_size (fi : Injective f) (k) : (stack f k).ncard = 5 := by
  rw [stack,ncard_range_of_injective (stack_inj fi k),Nat.card_eq_fintype_card,Fintype.card_fin]

theorem stack_mask (f : Pos → Point) (k : Fin 3) :
    f '' pts (31 <<< (5*k.val)) = stack f k := by
  have eq : pts (31 <<< (5*k.val)) = range (fun i : Color => (i,k)) := by
    have test : ∀ i j : Fin 3, ∀ x : Color,
        (31 <<< (5*i.val) : Nat).testBit (addr (x,j)) = true ↔ i = j := by decide
    ext ⟨x,j⟩
    simp only [pts,mem_ofPred_eq,test]; simp
  rw [eq,← range_comp]; rfl

theorem remove (fi : Injective f) (s : Nat) (x : Pos) (hx : x ∈ pts s) :
    f '' pts (s ^^^ bit (addr x)) = (f '' pts s) \ {f x} := by
  have eq : pts (s ^^^ bit (addr x)) = pts s \ {x} := by
    ext y
    by_cases e : y = x
    · subst y
      change s.testBit (addr x) = true at hx
      simp [pts,bit,Nat.testBit_xor,Nat.one_shiftLeft,hx]
    simp [pts,bit,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,addr_inj.eq_iff,Ne.symm e,e]
  rw [eq,image_sdiff fi,image_singleton]

theorem del_mask (fi : Injective f) (i : Color) (k : Fin 3) :
    f '' pts ((31 <<< (5*k.val)) ^^^ bit (addr (i,k))) = stack f k \ {f (i,k)} := by
  have check : ∀ i : Fin 5, ∀ k : Fin 3,
      (31 <<< (5*k.val) : Nat).testBit (addr (i,k)) = true := by decide
  rw [remove fi _ _ (check i k),stack_mask]

theorem del_y (fi : Injective f) (M : Board) (i : Color) :
    dy (interpretation M f) i ↔ f (i,0) ∈ dels M (stack f 0) := by
  have eq := del_mask fi i 0
  change f '' pts (31 ^^^ bit i.val) = _ at eq
  rw [dy,interpretation,eq]
  exact ⟨fun h => ⟨stack_mem _ _ _,h⟩,And.right⟩

theorem del_z (fi : Injective f) (M : Board) (i : Color) :
    dz (interpretation M f) i ↔ f (i,2) ∈ dels M (stack f 2) := by
  have eq := del_mask fi i 2
  rw [dz,interpretation,Nat.add_comm 10,show (31744 : Nat) = 31 <<< (5*(2:Fin 3).val) by decide]
  change M.Indep (f '' pts ((31 <<< (5*(2:Fin 3).val)) ^^^ bit (addr (i,2)))) ↔ _
  rw [eq]
  exact ⟨fun h => ⟨stack_mem _ _ _,h⟩,And.right⟩

theorem count_stack (fi : Injective f) {k : Fin 3} {S : Set Point} (sub : S ⊆ stack f k)
    {P : Color → Prop} (hp : ∀ i, P i ↔ f (i,k) ∈ S) : tally P = S.ncard := by
  have eq : {i | P i} = (fun i => f (i,k)) ⁻¹' S := Set.ext hp
  rw [tally,eq,ncard_preimage_of_injective_subset_range (stack_inj fi _) sub]

theorem escape (h : Input M) (fi : Injective f) {s : Nat}
    (ind : interpretation M f s) (sub : f '' pts s ⊆ stack f 0)
    (k : Fin 3) (hk : k ≠ 0) (i : Color) :
    interpretation M f (s ||| bit (addr (i,k))) ↔ f (i,k) ∉ M.closure (f '' pts s) := by
  rw [interpretation,union_pts,single,image_union,image_singleton,union_singleton]
  rw [Matroid.Indep.notMem_closure_iff ind (h.ground _ (mem_singleton _))]
  exact and_iff_left (fun hm => stack_disjoint fi hk i (sub hm)) |>.symm

theorem count_out (h : Input M) (fi : Injective f) {s : Nat}
    (ind : interpretation M f s) (sub : f '' pts s ⊆ stack f 0) :
    tally (ob (interpretation M f) s) = (stack f 1 \ M.closure (f '' pts s)).ncard ∧
    tally (oz (interpretation M f) s) = (stack f 2 \ M.closure (f '' pts s)).ncard := by
  constructor
  · apply count_stack fi sdiff_subset
    intro i
    rw [ob,mem_sdiff,and_iff_right (stack_mem _ _ _),Nat.add_comm 5]
    exact escape h fi ind sub 1 (by decide) i
  apply count_stack fi sdiff_subset
  intro i
  rw [oz,mem_sdiff,and_iff_right (stack_mem _ _ _),Nat.add_comm 10]
  exact escape h fi ind sub 2 (by decide) i

noncomputable def profile (M : Board) (f : Pos → Point) (i : Color) :=
  score (f (i,0) ∈ dels M (stack f 0)) (f (i,2) ∈ dels M (stack f 2))
    (f (i,1) ∉ M.closure (stack f 0)) (f (i,2) ∉ M.closure (stack f 0))

theorem normalized (h : Input M) (fi : Injective f)
    (ry : rk M (stack f 0) = 4) (rz : rk M (stack f 2) = 4)
    (le : (dels M (stack f 2)).ncard ≤ (dels M (stack f 0)).ncard)
    (pick : Choice M (stack f 0) (stack f 1) (stack f 2))
    (sort : Antitone (profile M f)) : Conditions (interpretation M f) := by
  let Y := stack f 0
  let Z := stack f 2
  let I := interpretation M f
  have cy : tally (dy I) = (dels M Y).ncard := count_stack fi (fun _ hx => hx.1) (del_y fi M)
  have cz : tally (dz I) = (dels M Z).ncard := count_stack fi (fun _ hx => hx.1) (del_z fi M)
  have many := two_dels h rz (stack_size fi 2)
  have start : dy I 1 := by
    obtain ⟨a,ha,b,hb,ne⟩ := (one_lt_ncard (Set.toFinite _)).mp (show 1 < {i | dy I i}.ncard from
      (many.trans le).trans cy.ge)
    have step (i : Color) (hi : dy I i) (lo : 1 ≤ i) : dy I 1 :=
      (del_y fi M 1).mpr ((compare (sort lo)).1 ((del_y fi M _).mp hi))
    by_cases a1 : 1 ≤ a
    · exact step a ha a1
    exact step b hb ((by decide : ∀ a b : Color, a ≠ b → ¬ 1 ≤ a → 1 ≤ b) a b ne a1)
  have first : dy I 0 := (del_y fi M 0).mpr
    ((compare (sort (by decide : (0 : Color) ≤ 1))).1 ((del_y fi M 1).mp start))
  have eq : f '' pts 30 = Y \ {f (0,0)} := del_mask fi 0 0
  have sub : f '' pts 30 ⊆ Y := eq ▸ sdiff_subset
  have ind : interpretation M f 30 := first
  have card : (f '' pts 30).ncard = 4 := by
    rw [eq,ncard_sdiff_singleton_of_mem (stack_mem _ _ _),stack_size fi]
  have span : M.closure (f '' pts 30) = M.closure Y :=
    same_span sub (by rw [rk_ind ind,card]; exact ry.le)
  have outB (i) : ob I 30 i ↔ f (i,1) ∉ M.closure Y := by
    rw [ob,Nat.add_comm 5,← span]; exact escape h fi ind sub 1 (by decide) i
  have outZ (i) : oz I 30 i ↔ f (i,2) ∉ M.closure Y := by
    rw [oz,Nat.add_comm 10,← span]; exact escape h fi ind sub 2 (by decide) i
  refine ⟨?_,?_,first,start,?_,by rw [cz]; exact many,by rw [cz,cy]; exact le,?_,?_⟩
  · intro hy
    change M.Indep (f '' pts (31 <<< (5*(0:Fin 3).val))) at hy
    rw [stack_mask] at hy
    rw [rk_ind hy,stack_size fi] at ry; contradiction
  · intro hz
    change M.Indep (f '' pts (31 <<< (5*(2:Fin 3).val))) at hz
    rw [stack_mask] at hz
    rw [rk_ind hz,stack_size fi] at rz; contradiction
  · by_cases ex : ∃ i, oz I 30 i
    · exact .inl ex
    right
    have inc : Z ⊆ M.closure Y := by
      rintro _ ⟨i,rfl⟩
      exact Classical.byContradiction fun o => ex ⟨i,(outZ i).mpr o⟩
    rw [(count_out h fi ind sub).1,span]
    exact pick.1 (span_of_inside inc (ry.le.trans rz.ge)).symm
  · intro i hi
    by_cases di : dy I i
    · exact .inl di
    right
    let s := 30 ^^^ bit i.val
    let X := Y \ {f (i,0)}
    have mi := stack_mem f i 0
    have sz : X.ncard = 4 := by
      rw [show X = stack f 0 \ {f (i,0)} from rfl,ncard_sdiff_singleton_of_mem mi,stack_size fi]
    have low : rk M X ≤ 3 := by
      by_contra! big
      exact di ((del_y fi M i).mpr ⟨mi,ind_of_rk (sz.le.trans big)⟩)
    have test : ∀ j : Color, 2 ≤ j → (30:Nat).testBit (addr (j,0)) = true := by decide
    have del : f '' pts s = (f '' pts 30) \ {f (i,0)} := remove fi 30 (i,0) (test i hi)
    have si : interpretation M f s := by rw [interpretation,del]; exact Matroid.Indep.sdiff ind _
    have sub' : f '' pts s ⊆ Y := by rw [del]; exact sdiff_subset.trans sub
    have lt : 3 ≤ rk M (f '' pts s) := by
      rw [rk_ind si,del,ncard_sdiff_singleton_of_mem (mem_image_of_mem f (test i hi)),card]
    have sp : M.closure (f '' pts s) = M.closure X :=
      same_span (by rw [del]; exact sdiff_subset_sdiff_left sub) (low.trans lt)
    obtain ⟨cb,cz'⟩ := count_out h fi si sub'
    rw [sp] at cb cz'
    rw [cb,cz']
    by_cases zo : 2 ≤ (Z \ M.closure X).ncard
    · exact .inr zo
    have q := cut_count Z (M.closure X)
    have sz' : Z.ncard = 5 := stack_size fi _
    refine .inl (pick.2 _ (by rw [rk_cl]; exact low) ?_ (by change 4 ≤ (Z ∩ M.closure X).ncard; omega))
    exact sz.ge.trans (ncard_le_ncard (subset_inter sdiff_subset (h.inside _)))
  · have eqw : weight I = profile M f := by
      funext i
      unfold weight profile
      rw [show dy I i ↔ _ from del_y fi M i,show dz I i ↔ _ from del_z fi M i,outB,outZ]
    rw [eqw]; exact sort

end Rota.Fifteen.Two
