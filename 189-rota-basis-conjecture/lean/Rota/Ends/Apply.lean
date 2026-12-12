import Rota.Ends.Transport
import Rota.Ends.Flexible

namespace Rota.Ends
open Set Initial Reduction Matroid Function Fifteen

abbrev FourRows := Row → Col → Point
def groups (a : FourRows) :=
  Split.five (range fun i => a i 0) (range fun i => a i 1)
    {a 0 2,a 1 3} {a 1 2,a 2 3} {a 2 2,a 0 3}

variable {M : Board} {K T : Part} {f : Grid → Point} {u : Nat} {o : Order}

theorem exceptional (h : Window M K T f)
    (g : good (rank (minor M K f)) u o) (s : special (rank (minor M K f)) u o) :
    Safe M K T (plane M K f u 0) (plane M K f u 1) (tips f u) o := by
  have fr := h.frame g.1
  intro D d
  rcases s with ⟨i,a,b⟩|⟨i,x,y,j,k,jk,_,eq,small,big,big'⟩
  · have sub := subset_inter (h.contains g.1.1 a) (h.contains g.1.2.1 b)
    rw [img_edge] at sub
    exact double_loop fr d sub
  have join : pair (tips f u) o i = image f x ∪ image f y := by
    rw [← img_edge,eq,img_union]
  rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact crossing fr d (slice fr d fr.ca fr.at' fr.ra d.ra)
      ((loops fr d).subset.trans inter_subset_right) (h.contains g.1.1 small)
      (h.escapes fr.rb big) (h.escapes fr.ra big') (h.sub y) fr.at' d.ra join
  exact crossing fr d (slice fr d fr.cb fr.bt fr.rb d.rb)
    ((loops fr d).subset.trans inter_subset_left) (h.contains g.1.2.1 small)
    (h.escapes fr.ra big) (h.escapes fr.rb big') (h.sub y) fr.bt d.rb join

theorem flex_pick (h : Window M K T f) (flex : Flexible (rank (minor M K f))) :
    ∃ (u : Nat) (o : Order), valid u ∧
      Contribution M K T (blocks (image f (triple u 0)) (image f (triple u 1)) (tips f u) o) := by
  obtain ⟨u,hu,case'⟩ := flex
  have tv (i) : tips f u i ∈ T := h.into _
  obtain ⟨o,g,safe⟩ : ∃ o, good (rank (minor M K f)) u o ∧
      Safe M K T (plane M K f u 0) (plane M K f u 1) (tips f u) o := by
    rcases case' with ⟨o,g,s⟩|all
    · exact ⟨o,g,exceptional h g s⟩
    obtain ⟨o,safe⟩ := choose_order (h.frame (all 0).1) tv (fun o => h.admissible (all o))
    exact ⟨o,all o,safe⟩
  exact ⟨u,o,hu,contribution (h.frame g.1) tv rfl rfl (h.admissible g) safe⟩

theorem rearrange (f : Grid → Point) (hu : valid u) (o : Order) :
    ∃ a : FourRows, (∀ i, range (a i) = f '' band i) ∧
      groups a = blocks (image f (triple u 0)) (image f (triple u 1)) (tips f u) o := by
  let a : FourRows := fun i j => f (i,indexOf hu o i j)
  have pe (i) : pair (tips f u) o i = {a i 2,a (i+1) 3} := by
    change {f (i,atCol u i (if o.val.testBit i.val then 3 else 2)),
      f (i+1,atCol u (i+1) (if !(o.val.testBit (i+1 : Row).val) then 3 else 2))} =
      ({f (i,atCol u i (outCol o i)),f (i+1,atCol u (i+1) (inCol o (i+1)))} : Part)
    unfold inCol outCol
    cases o.val.testBit (i+1 : Row).val <;> rfl
  refine ⟨a,fun i => ?_,?_⟩
  · rw [band,← range_comp]
    exact (indexOf hu o i).surjective.range_comp (f ∘ Prod.mk i)
  rw [blocks,img_triple,img_triple,pe,pe,pe]; rfl

theorem layout (h : Window M K T f) (rows : ∀ i, (minor M K f).IsBase (band i))
    (diff : Apart (minor M K f)) :
    ∃ a : FourRows, (∀ i, range (a i) = f '' band i) ∧ Contribution M K T (groups a) := by
  obtain ⟨p,hp⟩ := rank_four_schedule rows diff
  let g := f ∘ move p
  have eq : rank ((minor M K f).comap (move p)) = rank (minor M K g) := by
    funext s
    simp only [rank,minor,eRk_comap,image_image]
    rfl
  rw [eq] at hp
  have win : Window M K T g := {h with into := fun i => h.into _}
  obtain ⟨u,o,hu,c⟩ := flex_pick win hp
  obtain ⟨a,rangeA,blocksA⟩ := rearrange g hu o
  refine ⟨a,fun i => ?_,by rw [blocksA]; exact c⟩
  rw [rangeA,show g = f ∘ move p from rfl,Set.image_comp,move_band]

end Rota.Ends
