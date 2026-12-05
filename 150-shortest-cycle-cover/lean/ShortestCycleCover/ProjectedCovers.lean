import ShortestCycleCover.Projection

namespace ShortestCycleCover

theorem nsum_indices (xs : List α) (f : α → Nat) :
    nsum (List.finRange xs.length) (fun i => f xs[i])=nsum xs f := by
  unfold nsum List.finRange
  rw [List.map_ofFn]
  conv => rhs; arg 1; arg 2; rw [← List.ofFn_getElem (xs:=xs)]
  rw [List.map_ofFn]; rfl

theorem sum_filter (xs : List α) (p : α → Bool) (f : α → Nat) :
    nsum (xs.filter p) f=nsum xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h,ih]

namespace Graph

abbrev realEdges (G : Graph) (D : G.Mask) := G.edges.filter (fun e => !D e)

/-- Restrict edge IDs to the real edges after contracting the dummy forest. -/
@[reducible] noncomputable def core (G : Graph) (D : G.Mask) : Graph where
  n := G.n
  m := (G.realEdges D).length
  tail i := (G.collapse D).tail (G.realEdges D)[i]
  head i := (G.collapse D).head (G.realEdges D)[i]

noncomputable def realMask (G : Graph) (D f : G.Mask) : (G.core D).Mask := fun i => f (G.realEdges D)[i]

theorem project_real_even (G : Graph) (D f : G.Mask) (hf : G.Even f) :
    (G.core D).Even (G.realMask D f) := by
  apply (G.core D).balanced_even
  intro S
  have crossed := (G.collapse D).even_balanced f (G.project_even D f hf) S
  have eq : (G.core D).crossing (G.realMask D f) S=(G.collapse D).crossing f S := by
    unfold crossing size
    rw [← nsum_bool,← nsum_bool]
    change nsum (List.finRange (G.realEdges D).length)
      (fun i => (f (G.realEdges D)[i] && (G.collapse D).cut S (G.realEdges D)[i]).toNat)=_
    rw [nsum_indices (G.realEdges D) (fun e => (f e && (G.collapse D).cut S e).toNat),sum_filter]
    apply nsum_congr; intro e _
    cases he : D e with
    | false => simp
    | true => simp [cut,G.representative_edge D e he]
  rw [eq]; exact crossed

/-- A restored artificial edge may have zero multiplicity. Coverage is needed
    only on the real edges which survive contraction. -/
structure RealCover (G : Graph) (D : G.Mask) where
  a : G.Mask
  b : G.Mask
  c : G.Mask
  evenA : G.Even a
  evenB : G.Even b
  evenC : G.Even c
  real : ∀ e, D e=false → (a e || b e || c e)=true

noncomputable def RealCover.project {G : Graph} {D : G.Mask} (C : G.RealCover D) : (G.core D).Cover where
  red := G.realMask D C.a
  green := G.realMask D C.b
  blue := G.realMask D C.c
  red_even := G.project_real_even D _ C.evenA
  green_even := G.project_real_even D _ C.evenB
  blue_even := G.project_real_even D _ C.evenC
  covers i := C.real _ (by have h := List.mem_filter.mp (List.getElem_mem (l:=G.realEdges D) (n:=i.val) i.isLt); simpa using h.2)

theorem RealCover.project_length {G : Graph} {D : G.Mask} (C : G.RealCover D) :
    C.project.length=nsum (G.realEdges D) (fun e => (C.a e).toNat+(C.b e).toNat+(C.c e).toNat) :=
  nsum_indices (G.realEdges D) (fun e => (C.a e).toNat+(C.b e).toNat+(C.c e).toNat)

def Cover.real {G : Graph} (C : G.Cover) (D : G.Mask) : G.RealCover D :=
  ⟨C.red,C.green,C.blue,C.red_even,C.green_even,C.blue_even,fun e _ => C.covers e⟩

theorem projection_loss {G : Graph} (C : G.Cover) (D : G.Mask) :
    (C.real D).project.length+nsum (G.edges.filter D) C.multiplicity=C.length := by
  rw [RealCover.project_length,sum_filter,sum_filter,← nsum_add]
  apply nsum_congr; intro e _
  cases he : D e <;> simp [Cover.real,Cover.multiplicity]

theorem coverA_projection_loss {G : Graph} (F D : G.Mask) (ef : G.Even F) (q : G.Flow)
    (full : ∀ e, F e=false → q.support e=true) :
    let A := coverA F ef q full
    (A.real D).project.length+G.size D+G.size (fun e => D e && !F e) ≤ A.length := by
  dsimp only
  let A := coverA F ef q full
  have eq := projection_loss A D
  have h : G.size D+G.size (fun e => D e && !F e) ≤ nsum (G.edges.filter D) A.multiplicity := by
    unfold size; simp only [← nsum_bool,← nsum_add,sum_filter]
    apply nsum_mono; intro e _
    change _ ≤ (if D e then (coverA F ef q full).multiplicity e else 0)
    rw [coverA_multiplicity]; cases D e <;> cases F e <;> cases q.support e <;> decide
  change (A.real D).project.length+G.size D+G.size (fun e => D e && !F e) ≤ A.length
  omega

end Graph
end ShortestCycleCover
