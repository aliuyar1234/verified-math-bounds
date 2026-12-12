import Rota.Residual
import Rota.Initial

/-! Assembly and termination. Each still-unproved mathematical input is
a proposition passed as an argument to the final implication. -/
namespace Rota.Reduction
open Set Matroid Initial

abbrev Board := Matroid (Cell 5)

def Input (M : Board) := M.eRank = 5 ∧ ∀ i, M.Indep (row i)

def Shares (M : Board) (s t : ℕ∞) :=
  ∃ (H : Set Point) (e : Equiv.Perm Color), (M.eRk H = s ∨ M.eRk H = t) ∧
    ∀ i, i < 3 → M.IsBasis (row (e i) ∩ H) H

def Sparse (M : Board) := ¬Shares M 1 4 ∧ ¬Shares M 2 3

def Stage (M : Board) (p : Layout 5) (k : ℕ) :=
  (∀ j, 4 ≤ M.eRk (column p j)) ∧
  ∃ f : Fin k ↪ Fin 5, ∀ i, M.Indep (column p (f i))

/-- All subsets of each column of size less than d are independent. In
a deficient column this says that the unique circuit has size at least d. -/
def Quality (M : Board) (p : Layout 5) (d : ℕ) :=
  ∀ j X, X ⊆ column p j → X.encard < d → M.Indep X

/-- Remaining rank-one and rank-four splitting argument. -/
def EndSplit := ∀ M : Board, Input M → Shares M 1 4 → ∃ p, Solves M p

/-- Complete the three unused entries per row after the initial two bases. -/
def Initialize := ∀ M : Board, Input M → Sparse M →
  ∀ T U, M.IsBase T → Rainbow T → M.IsBase U → Rainbow U → Disjoint T U →
    ∃ p, Stage M p 2

/-- The two-defect step is needed at most twice. -/
def TwoDefects := ∀ M : Board, Input M → Sparse M →
  ∀ k, 2 ≤ k → k ≤ 3 → ∀ p, Stage M p k → ∃ p', Stage M p' (k+1)

/-- Combine the donor selection and the one- or two-move improvements at
each threshold. When a higher threshold already holds one can keep p. -/
def LastColumn := ∀ M : Board, Input M → Sparse M →
  ∀ d, 2 ≤ d → d ≤ 5 → ∀ p, Stage M p 4 → Quality M p d →
    ∃ p', Stage M p' 4 ∧ Quality M p' (d+1)

variable {M : Board}

theorem middle (step : Residual.FiniteCompletion) (h : Input M) (hs : Shares M 2 3) :
    ∃ p, Solves M p := by
  obtain ⟨H,e,hH,hE⟩ := hs
  have bases (i) : M.IsBase (row (e i)) := by
    apply (h.2 _).isBase_of_eRk_ge (Set.toFinite _)
    rw [h.1,(h.2 _).eRk_eq_encard,row_size]; exact le_rfl
  obtain ⟨b,hb,hc⟩ := common_three_of_completion step h.1 _ bases hH hE
  have pos (i j) : b i j = (e i,(b i j).2) := by
    obtain ⟨k,hk⟩ := (hb i).mapsTo (mem_univ j)
    rw [← hk]
  have bij (i) : Function.Bijective (fun j => (b i j).2) := by
    constructor
    · intro j k eq
      exact (hb i).injOn (mem_univ _) (mem_univ _)
        ((pos i j).trans ((congrArg (Prod.mk (e i)) eq).trans (pos i k).symm))
    · intro k
      obtain ⟨j,_,hj⟩ := (hb i).surjOn (show (e i,k) ∈ row (e i) from ⟨k,rfl⟩)
      exact ⟨j,congrArg Prod.snd hj⟩
  let p : Layout 5 := fun i => Equiv.ofBijective _ (bij (e.symm i))
  refine ⟨p,fun j => (hc j).indep.subset ?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨e.symm i,?_⟩
  exact (pos _ j).trans (Prod.ext (e.apply_symm_apply i) rfl)

theorem no_full_hyperplane (h : Input M) (hs : Sparse M) : Unsaturated M := by
  intro H hh sat
  apply hs.1
  refine ⟨H,Equiv.refl _,Or.inr hh,fun i _ => ?_⟩
  have hg : H ⊆ M.E := fun x _ => (h.2 x.1).subset_ground (mem_row_iff.mpr rfl)
  apply (isBasis_iff_indep_encard_eq_of_finite (Set.toFinite _) hg).mpr
  exact ⟨inter_subset_right,(h.2 i).subset inter_subset_left,(sat i).trans hh.symm⟩

theorem small (h : Input M) (p : Layout 5) : Quality M p 2 := by
  intro _ X _ hx
  have le : X.encard ≤ 1 := by
    rw [← (Set.toFinite X).cast_ncard_eq] at hx ⊢
    have hh : X.ncard < 2 := Nat.cast_lt.mp hx
    exact_mod_cast (show X.ncard ≤ 1 by omega)
  rcases encard_le_one_iff_eq.mp le with rfl|⟨x,rfl⟩
  · exact M.empty_indep
  · exact (h.2 x.1).subset (singleton_subset_iff.mpr (mem_row_iff.mpr rfl))

theorem improve (base : Initialize) (two : TwoDefects) (last : LastColumn)
    (h : Input M) (hs : Sparse M) : ∃ p, Solves M p := by
  obtain ⟨T,ht,rt⟩ := first h.1 h.2
  obtain ⟨U,hu,ru,dis⟩ := second h.1 h.2 (no_full_hyperplane h hs) ht rt
  obtain ⟨a,ha⟩ := base M h hs T U ht rt hu ru dis
  obtain ⟨b,hb⟩ := two M h hs 2 (by decide) (by decide) a ha
  obtain ⟨c,hc⟩ := two M h hs 3 (by decide) (by decide) b hb
  obtain ⟨d,hd,qd⟩ := last M h hs 2 (by decide) (by decide) c hc (small h c)
  obtain ⟨e,he,qe⟩ := last M h hs 3 (by decide) (by decide) d hd qd
  obtain ⟨f,hf,qf⟩ := last M h hs 4 (by decide) (by decide) e he qe
  obtain ⟨g,_,qg⟩ := last M h hs 5 (by decide) (by decide) f hf qf
  exact ⟨g,fun j => qg j _ Subset.rfl (by rw [column_size]; decide)⟩

/-- Conditional reduction, with all five missing inputs displayed. -/
theorem rank_five_of_steps (mix : Residual.FiniteCompletion) (ends : EndSplit)
    (base : Initialize) (two : TwoDefects) (last : LastColumn) (α : Type*) : Square 5 α := by
  apply lift_square (by decide)
  intro M hr hw
  have h : Input M := ⟨hr,hw⟩
  by_cases mid : Shares M 2 3
  · exact middle mix h mid
  by_cases ext : Shares M 1 4
  · exact ends M h ext
  exact improve base two last h ⟨ext,mid⟩

end Rota.Reduction
