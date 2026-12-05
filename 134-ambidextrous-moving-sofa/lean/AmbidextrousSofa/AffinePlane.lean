import AmbidextrousSofa.JointConvex

namespace AmbidextrousSofa.Ordered
open Set

noncomputable def edgeGradient {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) :=
  firstVariation (Sum.elim (fun i => -(n i)) T) (Sum.elim C B) (Sum.elim dc db)
    (((List.finRange (N+1)).map Sum.inl) ++ ((List.finRange (N+1)).map Sum.inr))

theorem edgeGradient_eq {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) :
    D T n (fun i => B i+db i) (fun i => C i+dc i)-D T n B C-D T n db dc =
      edgeGradient T n B C db dc := by
  have he : Sum.elim (fun i => C i+dc i) (fun i => B i+db i)=
      (fun i => Sum.elim C B i+Sum.elim dc db i) := by funext i;cases i <;>rfl
  unfold D edgeGradient
  rw [he,dirichlet_expansion]
  ring

theorem variation_add {α : Type*} (s v d e : α → ℝ) (ls : List α) :
    firstVariation s v (fun i => d i+e i) ls = firstVariation s v d ls+firstVariation s v e ls := by
  induction ls using List.twoStepInduction with
  | nil => simp [firstVariation]
  | singleton a => simp [firstVariation]
  | cons_cons a b xs _ ih =>
    simp only [firstVariation]
    rw [ih b]
    ring

theorem variation_smul {α : Type*} (s v d : α → ℝ) (ls : List α) (h : ℝ) :
    firstVariation s v (fun i => h*d i) ls = h*firstVariation s v d ls := by
  induction ls using List.twoStepInduction with
  | nil => simp [firstVariation]
  | singleton a => simp [firstVariation]
  | cons_cons a b xs _ ih =>
    simp only [firstVariation]
    rw [ih b]
    ring

private theorem sumElim_add {α β : Type*} (a b : α → ℝ) (c d : β → ℝ) :
    Sum.elim (fun i => a i+b i) (fun i => c i+d i)=fun i => Sum.elim a c i+Sum.elim b d i := by
  funext i;cases i <;>rfl

private theorem sumElim_smul {α β : Type*} (a : α → ℝ) (c : β → ℝ) (h : ℝ) :
    Sum.elim (fun i => h*a i) (fun i => h*c i)=fun i => h*Sum.elim a c i := by
  funext i;cases i <;>rfl

private theorem sum_map_linear {α : Type*} (ls : List α) (f g : α → ℝ) :
    (ls.map (fun x => f x+g x)).sum=(ls.map f).sum+(ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];ring

private theorem sum_map_scale {α : Type*} (ls : List α) (f : α → ℝ) (h : ℝ) :
    (ls.map (fun x => h*f x)).sum=h*(ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];ring

abbrev Directions (N : ℕ) := (Fin (N+1) → ℝ) × (Fin (N+1) → ℝ)

noncomputable def slopeMap {N : ℕ} (T n B C : Fin (N+1) → ℝ) (l r : ℝ) (p : Fin (N+2) → ℝ) :
    Directions N →ₗ[ℝ] ℝ where
  toFun d := tangentSlope T n B C d.1 d.2 l r p
  map_add' d e := by
    simp only [tangentSlope,edgeGradient_eq,edgeGradient,Prod.fst_add,Prod.snd_add,Pi.add_def,
      sumElim_add,variation_add]
    have he (w) : segmentDerivative T n B C (fun i => d.1 i+e.1 i) (fun i => d.2 i+e.2 i) l r w =
        segmentDerivative T n B C d.1 d.2 l r w+segmentDerivative T n B C e.1 e.2 l r w := by
      unfold segmentDerivative
      ring
    rw [funext he,sum_map_linear]
    ring
  map_smul' h d := by
    simp only [tangentSlope,edgeGradient_eq,edgeGradient,Prod.smul_fst,Prod.smul_snd,Pi.smul_def,
      smul_eq_mul,sumElim_smul,variation_smul,RingHom.id_apply]
    have he (w) : segmentDerivative T n B C (fun i => h*d.1 i) (fun i => h*d.2 i) l r w =
        h*segmentDerivative T n B C d.1 d.2 l r w := by
      unfold segmentDerivative
      ring
    rw [funext he,sum_map_scale]
    ring

noncomputable def unitDir {N : ℕ} (i : Fin (N+1)) (j : Fin (N+1)) : ℝ := if j=i then 1 else 0
noncomputable def gamma {N : ℕ} (T n B C : Fin (N+1) → ℝ) (l r : ℝ) (p : Fin (N+2) → ℝ) (i : Fin (N+1)) :=
  slopeMap T n B C l r p (unitDir i,0)
noncomputable def eta {N : ℕ} (T n B C : Fin (N+1) → ℝ) (l r : ℝ) (p : Fin (N+2) → ℝ) (i : Fin (N+1)) :=
  slopeMap T n B C l r p (0,unitDir i)

theorem slopeMap_sum {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (l r : ℝ) (p : Fin (N+2) → ℝ) :
    tangentSlope T n B C db dc l r p =
      ∑ i, (gamma T n B C l r p i*db i+eta T n B C l r p i*dc i) := by
  let G := slopeMap T n B C l r p
  have he : (db,dc) = ∑ i, (db i • (unitDir i,0) + dc i • (0,unitDir i) : Directions N) := by
    ext j <;> simp [unitDir,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum]
  change G (db,dc)=_
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,map_smul,map_smul]
  change db i*gamma T n B C l r p i+dc i*eta T n B C l r p i=_
  ring

noncomputable def planeConstant {N : ℕ} (T n B C : Fin (N+1) → ℝ) (l r : ℝ) (p : Fin (N+2) → ℝ) :=
  D T n B C + partitionValue T n B C p -
    ∑ i, (gamma T n B C l r p i*B i+eta T n B C l r p i*C i)

theorem exact_affine_support {N : ℕ} (T n B C b c : Fin (N+1) → ℝ) (ok : ScheduleOK T n)
    {l r : ℝ} (hlr : l<r) {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (opt : partitionValue T n B C p=orderedIntegral T n B C l r) :
    planeConstant T n B C l r p + ∑ i, (gamma T n B C l r p i*b i+eta T n B C l r p i*c i)
      ≤ totalEnergy T n b c l r := by
  have hh := supporting_plane T n B C (fun i => b i-B i) (fun i => c i-C i) ok hlr hp opt
  simp only [add_sub_cancel] at hh
  rw [slopeMap_sum] at hh
  have he (i) : gamma T n B C l r p i*(b i-B i)+eta T n B C l r p i*(c i-C i) =
      (gamma T n B C l r p i*b i+eta T n B C l r p i*c i)-
        (gamma T n B C l r p i*B i+eta T n B C l r p i*C i) := by ring
  simp only [he,Finset.sum_sub_distrib] at hh
  unfold planeConstant
  rw [opt]
  change D T n B C+orderedIntegral T n B C l r+_ ≤ _ at hh
  linarith only [hh]

end AmbidextrousSofa.Ordered
