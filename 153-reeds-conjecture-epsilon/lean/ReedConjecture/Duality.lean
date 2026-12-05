import Init
namespace Reed.Duality
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def avg {I : Type} (ls : List I) (f : I → K) : K :=
  match ls with
  | [] => 0
  | i::is => f i + avg is f

theorem avg_add {I} (ls : List I) (f g : I → K) :
    avg ls (fun i => f i + g i) = avg ls f + avg ls g := by
  induction ls with
  | nil => simp only [avg]; grind
  | cons i ls ih => simp only [avg]; grind

theorem avg_mul {I} (ls : List I) (c : K) (f : I → K) :
    avg ls (fun i => c*f i) = c*avg ls f := by
  induction ls with
  | nil => simp only [avg]; grind
  | cons i ls ih => simp only [avg]; grind

theorem avg_nonneg {I} (ls : List I) (f : I → K) (h : ∀ i ∈ ls, 0 ≤ f i) : 0 ≤ avg ls f := by
  induction ls with
  | nil => simp only [avg]; grind
  | cons i ls ih =>
    have H := ih (fun j hj => h j (.tail _ hj))
    have := h i (.head _)
    simp only [avg]
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem avg_congr {I} (ls : List I) (f g : I → K) (eq : ∀ i ∈ ls, f i = g i) :
    avg ls f = avg ls g := by
  induction ls with
  | nil => rfl
  | cons i ls ih => simp only [avg]; rw [eq i (.head _),ih (fun j hj => eq j (.tail _ hj))]

theorem avg_mono {I} (ls : List I) (f g : I → K) (le : ∀ i ∈ ls, f i ≤ g i) :
    avg ls f ≤ avg ls g := by
  induction ls with
  | nil => simp only [avg]; grind
  | cons i ls ih =>
    have H := ih (fun j hj => le j (.tail _ hj))
    have := le i (.head _)
    simp only [avg]
    grind

theorem exchange {I J} (is : List I) (js : List J) (f : I → J → K) :
    avg is (fun i => avg js (f i)) = avg js (fun j => avg is (fun i => f i j)) := by
  induction is with
  | nil =>
    simp only [avg]
    induction js with
    | nil => rfl
    | cons j js ih => simp only [avg]; grind
  | cons i is ih =>
    simp only [avg]
    rw [avg_add]
    grind

/-- Finite weak duality in the precise orientation of the flag certificates. -/
theorem mixture_bound {I J O : Type}
    (graphs : List I) (rows : List J) (offers : List O)
    (mass : I → K) (dual : J → K) (mixture : O → K)
    (R : J → I → K) (F : O → I → K) (saving threshold : K)
    (prob : ∀ i ∈ graphs, 0 ≤ mass i) (unit : avg graphs mass = 1)
    (nonneg : ∀ j ∈ rows, 0 ≤ dual j) (valid : ∀ j ∈ rows, 0 ≤ avg graphs (fun i => mass i*R j i))
    (convex : ∀ o ∈ offers, 0 ≤ mixture o) (sum1 : avg offers mixture = 1)
    (offered : ∀ o ∈ offers, avg graphs (fun i => mass i*F o i) ≤ saving)
    (columns : ∀ i ∈ graphs, threshold ≤ avg offers (fun o => mixture o*F o i) -
      avg rows (fun j => dual j*R j i)) : threshold ≤ saving := by
  have bilinear {J : Type} (js : List J) (k : J → K) (v : J → I → K) :
      avg graphs (fun i => mass i*avg js (fun j => k j*v j i)) =
        avg js (fun j => k j*avg graphs (fun i => mass i*v j i)) := by
    calc
      _ = avg graphs (fun i => avg js (fun j => k j*(mass i*v j i))) := by
        apply avg_congr
        intro i _
        rw [← avg_mul]
        apply avg_congr
        intros
        grind
      _ = _ := by
        rw [exchange]
        apply avg_congr
        intros
        rw [avg_mul]
  have budget := avg_mono offers _ _ (fun o ho =>
    OrderedRing.mul_le_mul_of_nonneg_left (offered o ho) (convex o ho))
  have b : avg offers (fun o => mixture o*saving) = saving := by
    rw [avg_congr offers _ (fun o => saving*mixture o) (by intros; grind),avg_mul,sum1]
    grind
  rw [b] at budget
  have cost := avg_nonneg rows _ (fun j hj => OrderedRing.mul_nonneg (nonneg j hj) (valid j hj))
  have lower := avg_mono graphs _ _ (fun i hi =>
    OrderedRing.mul_le_mul_of_nonneg_left (show threshold + avg rows (fun j => dual j*R j i) ≤
      avg offers (fun o => mixture o*F o i) by have := columns i hi; grind) (prob i hi))
  have lhs : avg graphs (fun i => mass i*(threshold+avg rows (fun j => dual j*R j i))) =
      threshold+avg rows (fun j => dual j*avg graphs (fun i => mass i*R j i)) := by
    rw [avg_congr graphs _ (fun i => threshold*mass i+mass i*avg rows (fun j => dual j*R j i))
      (by intros; grind),avg_add,avg_mul,unit,bilinear]
    grind
  rw [lhs,bilinear] at lower
  grind
end Reed.Duality
