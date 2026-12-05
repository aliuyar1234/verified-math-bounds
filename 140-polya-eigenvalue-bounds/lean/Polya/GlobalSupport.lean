import Polya.ModalSupport

noncomputable section
namespace Polya.GramReplay
open Polya.Bernstein

def rawValue (v : Vector) (x : List ℝ) := evaluate (v.map (fun k : Int => (k:ℝ))) x

theorem raw_combine {v w : Vector} (shape : v.length=w.length) (a b : Int) (x : List ℝ) :
    rawValue (combine v w a b) x = (a:ℝ)*rawValue v x + (b:ℝ)*rawValue w x := by
  induction v generalizing w x with
  | nil => cases w <;> simp_all [rawValue,combine,evaluate]
  | cons hd tl ih =>
    cases w with
    | nil => simp at shape
    | cons h t =>
      cases x with
      | nil => simp [combine,rawValue,evaluate]
      | cons c cs =>
        have step :=  ih (w:=t) (by simpa using shape) cs
        simp only [rawValue,combine,List.zipWith_cons_cons,List.map_cons,evaluate,Int.cast_add,Int.cast_mul] at *
        rw [step]
        ring

private theorem positive_fold (w : ℕ) (x : List ℝ) (terms : List Vector)
    (shape : ∀ v ∈ terms, v.length=w) (pos : ∀ v ∈ terms, 0≤rawValue v x) (v : Vector) (hv : v.length=w) :
    rawValue v x ≤ rawValue (terms.foldl (fun u z => combine u z 1 1) v) x ∧
    (terms.foldl (fun u z => combine u z 1 1) v).length=w := by
  induction terms generalizing v with
  | nil => exact ⟨le_rfl,hv⟩
  | cons h t ih =>
    have hh := shape h (.head _)
    have hpos := pos h (.head _)
    have hlen : (combine v h 1 1).length=w := by simp [combine,hv,hh]
    have hrec := ih (fun z hz => shape z (.tail _ hz)) (fun z hz => pos z (.tail _ hz)) _ hlen
    refine ⟨le_trans ?_ hrec.1,hrec.2⟩
    rw [raw_combine (hv.trans hh.symm)]
    simpa using hpos

def globalStart (m : Model) : Vector :=
  let n := m.globalBasis.rows.length
  (List.range n).map (fun i =>
    (if i == m.globalBasis.mass then (den:Int) else 0)-linkVec m.links n none i)

/-- A change-of-basis relation for physical monomial and modal moments.
Only the entries of length matching the declared basis are used. -/
def Represents (m : Basis) (x : List ℝ) (y : Nat → ℝ) : Prop :=
  ∀ v : Vector, v.length=m.rows.length → modalValue m v y = m.scale * rawValue v x

private theorem member_zip {L : List MatrixForms} {F : List Factors} {v : Vector}
    (h : v ∈ List.zipWith contract L F) : ∃ A ∈ L, ∃ f, v=contract A f := by
  induction L generalizing F with
  | nil => simp at h
  | cons a xs ih =>
    cases F with
    | nil => simp at h
    | cons f fs =>
      simp only [List.zipWith_cons_cons,List.mem_cons] at h
      rcases h with eq|tail
      · exact ⟨a,.head _,f,eq⟩
      · obtain ⟨b,hb,g,eq⟩ := ih tail
        exact ⟨b,.tail _ hb,g,eq⟩

/-- All global rank tests enter with a positive sign. The residual support
then bounds the original global link expression. -/
theorem global_support (m : Model) (fs : List Factors) (x : List ℝ) (y : ℕ → ℝ)
    {M V : ℝ} (box : MomentBox m.globalBasis y M V) (repr : Represents m.globalBasis x y)
    (shapes : ∀ A ∈ m.globalTests, A.length=m.globalBasis.rows.length)
    (psd : ∀ A ∈ m.globalTests, IsPositive A x) :
    m.globalBasis.scale * rawValue (globalStart m) x ≤
      ((global m fs).1:ℝ)*V + ((global m fs).2:ℝ)*M := by
  let terms := List.zipWith contract m.globalTests fs
  have membership (v : Vector) (h : v ∈ terms) :
      ∃ A ∈ m.globalTests, ∃ f, v=contract A f := by
    exact member_zip h
  have sh (v : Vector) (hv : v ∈ terms) : v.length=m.globalBasis.rows.length := by
    obtain ⟨A,hA,f,rfl⟩ := membership v hv
    simpa [contract] using shapes A hA
  have hp (v : Vector) (hv : v ∈ terms) : 0≤rawValue v x := by
    obtain ⟨A,hA,f,rfl⟩ := membership v hv
    exact contracted_gram_nonnegative (psd A hA) f
  have e := positive_fold _ x terms sh hp (globalStart m) (by simp [globalStart])
  have h := mul_le_mul_of_nonneg_left e.1 (Nat.cast_nonneg (m.globalBasis.scale:ℕ) : (0:ℝ)≤_)
  rw [← repr _ e.2] at h
  exact h.trans (modal_support _ box)

end Polya.GramReplay

