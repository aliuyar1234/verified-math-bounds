import RingLoading.Instance

/-! Each quotient step lifts between two sheets. A half demand allows one initial sheet to reach either final sheet, giving the endpoint correction. -/

namespace RingLoading

private noncomputable def lower (u v : ℝ) :=
  if u+v = 1 then (if u ≤ 1/2 then u else u-1/2) else u

private noncomputable def upper (u v : ℝ) :=
  if u+v = 1 then 1/2-lower u v else v

private noncomputable def height : Bool → ℝ
  | false => 0
  | true => 1/2

private def rel (u v w : ℝ) (a b : Bool) : Prop :=
  w+height b-height a = -u ∨ w+height b-height a = v

private theorem local_perm {u v w : ℝ} (hw : w = -lower u v ∨ w = upper u v) :
    (rel u v w false false ∧ rel u v w true true) ∨
    (rel u v w false true ∧ rel u v w true false) := by
  by_cases full : u+v=1
  · by_cases lo : u ≤ 1/2 <;> rcases hw with rfl | rfl <;>
      simp only [upper,lower,full,lo,ite_true,ite_false,rel,height] <;>
      first | left; constructor <;> (first | left; linarith | right; linarith)
            | right; constructor <;> (first | left; linarith | right; linarith)
  · left
    rcases hw with rfl | rfl <;> simp [rel,height,upper,lower,full]

private theorem local_extra {u v w : ℝ} (half : u+v=1/2)
    (hw : w = -lower u v ∨ w = upper u v) :
    ∃ a : Bool, ∀ b : Bool, rel u v w a b := by
  have H : u+v ≠ 1 := by linarith
  rcases hw with rfl | rfl
  · use false
    intro b; cases b <;> simp [rel,height,lower,H]; linarith
  · use true
    intro b; cases b <;> simp [rel,height,upper,H]; linarith

private theorem lift {m : ℕ} (u v : Fin m → ℝ) {B : ℝ}
    (hhalf : ∃ i, u i + v i = 1/2)
    (cert : FinBound (fun i => lower (u i) (v i)) (fun i => upper (u i) (v i)) B) :
    FinBound u v (B+1/2) := by
  classical
  obtain ⟨w,hw,H⟩ := cert
  obtain ⟨half,hH⟩ := hhalf
  let R (i : ℕ) := rel (extend u i) (extend v i) (extend w i)
  let Reach (k : ℕ) (a b : Bool) := ∃ s : ℕ → Bool, s 0=a ∧ s k=b ∧
    ∀ i < k, R i (s i) (s (i+1))
  have append {k a b t} (p : Reach k a b) (e : R k b t) : Reach (k+1) a t := by
    obtain ⟨s,h₀,hk,hstep⟩ := p
    refine ⟨fun i => if i ≤ k then s i else t,by simpa using h₀,by simp,?_⟩
    intro i hi
    rcases (show i ≤ k by omega).eq_or_lt with rfl | h
    · simpa [hk] using e
    · simpa [h.le,show i+1 ≤ k by omega] using hstep i h
  have reach (k : ℕ) (hk : k ≤ m) : (∀ b, ∃ a, Reach k a b) ∧
      (half.val < k → ∃ a, ∀ b, Reach k a b) := by
    induction k with
    | zero =>
      exact ⟨fun b => ⟨b,fun _ => b,rfl,rfl,by omega⟩,by omega⟩
    | succ k ih =>
      have lt : k < m := by omega
      obtain ⟨onto,extra⟩ := ih (by omega)
      have perm := local_perm (hw ⟨k,lt⟩)
      have ontoStep (b : Bool) : ∃ c, R k c b := by
        dsimp [R,extend]; simp only [lt,dite_true]
        cases b <;> rcases perm with ⟨p,q⟩ | ⟨p,q⟩ <;>
          first | exact ⟨false,p⟩ | exact ⟨true,q⟩
      constructor
      · intro b
        obtain ⟨c,hc⟩ := ontoStep b
        obtain ⟨a,ha⟩ := onto c
        exact ⟨a,append ha hc⟩
      · intro crossed
        by_cases prev : half.val < k
        · obtain ⟨a,ha⟩ := extra prev
          refine ⟨a,fun b => ?_⟩
          obtain ⟨c,hc⟩ := ontoStep b
          exact append (ha c) hc
        · have eq : k = half.val := by omega
          subst k
          obtain ⟨c,hc⟩ := local_extra hH (hw half)
          obtain ⟨a,ha⟩ := onto c
          exact ⟨a,fun b => append ha (by simpa [R] using hc b)⟩
  obtain ⟨a,ha⟩ := (reach m le_rfl).2 half.isLt
  obtain ⟨s,h₀,hm,steps⟩ := ha (!a)
  let p (k : ℕ) := cutSum w k + height (s k)
  apply (show PathBound m (extend u) (extend v) (B+1/2) → FinBound u v (B+1/2) from
    fun C => by simpa using path_to_fin C)
  refine ⟨p,?_,?_⟩
  · intro i hi
    have e := steps i hi
    simp only [R,rel,extend,hi,dite_true] at e
    simp only [Legal,p,cutSum_succ _ _ hi,extend,hi,dite_true]
    rcases e with e | e
    · left; linarith
    · right; linarith
  · intro k hk
    have G := abs_le.mp (H ⟨k,by omega⟩)
    change -(B) ≤ 2*cutSum w k-cutSum w m ∧ _ at G
    have zero : cutSum w 0 = 0 := by simp [cutSum]
    dsimp only [p]; rw [zero]
    rw [h₀,hm]
    cases a <;> cases hs : s k <;> simp [height] <;>
      apply abs_le.mpr <;> constructor <;> linarith

theorem half_bound {m : ℕ} (u v : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, u i+v i ≤ 1/2 ∨ u i+v i=1) (half : ∃ i, u i+v i=1/2)
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (reg : ∀ i, u i+v i ≤ h ∨ 1/2-h ≤ u i+v i) :
    FinBound u v ((1+h)*(1/2)+1/2) := by
  let U i := lower (u i) (v i)
  let V i := upper (u i) (v i)
  have size (i) : 0 ≤ U i ∧ 0 ≤ V i ∧ U i+V i ≤ 1/2 := by
    have p := hu i; have q := hv i; have d := hd i
    dsimp [U,V,upper,lower]
    split_ifs <;> refine ⟨?_,?_,?_⟩ <;> rcases d with d|d <;> first | contradiction | linarith
  apply lift u v half
  apply scaled_instance (1/2) h (by norm_num) hh hh' U V
    (fun i => (size i).1) (fun i => (size i).2.1) (fun i => (size i).2.2)
  intro i j _
  left
  dsimp [U,V,upper,lower]
  by_cases f : u i+v i=1
  · simp only [f,ite_true]; right; linarith
  · simp only [f,ite_false]
    rcases reg i with d|d
    · left; linarith
    · right; linarith

end RingLoading
