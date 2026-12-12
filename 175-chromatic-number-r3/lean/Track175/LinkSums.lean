module

public import Track175.OccupiedSeries
public import Track175.ShellData

@[expose] public section

/-! Exact reconstruction of the signed three-point part of the certificate.
All sides are represented in thousandths. -/
noncomputable section
namespace Track175.ScalarBook
open Occupation Rotation Legendre Triangle Words Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 850000

def R (i : ℕ) := (radiusAt i:ℝ) / 1000

def occ (p : ℝ) (A : Set Torus) (l i j : ℕ) := Q p A (R i) (R j) l

theorem angles_ok {r s : ℕ} {qs : List Link} {z : ℤ} (hc : Certified r s qs z) :
    ∀ q ∈ qs, 0 < den r s ∧ |num r s q| ≤ den r s := by
  obtain ⟨ys,h,hz⟩ := hc
  clear hz z
  induction qs generalizing ys with
  | nil => simp
  | cons q qs ih =>
    cases ys with
    | nil => simp [verify] at h
    | cons y ys =>
      rw [verify,Bool.and_eq_true,arcCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      intro c hc
      rcases List.mem_cons.mp hc with he|he
      · subst c; exact ⟨h.1.1.1,h.1.1.2.2⟩
      · exact ih ys h.2 c he

theorem one_triangle {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) (r s : ℕ) (q : Link) (h : 0 < den r s ∧ |num r s q| ≤ den r s) :
    HasSum (fun l => Q p A (r/1000) (s/1000) l * P ((num r s q:ℝ)/den r s) l)
      (routed (T p A) r s q.d) := by
  let t := (num r s q:ℝ)/den r s
  have hp : (0:ℝ) < den r s := by exact_mod_cast h.1
  have ht : |t| ≤ 1 := by
    unfold t
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,← Int.cast_abs]
    exact_mod_cast h.2
  let y := dir t (transv t)
  have hy : ‖y‖ = 1 := dir_unit (transv_sq ht)
  have ha : ⟪axis,y⟫ = t := dir_dot _ _
  have hx : Represents p A r s q.d (triple p A (((r:ℝ)/1000) • axis) (((s:ℝ)/1000) • y)) := by
    refine ⟨_,_,?_,?_,?_,rfl⟩
    · rw [norm_smul,norm_axis,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    · rw [norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    · have he : t * (den r s:ℝ) = num r s q := div_mul_cancel₀ _ hp.ne'
      unfold den num at he
      push_cast at he
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),norm_sub_sq_real,
        real_inner_smul_left,real_inner_smul_right,ha,norm_smul,norm_smul,norm_axis,hy,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      linarith only [he]
  have hu := occupied_series hA hd p ((r:ℝ)/1000) ((s:ℝ)/1000) norm_axis hy
  rw [ha,← hx.routed_eq hA] at hu
  exact hu

theorem cell_triangles {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) (r s : ℕ) (qs : List Link)
    (h : ∀ q ∈ qs, 0 < den r s ∧ |num r s q| ≤ den r s) :
    HasSum (fun l => Words.angular r s l qs * Q p A (r/1000) (s/1000) l)
      (value (T p A) (qs.map fun q => item r s q.d q.w)) := by
  induction qs with
  | nil => simp [Words.angular,value]
  | cons q qs ih =>
    rw [List.map_cons,value]
    have hh := (one_triangle hA hd p r s q (h q (List.mem_cons_self ..))).mul_left (q.w:ℝ)
    refine (hh.add (ih fun c hc => h c (List.mem_cons_of_mem _ hc))).congr_fun fun l => ?_
    rw [Words.angular]
    ring

def linkCharge (G : ℕ → ℕ → ℝ) (l : ℕ) (e : Entry) :=
  Words.angular e.r e.s l e.qs * G e.i e.j

def linkTotal (G : ℕ → ℕ → ℝ) (l : ℕ) := (entries.map (linkCharge G l)).sum

theorem link_series {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    HasSum (fun l => linkTotal (occ p A l) l) (value (T p A) links) := by
  suffices hh : ∀ es : List Entry, (∀ e ∈ es, e ∈ entries) →
      HasSum (fun l => (es.map (linkCharge (occ p A l) l)).sum)
        (value (T p A) (es.flatMap linked)) from hh entries (fun _ h => h)
  intro es
  induction es with
  | nil => intro _; simp [value]
  | cons c cs ih =>
    intro h
    have hc := h c (List.mem_cons_self ..)
    have he := cell_triangles hA hd p c.r c.s c.qs (angles_ok (valid_entries c hc).1)
    have hr := of_decide_eq_true (List.all_eq_true.mp radii_agree c hc)
    rw [List.flatMap_cons,value_append]
    refine (he.add (ih fun a ha => h a (List.mem_cons_of_mem _ ha))).congr_fun fun l => ?_
    simp only [List.map_cons,List.sum_cons,linkCharge,occ,R,hr.1,hr.2]

end Track175.ScalarBook
