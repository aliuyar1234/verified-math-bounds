import AmbidextrousSofa.RestrictedSupports
import AmbidextrousSofa.OuterIntegral
import AmbidextrousSofa.Dirichlet

namespace AmbidextrousSofa.Outer
open Set MeasureTheory intervalIntegral

noncomputable def steps (v : ℝ → ℝ) : List ℝ → List Edge
  | [] => []
  | [_] => []
  | a::b::xs => ⟨b-a,(v b-v a)/(b-a)⟩ :: steps v (b::xs)

private theorem steps_mem (v : ℝ → ℝ) (ls : List ℝ) (h : ls.Pairwise (· < ·)) {e : Edge} (he : e ∈ steps v ls) :
    ∃ a b : ℝ, a<b ∧ e=⟨b-a,(v b-v a)/(b-a)⟩ := by
  induction ls using List.twoStepInduction with
  | nil => contradiction
  | singleton a => contradiction
  | cons_cons a b xs _ ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · exact ⟨a,b,(List.pairwise_cons.mp h).1 _ (by simp),rfl⟩
    · exact ih b (List.pairwise_cons.mp h).2 ht

private theorem steps_order (v : ℝ → ℝ) (ls : List ℝ) (h : ls.Pairwise (· < ·))
    (conc : ∀ a b c : ℝ, a<b → b<c → (v c-v b)/(c-b) ≤ (v b-v a)/(b-a)) :
    (steps v ls).Pairwise (fun i j => j.switchAt ≤ i.switchAt) := by
  induction ls using List.twoStepInduction with
  | nil => simp [steps]
  | singleton a => simp [steps]
  | cons_cons a b xs _ ih =>
    have ht := ih b (List.pairwise_cons.mp h).2
    rw [steps,List.pairwise_cons]
    refine ⟨?_,ht⟩
    intro e he
    cases xs with
    | nil => contradiction
    | cons c xs =>
      have hab := (List.pairwise_cons.mp h).1 b (by simp)
      have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 c (by simp)
      have hh := conc a b c hab hbc
      rcases List.mem_cons.mp he with rfl | hm
      · exact hh
      · exact ((List.pairwise_cons.mp ht).1 _ hm).trans hh

private theorem steps_energy (v : ℝ → ℝ) (ls : List ℝ) (h : ls.Pairwise (· < ·)) :
    energy (steps v ls)=Ordered.dirichletPath id v ls := by
  induction ls using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b xs _ ih =>
    simp only [steps,energy,Ordered.dirichletPath,id_eq]
    rw [ih b (List.pairwise_cons.mp h).2]
    have hp := sub_pos.mpr ((List.pairwise_cons.mp h).1 b (by simp))
    field_simp

private theorem prefix_dominated (v : ℝ → ℝ) (x M : ℝ) (a : ℝ) (xs : List ℝ)
    (order : (a::xs).Pairwise (· < ·)) (walls : ∀ u ∈ a::xs, v u-u*x ≤ M) :
    v a-a*x+prefixMax x (steps v (a::xs)) ≤ M := by
  induction xs generalizing a with
  | nil => simpa [steps,prefixMax] using walls a (by simp)
  | cons b xs ih =>
    have hb := ih b (List.pairwise_cons.mp order).2 (fun u hu => walls u (List.mem_cons_of_mem _ hu))
    simp only [steps,prefixMax]
    rw [add_max,add_zero,max_le_iff]
    refine ⟨walls a (by simp),?_⟩
    have d := sub_pos.mpr ((List.pairwise_cons.mp order).1 b (by simp))
    have he : (b-a)*((v b-v a)/(b-a)-x)=v b-v a-(b-a)*x := by
      field_simp
    rw [he]
    linarith only [hb]

/-- On the quarter graph, consecutive support secants have the stated order and
range. Integrating their affine walls recovers the full discrete edge energy. -/
theorem physical_quarter_lower (ps : List PoseSupport) (right : Bool) (t : ℝ) (ts : List ℝ)
    (order : ((0:ℝ)::t::ts).Pairwise (· < ·)) :
    let v := support (quarterGraph ps right)
    prefixLoss (1/4) t (v t)+Ordered.dirichletPath id v (t::ts) ≤
      ∫ x in (0:ℝ)..1/4, quarterProfile ps right x := by
  dsimp only
  let v := support (quarterGraph ps right)
  let ls := (0:ℝ)::t::ts
  have hc := quarterGraph_compact ps right
  have hn := quarterGraph_nonempty ps right
  have hxrange (p : Plane) (hp : p ∈ quarterGraph ps right) : p.1 ∈ Icc 0 (1/4:ℝ) := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact hx
  have secants (a b : ℝ) (h : a<b) : (v b-v a)/(b-a) ∈ Icc 0 (1/4:ℝ) := by
    refine ⟨div_nonneg (sub_nonneg.mpr (support_monotone hc hn (fun p hp => (hxrange p hp).1) h.le))
      (sub_nonneg.mpr h.le),(div_le_iff₀ (sub_pos.mpr h)).mpr ?_⟩
    exact support_secant hc hn (fun p hp => (hxrange p hp).2) h.le
  have conc (a b c : ℝ) (ha : a<b) (hb : b<c) : (v c-v b)/(c-b) ≤ (v b-v a)/(b-a) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)]
    have hh := support_three hc hn ha hb
    change (c-b)*v a+(b-a)*v c ≤ (c-a)*v b at hh
    linarith only [hh]
  have hpos (e) (he : e ∈ steps v ls) : 0 ≤ e.slopeStep := by
    obtain ⟨a,b,h,rfl⟩ := steps_mem v ls order he
    exact sub_nonneg.mpr h.le
  have hcut (e) (he : e ∈ steps v ls) : e.switchAt ∈ Icc 0 (1/4:ℝ) := by
    obtain ⟨a,b,h,rfl⟩ := steps_mem v ls order he
    exact secants a b h
  have hd := steps_order v ls order conc
  have he := exact_quarter_integral (u:=v 0) hpos hcut hd
  rw [steps_energy v ls order] at he
  have hi : Continuous (fun x => v 0+prefixMax x (steps v ls)) := by
    have ci (es : List Edge) : Continuous (fun x => prefixMax x es) := by
      induction es with
      | nil => exact continuous_const
      | cons e es ih => unfold prefixMax;fun_prop
    exact continuous_const.add (ci _)
  have hc' : Continuous (quarterProfile ps right) := maximum_cont ps _ (fun p => by fun_prop)
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1/4)
    (hi.intervalIntegrable _ _) (hc'.intervalIntegrable _ _) (by
    intro x hx
    have wall (a : ℝ) : v a-a*x ≤ quarterProfile ps right x := by
      have hh := support_le hc a (mem_image_of_mem (fun u => (u,quarterProfile ps right u)) hx)
      change v a ≤ quarterProfile ps right x+a*x at hh
      linarith
    simpa [ls] using prefix_dominated v x (quarterProfile ps right x) 0 (t::ts) order (fun a _ => wall a))
  have ht := (List.pairwise_cons.mp order).1 t (by simp)
  have nonneg (a : ℝ) (ha : 0≤a) : 0 ≤ v a := by
    obtain ⟨_,⟨x,hx,rfl⟩,hv⟩ := support_attained hc hn a
    change quarterProfile ps right x+a*x=v a at hv
    rw [← hv]
    exact add_nonneg (maximumLoss_nonneg ..) (mul_nonneg ha hx.1)
  have hF := prefix_energy_le (q:=1/4) (by norm_num) ht (nonneg t ht.le) (nonneg 0 le_rfl)
  rw [he] at cmp
  change _ ≤ ∫ x in (0:ℝ)..1/4, quarterProfile ps right x
  change 1/4*v 0+((v t-v 0)^2/(2*(t-0))+Ordered.dirichletPath id v (t::ts))≤_ at cmp
  rw [sub_zero] at cmp
  linarith only [hF,cmp]

end AmbidextrousSofa.Outer
