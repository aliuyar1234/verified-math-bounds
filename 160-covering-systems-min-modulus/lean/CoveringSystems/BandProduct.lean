import CoveringSystems.BandSchedule

namespace CoveringSystems.BandSieve

private theorem pull {x : Rat} {xs : List Rat} (h : x∈xs) :
    ∃ ys : List Rat, xs.length=ys.length+1 ∧ xs.sum=x+ys.sum ∧ xs.prod=x*ys.prod ∧
      ∀ y∈ys, y∈xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with eq|inside
    · subst a; exact ⟨xs,rfl,rfl,rfl,fun _ hy => List.mem_cons_of_mem _ hy⟩
    · obtain ⟨ys,len,sum,prod,sub⟩ := ih inside
      refine ⟨a::ys,by simp [len],?_,?_,?_⟩
      · simp only [List.sum_cons,sum]; grind only
      · simp only [List.prod_cons,prod]; grind only
      · intro t ht; rcases List.mem_cons.mp ht with eq|ht <;> first | simp [eq] | exact List.mem_cons_of_mem _ (sub t ht)

private theorem sum_ge_len (xs : List Rat) (h : ∀ x∈xs,1≤x) : (xs.length : Rat) ≤ xs.sum := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have H := ih (fun q hq => h q (by simp [hq]))
    have A := h a (by simp); simp only [List.length_cons,List.sum_cons,Rat.natCast_add,Rat.natCast_ofNat]; grind only

private theorem prod_le_one (xs : List Rat) (lo : ∀ x∈xs,0≤x) (hi : ∀ x∈xs,x≤1) : xs.prod≤1 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have H := Rat.mul_le_mul_of_nonneg_left (ih (fun q hq => lo q (by simp [hq])) (fun q hq => hi q (by simp [hq]))) (lo a (by simp))
    have cap := hi a (by simp); simp only [List.prod_cons]; grind only

private theorem prod_nonneg (xs : List Rat) (lo : ∀ x∈xs,0≤x) : 0≤xs.prod := by
  induction xs with
  | nil => decide
  | cons a xs ih => exact Rat.mul_nonneg (lo a (by simp)) (ih (fun q hq => lo q (by simp [hq])))

/-- Smoothing a pair on opposite sides of one preserves its sum and raises
its product. Repeating gives the arithmetic-geometric mean inequality. -/
theorem normalized_product (xs : List Rat) (lo : ∀ x∈xs,0≤x) (sum : xs.sum≤(xs.length : Rat)) :
    xs.prod≤1 := by
  suffices H : ∀ m, ∀ xs : List Rat, xs.length=m → (∀ x∈xs,0≤x) → xs.sum≤(m : Rat) → xs.prod≤1 by
    exact H xs.length xs rfl lo sum
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro xs len pos bound
    by_cases small : ∀ x∈xs,x≤1
    · exact prod_le_one xs pos small
    · have big : ∃ x∈xs, 1<x := by
        apply Classical.byContradiction; intro h
        apply small; intro x hx
        by_cases H : 1<x
        · exact False.elim (h ⟨x,hx,H⟩)
        · grind
      obtain ⟨x,hx,high⟩ := big
      obtain ⟨ys,ly,sy,py,sub⟩ := pull hx
      have leanY : ∃ y∈ys,y≤1 := by
        apply Classical.byContradiction; intro h
        have S := sum_ge_len ys (fun y hy => by
          by_cases le : y≤1
          · exact False.elim (h ⟨y,hy,le⟩)
          · grind)
        have eq := congrArg (fun n : Nat => (n : Rat)) (ly.symm.trans len)
        simp only [Rat.natCast_add,Rat.natCast_ofNat] at eq
        grind only
      obtain ⟨y,hy,low⟩ := leanY
      obtain ⟨zs,lz,sz,pz,subz⟩ := pull hy
      let combined := x+y-1
      have pl : 0≤combined := by have := pos y (sub _ hy); dsimp [combined]; grind only
      have rest (q) (hq : q∈zs) := pos q (sub _ (subz _ hq))
      have sm : (combined::zs).sum ≤ ((combined::zs).length : Rat) := by
        have eq := congrArg (fun n : Nat => (n : Rat)) (show m=zs.length+2 by omega)
        simp only [Rat.natCast_add,Rat.natCast_ofNat] at eq
        simp only [List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,combined]; grind only
      have H := ih (combined::zs).length (by simp; omega) (combined::zs) rfl
        (fun q hq => by rcases List.mem_cons.mp hq with rfl|hq; exact pl; exact rest _ hq) sm
      have gain := Rat.mul_nonneg (show 0≤x-1 by grind only) (show 0≤1-y by grind only)
      have I := Rat.mul_le_mul_of_nonneg_right (show x*y≤combined by dsimp [combined]; grind only) (prod_nonneg zs rest)
      simp only [List.prod_cons] at H; rw [py,pz]; grind only

private theorem sum_scaled (xs : List Rat) (s : Rat) : (xs.map (·*s)).sum=xs.sum*s := by
  induction xs with
  | nil => simp [Rat.zero_mul]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,Rat.add_mul]

private theorem prod_scaled (xs : List Rat) (s : Rat) : (xs.map (·*s)).prod=xs.prod*s^xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,Rat.pow_succ]; grind only

theorem product_by_mean (xs : List Rat) {m : Rat} (hm : 0<m) (pos : ∀ x∈xs,0≤x) (hs : xs.sum≤(xs.length : Rat)*m) :
    xs.prod≤m^xs.length := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr hm)
  have HI := Rat.mul_le_mul_of_nonneg_right hs inv
  have unit := Rat.mul_inv_cancel _ (Rat.ne_of_gt hm)
  have H := normalized_product (xs.map (·*m⁻¹))
    (by intro x hx; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx; exact Rat.mul_nonneg (pos z hz) inv)
    (by rw [sum_scaled,List.length_map]; rw [Rat.mul_assoc,unit,Rat.mul_one] at HI; exact HI)
  rw [prod_scaled] at H
  have power (n : Nat) : m⁻¹^n*m^n=1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Rat.pow_succ m⁻¹,Rat.pow_succ m]
      calc
        _ = (m⁻¹^n*m^n)*(m*m⁻¹) := by grind only
        _ = _ := by rw [ih,unit,Rat.one_mul]
  have F := Rat.mul_le_mul_of_nonneg_right H (Rat.pow_nonneg (n:=xs.length) (Rat.le_of_lt hm))
  rwa [Rat.mul_assoc,power,Rat.mul_one,Rat.one_mul] at F

end CoveringSystems.BandSieve
