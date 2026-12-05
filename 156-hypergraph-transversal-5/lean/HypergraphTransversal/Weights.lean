import HypergraphTransversal.Counting

namespace HypergraphTransversal

/-- All entries are numerators over 1995. -/
def elementaryWeight (i : Nat) := [0,399,513,627,703,763][i]?.getD 0

/-- All entries are numerators over 129675. -/
def fiveWeight (i : Nat) := [0,25935,33345,39900,44954,48881][i]?.getD 0

/-- All entries are numerators over 675108. -/
def sixWeight (i : Nat) := [0,120555,150024,171456,192888,211128,225808][i]?.getD 0

theorem degree_bound_scale {k D q : Nat} {w W : Nat → Nat} (c : Nat)
    (base : DegreeBound k D q w) (hw : ∀ i, i ≤ D → W i = c*w i) :
    DegreeBound k D (c*q) W := by
  intro n H hu hd
  obtain ⟨T,ht,hc,h⟩ := base H hu hd
  refine ⟨T,ht,hc,?_⟩
  have he : potential H W = c * potential H w := by
    change mass _ (fun x => W (degree H x)) = c * mass _ (fun x => w (degree H x))
    rw [← mass_mul]
    exact mass_congr _ fun v _ => hw _ (hd v)
  rw [he,Nat.mul_assoc]
  exact Nat.mul_le_mul_left c h

theorem elementary_base_scaled
    (base : DegreeBound 5 2 35 (fun i => [0,7,9][i]?.getD 0)) :
    DegreeBound 5 2 1995 elementaryWeight := by
  apply degree_bound_scale 57 base
  intro i hi
  exact (by decide : ∀ j : Fin 3, elementaryWeight j = 57*[0,7,9][j.val]?.getD 0) ⟨i,by omega⟩

theorem five_base_scaled (base : Deg4BaseFive) : DegreeBound 5 4 129675 fiveWeight := by
  apply degree_bound_scale 19 base
  intro i hi
  exact (by decide : ∀ j : Fin 5, fiveWeight j = 19*[0,1365,1755,2100,2366][j.val]?.getD 0)
    ⟨i,by omega⟩

theorem six_base_scaled (base : Deg4BaseSix) : DegreeBound 6 4 675108 sixWeight := by
  apply degree_bound_scale 2679 base
  intro i hi
  exact (by decide : ∀ j : Fin 5, sixWeight j = 2679*[0,45,56,64,72][j.val]?.getD 0)
    ⟨i,by omega⟩

theorem elementary_line (i : Nat) (hi : i ≤ 5) :
    (5*1425)*elementaryWeight i ≤ 1995*(5*369+176*i) :=
  (by decide : ∀ j : Fin 6, (5*1425)*elementaryWeight j ≤ 1995*(5*369+176*j.val)) ⟨i,by omega⟩

theorem five_line (i : Nat) (hi : i ≤ 5) :
    (5*92625)*fiveWeight i ≤ 129675*(5*23373+11542*i) :=
  (by decide : ∀ j : Fin 6, (5*92625)*fiveWeight j ≤ 129675*(5*23373+11542*j.val)) ⟨i,by omega⟩

theorem six_line (i : Nat) (hi : i ≤ 6) :
    (6*1012662)*sixWeight i ≤ 675108*(6*226387+112325*i) :=
  (by decide : ∀ j : Fin 7, (6*1012662)*sixWeight j ≤ 675108*(6*226387+112325*j.val)) ⟨i,by omega⟩

theorem elementary_improves : 109*44 < 17*285 := by decide
theorem five_improves : 6983*6500 < 2453*18525 := by decide
theorem six_improves : 56452*2821 < 946*168777 := by decide

end HypergraphTransversal
