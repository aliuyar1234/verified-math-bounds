import FractionalChromatic.Demands
import FractionalChromatic.Deletion

namespace FractionalChromatic
open TwoHop Kernel

def move (G : SimpleGraph n) (d : Nat) (a : Fin n → Rat) (e : Rat) (i : Fin n) :=
  a i * (1+e*neighbors G a i) / (1+e*d)

private theorem div_range {x y : Rat} (hy : 0 < y) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ x/y ∧ x/y ≤ 1 := by
  have E := Rat.div_mul_cancel (a := x) (Rat.ne_of_gt hy)
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := y) _ hy; rw [E, Rat.zero_mul]; exact hx
  · apply Rat.le_of_mul_le_mul_right (c := y) _ hy; rw [E, Rat.one_mul]; exact hxy

theorem move_cube (G : SimpleGraph n) (d : Nat) (reg : ∀ i, degree G i = d)
    {a : Fin n → Rat} (ha : InCube a) {e : Rat} (he : 0 ≤ e) :
    InCube (move G d a e) := by
  intro i
  have bpos := neighbor_nonneg G a (fun i => (ha i).1) i
  have bcap := neighbor_cap G ha i
  rw [reg] at bcap
  have ec := Rat.mul_le_mul_of_nonneg_left bcap he
  have eb := Rat.mul_nonneg he bpos
  have ed := Rat.mul_nonneg he (Rat.natCast_nonneg (a := d))
  have fac : 0 < 1+e*neighbors G a i := by grind
  have nm := Rat.mul_nonneg (ha i).1 (Rat.le_of_lt fac)
  have lim := Rat.mul_le_mul_of_nonneg_right (ha i).2 (Rat.le_of_lt fac)
  exact div_range (by grind) nm (by grind)

theorem move_zero_iff (G : SimpleGraph n) (d : Nat) {a : Fin n → Rat} (ha : InCube a)
    {e : Rat} (he : 0 ≤ e) (i : Fin n) : move G d a e i = 0 ↔ a i = 0 := by
  have eb := Rat.mul_nonneg he (neighbor_nonneg G a (fun i => (ha i).1) i)
  have ed := Rat.mul_nonneg he (Rat.natCast_nonneg (a := d))
  have E := Rat.div_mul_cancel (a := a i*(1+e*neighbors G a i)) (show 1+e*(d : Rat) ≠ 0 by grind)
  unfold move
  constructor
  · intro h; rw [h, Rat.zero_mul] at E
    rcases Rat.mul_eq_zero.mp E.symm with h | h <;> grind
  · intro h; simp [h, Rat.div_def]

private theorem neighbor_move (G : SimpleGraph n) (d : Nat) (a : Fin n → Rat) (e : Rat) (v : Fin n) :
    neighbors G (move G d a e) v = (neighbors G a v +
      e*neighbors G (fun i => a i*neighbors G a i) v)/(1+e*d) := by
  unfold neighbors
  simp only [Rat.div_def]
  rw [Rat.mul_comm _ (1+e*(d : Rat))⁻¹]
  unfold vsum
  rw [← sumL_mul _ e, ← sumL_add, ← sumL_mul]
  apply sumL_congr; intro i _
  cases h : G.adj v i
  · simp [Rat.zero_add]
  · simp only [ite_true, move, Rat.div_def]
    change a i*(1+e*neighbors G a i)*(1+e*d)⁻¹ =
      (1+e*d)⁻¹*(a i+e*(a i*neighbors G a i))
    grind only

private theorem perturb_term (x q b d t e x' : Rat) (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hqd : q ≤ d*x) (hb : 0 ≤ b) (hbd : b ≤ d) (he : 0 ≤ e)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hx' : 0 ≤ x') (rel : x'*(1+e*b) = x+e*q) :
    term x t + e*(slope x t*(q-x*b)) - e^2*d^2 ≤ term x' t := by
  have dd := Rat.le_trans hb hbd
  have ee := Rat.mul_nonneg he he
  have err := Rat.mul_nonneg ee (Rat.mul_nonneg dd dd)
  by_cases endpoint : t = 1
  · subst t; simp [term, slope, Rat.div_def]; grind
  have strict : t < 1 := by grind
  let den₀ := den x t
  let H := term x t
  let B := ((1-t)*b+t*q)/den₀
  have p := den_pos_inside hx ht strict
  have p' := den_pos_inside hx' ht strict
  have hD : B*den₀ = (1-t)*b+t*q := Rat.div_mul_cancel (Rat.ne_of_gt p)
  have hH : H*den₀ = 1-t := Rat.div_mul_cancel (Rat.ne_of_gt p)
  have b₁ := Rat.mul_nonneg (show 0 ≤ 1-t by grind) hb
  have b₂ := Rat.mul_nonneg ht hq
  have b₃ := Rat.mul_le_mul_of_nonneg_left hbd (show 0 ≤ 1-t by grind)
  have b₄ := Rat.mul_le_mul_of_nonneg_left hqd ht
  have bpos : 0 ≤ B := by apply Rat.le_of_mul_le_mul_right (c := den₀) _ p; rw [hD, Rat.zero_mul]; grind
  have bcap : B ≤ d := by
    apply Rat.le_of_mul_le_mul_right (c := den₀) _ p
    rw [hD]; unfold den₀ den; grind
  have range := div_range p (show 0 ≤ 1-t by grind) (show 1-t ≤ den x t by
    have := Rat.mul_nonneg ht hx; unfold den; grind)
  have K := Deletion.ratio_step range.1 range.2 he hb hbd bpos bcap
  have drift : H*(b-B) = slope x t*(q-x*b) := by
    have square : den₀^2 ≠ 0 := by have : den₀ ≠ 0 := Rat.ne_of_gt p; grind
    have hs : slope x t * den₀^2 = -(1-t)*t := Rat.div_mul_cancel square
    have hd : den₀ = 1-t+t*x := rfl
    have nz : den₀ ≠ 0 := Rat.ne_of_gt p
    grind only
  have newEq : term x' t = H*(1+e*b)/(1+e*B) := by
    have eB := Rat.mul_nonneg he bpos
    have eb := Rat.mul_nonneg he hb
    have h₁ : term x' t*den x' t = 1-t := Rat.div_mul_cancel (Rat.ne_of_gt p')
    have h₂ := Rat.div_mul_cancel (a := H*(1+e*b)) (show 1+e*B ≠ 0 by grind)
    have h₃ : den x' t*(1+e*b) = den₀*(1+e*B) := by
      have hd : den₀ = 1-t+t*x := rfl
      unfold den; grind only
    have inv := Rat.mul_inv_cancel den₀ (Rat.ne_of_gt p)
    have inv' := Rat.mul_inv_cancel (den x' t) (Rat.ne_of_gt p')
    have invB := Rat.mul_inv_cancel (1+e*B) (by grind)
    grind only
  rw [newEq, ← drift, ← Rat.mul_assoc e H (b-B)]; exact K

theorem demand_move (G : SimpleGraph n) {N d : Nat} (hN : 0 < N) (reg : ∀ i, degree G i = d)
    {a : Fin n → Rat} (ha : InCube a) {e : Rat} (he : 0 ≤ e) (v : Fin n) :
    demand G N a v + e*demandDrift G N a v - e^2*(d : Rat)^2 ≤ demand G N (move G d a e) v := by
  have hz := move_zero_iff G d ha he v
  by_cases dead : a v = 0
  · have err := Rat.mul_nonneg (Rat.mul_nonneg he he)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := d)) (Rat.natCast_nonneg (a := d)))
    simp [demand, demandDrift, dead, hz.mpr dead]; grind
  have av : 0 < a v := by have := (ha v).1; grind
  have av' : 0 < move G d a e v := by have := (move_cube G d reg ha he v).1; grind
  let b := neighbors G a
  let x := b v/a v
  let q := neighbors G (fun i => a i*b i) v / a v
  let x' := neighbors G (move G d a e) v / move G d a e v
  have bx i : 0 ≤ b i := neighbor_nonneg G a (fun j => (ha j).1) i
  have bd i : b i ≤ (d : Rat) := reg i ▸ neighbor_cap G ha i
  have ex : x*a v = b v := Rat.div_mul_cancel (Rat.ne_of_gt av)
  have eqn : q*a v = neighbors G (fun i => a i*b i) v := Rat.div_mul_cancel (Rat.ne_of_gt av)
  have ex' : x'*move G d a e v = neighbors G (move G d a e) v := Rat.div_mul_cancel (Rat.ne_of_gt av')
  have hx : 0 ≤ x := Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul,ex]; exact bx v) av
  have hq : 0 ≤ q := by
    apply Rat.le_of_mul_le_mul_right (c := a v) _ av
    rw [Rat.zero_mul,eqn]; exact neighbor_nonneg G _ (fun i => Rat.mul_nonneg (ha i).1 (bx i)) v
  have hqd : q ≤ (d : Rat)*x := by
    apply Rat.le_of_mul_le_mul_right (c := a v) _ av
    rw [eqn, Rat.mul_assoc, ex]
    unfold b neighbors vsum; rw [← sumL_mul]
    apply sumL_le; intro i _
    cases G.adj v i <;> simp
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (bd i) (ha i).1)
    grind only
  have hx' : 0 ≤ x' := by
    apply Rat.le_of_mul_le_mul_right (c := move G d a e v) _ av'
    rw [Rat.zero_mul,ex']; exact neighbor_nonneg G _ (fun i => (move_cube G d reg ha he i).1) v
  have denpos : 0 < 1+e*d := by have := Rat.mul_nonneg he (Rat.natCast_nonneg (a := d)); grind
  have rel : x'*(1+e*b v) = x+e*q := by
    have p := Rat.div_mul_cancel (a := a v*(1+e*b v)) (Rat.ne_of_gt denpos)
    change move G d a e v*(1+e*d) = _ at p
    have r := Rat.div_mul_cancel (a := b v+e*neighbors G (fun i => a i*b i) v) (Rat.ne_of_gt denpos)
    rw [← neighbor_move] at r
    have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt av)
    grind only
  let F i := term x (knot N i)
  let S i := slope x (knot N i)
  let H i := term x' (knot N i)
  let c := e*(q-x*b v)
  let err := e^2*(d : Rat)^2
  have each (i : Nat) (hi : i ≤ N) : F i + c*S i - err ≤ H i := by
    have t := knot_range hN hi
    have p := perturb_term x q (b v) d (knot N i) e x' hx hq hqd (bx v) (bd v)
      he t.1 t.2 hx' rel
    unfold F H S c err; grind only
  have summed (j : Nat) (hj : j ≤ N) :
      sumTo F j+c*sumTo S j-(j : Rat)*err ≤ sumTo H j := by
    induction j with
    | zero => simp [sumTo]; grind
    | succ j ih =>
      have p := each _ hj
      have prev := ih (by omega)
      simp only [sumTo, Rat.natCast_add]; grind
  simp only [demand, demandDrift, dead, mt hz.mp dead, ite_false, g, gSlope]
  have nn : (0 : Rat) < N := Rat.natCast_lt_natCast.mpr hN
  change sumTo F N/N + e*((sumTo S N/N)*(q-x*b v)) - err ≤ sumTo H N/N
  apply Rat.le_of_mul_le_mul_right (c := (N : Rat)) _ nn
  have eqF := Rat.div_mul_cancel (a := sumTo F N) (Rat.ne_of_gt nn)
  have eqS := Rat.div_mul_cancel (a := sumTo S N) (Rat.ne_of_gt nn)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt nn)]
  have sum := summed N (Nat.le_refl _)
  have rearr : (sumTo F N/N + e*(sumTo S N/N*(q-x*b v)) - err)*(N : Rat) =
      sumTo F N + c*sumTo S N - (N : Rat)*err := by unfold c; grind only
  rw [rearr]; exact sum

end FractionalChromatic
