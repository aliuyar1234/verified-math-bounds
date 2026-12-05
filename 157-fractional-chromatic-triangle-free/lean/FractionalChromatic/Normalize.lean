import FractionalChromatic.Potential

namespace FractionalChromatic
open TwoHop Kernel Paths

def support (a : Aux n) := (List.finRange n).filter (fun i => decide (0 < a i))

@[simp] theorem mem_support (a : Aux n) (i : Fin n) : i ∈ support a ↔ 0 < a i := by
  simp [support]

private def largest : List Rat → Rat
  | [] => 0
  | z::l => if z ≤ largest l then largest l else z

private theorem largest_spec (l : List Rat) :
    0 ≤ largest l ∧ (∀ x ∈ l, x ≤ largest l) ∧ (largest l = 0 ∨ largest l ∈ l) := by
  induction l with
  | nil => simp [largest]
  | cons a l ih =>
    obtain ⟨hl, hm, hv⟩ := ih
    simp only [largest]; split
    · refine ⟨hl, ?_, hv.imp_right (List.mem_cons_of_mem _)⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | h <;> grind
    · exact ⟨by grind, fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> grind,
        Or.inr (by simp)⟩

private def peak (a : Aux n) := largest ((List.finRange n).map a)

private theorem peak_spec (a : Aux n) (cube : InCube a) :
    0 ≤ peak a ∧ peak a ≤ 1 ∧ (∀ i, a i ≤ peak a) ∧ (peak a = 0 ∨ ∃ i, a i = peak a) := by
  obtain ⟨hp, h, alt⟩ := largest_spec ((List.finRange n).map a)
  have every (i : Fin n) : a i ≤ peak a := h _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  change peak a = 0 ∨ peak a ∈ _ at alt
  rcases alt with z | hi
  · exact ⟨hp, by rw [z]; decide +kernel, every, Or.inl z⟩
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hi
    exact ⟨hp, e ▸ (cube i).2, every, Or.inr ⟨i,e⟩⟩

def normalized (a : Aux n) : Aux n :=
  if peak a = 0 then a else fun i => a i / peak a

theorem normalized_spec (a : Aux n) (cube : InCube a) :
    InCube (normalized a) ∧ (∀ i, a i ≤ normalized a i) ∧ support (normalized a) = support a ∧
    ((∀ i, normalized a i = 0) ∨ ∃ i, normalized a i = 1) := by
  obtain ⟨hn, hu, hb, alt⟩ := peak_spec a cube
  by_cases z : peak a = 0
  · simp only [normalized, z, ite_true]
    exact ⟨cube, fun _ => Rat.le_refl, True.intro, Or.inl (fun i => by have := hb i; have := (cube i).1; grind)⟩
  have hp : 0 < peak a := by grind
  have E i := Rat.div_mul_cancel (a := a i) z
  have gt (i : Fin n) : 0 < a i/peak a ↔ 0 < a i := by
    constructor
    · intro h; have p := Rat.mul_pos h hp; rwa [E] at p
    · intro h; apply Rat.lt_of_mul_lt_mul_right (c := peak a) _ hn; rwa [E, Rat.zero_mul]
  simp only [normalized, z, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    constructor <;> apply Rat.le_of_mul_le_mul_right (c := peak a) _ hp
    · rw [E, Rat.zero_mul]; exact (cube _).1
    · rw [E, Rat.one_mul]; exact hb i
  · intro i
    apply Rat.le_of_mul_le_mul_right (c := peak a) _ hp
    rw [E]
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hu (cube i).1
  · unfold support; congr 1; funext i; simp only [gt]
  · obtain ⟨i,e⟩ := alt.resolve_left z
    exact Or.inr ⟨i, by have := E i; grind⟩

theorem demand_normalized (G : SimpleGraph n) (N : Nat) (a : Aux n) (cube : InCube a) (v : Fin n) :
    demand G N (normalized a) v = demand G N a v := by
  by_cases zero : peak a = 0
  · simp [normalized, zero]
  obtain ⟨hn, _, _, _⟩ := peak_spec a cube
  have hp : 0 < peak a := by grind
  have point i : normalized a i * peak a = a i := by
    simp only [normalized,zero,ite_false]; exact Rat.div_mul_cancel zero
  have neigh : neighbors G (normalized a) v * peak a = neighbors G a v := by
    unfold neighbors vsum; rw [Rat.mul_comm, ← sumL_mul]
    apply sumL_congr; intro i _; cases G.adj v i <;> simp [Rat.mul_comm, point]
  have ez := point v
  by_cases hv : a v = 0
  · have hy : normalized a v = 0 := by
      rw [hv] at ez; exact (Rat.mul_eq_zero.mp ez).resolve_right zero
    simp [demand, hv, hy]
  · have hy : normalized a v ≠ 0 := fun h => hv (by rw [h, Rat.zero_mul] at ez; exact ez.symm)
    simp only [demand, hv, hy, ite_false]; congr 1
    have e₁ := Rat.div_mul_cancel (a := neighbors G (normalized a) v) hy
    have e₂ := Rat.div_mul_cancel (a := neighbors G a v) hv
    have inv := Rat.mul_inv_cancel _ hv
    grind only

theorem Φ_normalized (G : SimpleGraph n) {N d : Nat} (hN : 0 < N) (hd : 1 ≤ d)
    (w : Fin n → Nat) (a : Aux n) (cube : InCube a) :
    Φ G d N w a ≤ Φ G d N w (normalized a) := by
  obtain ⟨_, inc, _, _⟩ := normalized_spec a cube
  have c := D_nonneg (N := N) (x := (d : Rat)) (r := 1) hN (by decide +kernel)
    (Rat.natCast_le_natCast.mpr hd)
  apply sumL_le; intro i _
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  unfold rootValue; rw [demand_normalized _ _ _ cube]
  have h := Rat.mul_le_mul_of_nonneg_left (pathP_mono G d hd (M_mono (fun j => (cube j).1) inc) i) c
  grind only

def upper (G : SimpleGraph n) (d N : Nat) (w : Fin n → Nat) :=
  total w (fun v => 1+D N d 1 * pathP G d v (fun _ => 1))

theorem Φ_bounded (G : SimpleGraph n) {N d : Nat} (hN : 0 < N) (hd : 1 ≤ d)
    (w : Fin n → Nat) (a : Aux n) (cube : InCube a) :
    Φ G d N w a ≤ upper G d N w := by
  have c := D_nonneg (N := N) (x := (d : Rat)) (r := 1) hN (by decide +kernel)
    (Rat.natCast_le_natCast.mpr hd)
  apply sumL_le; intro i _
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  unfold rootValue
  have h₁ : demand G N a i ≤ 1 := by
    unfold demand; split
    · decide +kernel
    · next ne =>
      have av : 0 < a i := by have := (cube i).1; grind
      apply (bounds hN _).2
      apply Rat.le_of_mul_le_mul_right (c := a i) _ av
      rw [Rat.zero_mul, Rat.div_mul_cancel ne]; exact neighbor_nonneg G a (fun i => (cube i).1) i
  have mono (m : List (Fin n)) : M a m ≤ 1 := by
    have h := M_mono (a := a) (b := fun _ => 1) (fun j => (cube j).1) (fun j => (cube j).2) m
    rwa [M_one] at h
  have h₂ := Rat.mul_le_mul_of_nonneg_left (pathP_mono G d hd mono i) c
  grind only

theorem Φ_zero (G : SimpleGraph n) (d N : Nat) (w : Fin n → Nat)
    {a : Aux n} (zero : ∀ i, a i = 0) : Φ G d N w a = 0 := by
  have qzero (k : Nat) (m : List (Fin n)) (hm : m ≠ []) : Q G d (M a) k m = 0 := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih =>
      cases m with
      | nil => contradiction
      | cons i m => simp [Q, M, zero, ih, vsum, sumL_const, Rat.add_zero, Rat.div_def]
  unfold Φ total rootValue pathP demand vsum
  simp [zero, qzero, sumL_const, Rat.add_zero]

end FractionalChromatic
