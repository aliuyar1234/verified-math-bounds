module

public import Track175.Record
public import Track175.Derivative

@[expose] public section

namespace Track175.Record
open Real Bessel Data
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The three list levels coincide with the association of the signed
terms in the stored witness. -/
def chunks : List (List (List Term)) := [
  [b000Terms, b001Terms, b002Terms, b003Terms, b004Terms, b005Terms, b006Terms, b007Terms, b008Terms, b009Terms],
  [b010Terms, b011Terms, b012Terms, b013Terms, b014Terms, b015Terms, b016Terms, b017Terms, b018Terms, b019Terms],
  [b020Terms, b021Terms, b022Terms, b023Terms, b024Terms, b025Terms, b026Terms, b027Terms, b028Terms, b029Terms],
  [b030Terms, b031Terms, b032Terms, b033Terms, b034Terms, b035Terms, b036Terms, b037Terms, b038Terms, b039Terms],
  [b040Terms, b041Terms, b042Terms, b043Terms, b044Terms, b045Terms, b046Terms, b047Terms, b048Terms, b049Terms],
  [b050Terms, b051Terms, b052Terms, b053Terms, b054Terms, b055Terms, b056Terms, b057Terms, b058Terms, b059Terms],
  [b060Terms, b061Terms, b062Terms, b063Terms, b064Terms, b065Terms, b066Terms, b067Terms, b068Terms, b069Terms],
  [b070Terms, b071Terms, b072Terms, b073Terms, b074Terms, b075Terms, b076Terms, b077Terms, b078Terms, b079Terms],
  [b080Terms, b081Terms, b082Terms, b083Terms, b084Terms, b085Terms, b086Terms, b087Terms, b088Terms, b089Terms],
  [b090Terms, b091Terms, b092Terms, b093Terms, b094Terms, b095Terms, b096Terms, b097Terms, b098Terms, b099Terms],
  [b100Terms, b101Terms, b102Terms, b103Terms, b104Terms, b105Terms, b106Terms, b107Terms, b108Terms, b109Terms],
  [b110Terms, b111Terms, b112Terms, b113Terms, b114Terms, b115Terms, b116Terms, b117Terms, b118Terms, b119Terms],
  [b120Terms, b121Terms, b122Terms, b123Terms, b124Terms, b125Terms, b126Terms, b127Terms, b128Terms, b129Terms],
  [b130Terms, b131Terms, b132Terms, b133Terms, b134Terms, b135Terms, b136Terms]]

def addUp {α β : Type} [Zero β] [Add β] (f : α → β) : List α → β
  | [] => 0
  | x :: xs => f x + addUp f xs

noncomputable section

def valueOf (t : ℝ) (q : Term) : ℝ := q.2 * q.1.eval t

theorem eval_eq (t : ℝ) : (fun qs => eval qs t) = addUp (valueOf t) := by
  funext qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q
    simp only [eval, addUp, valueOf, ih]

theorem sum_value (t : ℝ) : assembled.f t =
    addUp (addUp (addUp (valueOf t))) chunks := by
  rw [← eval_eq]
  rfl

def Atom.bound : Atom → ℝ
  | .scalar _ | .pair _ _ _ => 1
  | .mixed l _ => slopeBound l
  | .square l => slopeBound l^2

theorem atom_abs (a : Atom) (t : ℝ) : |a.eval t| ≤ a.bound := by
  cases a with
  | scalar d => exact abs_sinc_le_one _
  | pair l r s =>
    rw [Atom.eval, Atom.bound, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (j_abs _ _)).trans (j_abs _ _)
  | mixed l r =>
    rw [Atom.eval, Atom.bound, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (j_abs _ _)).trans (Bessel.slope_abs _ _)
  | square l =>
    rw [Atom.eval, Atom.bound, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Bessel.slope_abs _ _) _

def momentOf (p : ℝ) (A : Set Torus) (q : Term) : ℝ :=
  (q.2:ℝ) * ∑' n, weight A n * q.1.eval (radius p n)

def spectralCost (p : ℝ) (A : Set Torus) : ℝ :=
  48250630394 + addUp (addUp (addUp (momentOf p A))) chunks

theorem sum_atom {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) (q : Term) :
    HasSum (fun n => weight A n * valueOf (radius p n) q) (momentOf p A q) := by
  have hs : Summable (fun n => weight A n * q.1.eval (radius p n)) :=
    Summable.of_norm_bounded ((weight_sum hA hd).summable.mul_right q.1.bound) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (atom_abs _ _) (weight_nonneg _ _)
  refine (hs.hasSum.mul_left (q.2:ℝ)).congr_fun ?_
  intro n
  exact mul_left_comm _ _ _

theorem sum_addUp {α : Type} {v : ℝ → α → ℝ} {a : α → ℝ}
    {p : ℝ} {A : Set Torus}
    (h : ∀ q, HasSum (fun n => weight A n * v (radius p n) q) (a q)) (qs : List α) :
    HasSum (fun n => weight A n * addUp (v (radius p n)) qs) (addUp a qs) := by
  induction qs with
  | nil => simp [addUp]
  | cons q qs ih =>
    simp only [addUp, mul_add]
    exact (h q).add ih

theorem witness_sum {A : Set Torus} {p : ℝ} (hA : MeasurableSet A)
    (hd : 0 < density A) (hg : HasGap p A) :
    HasSum (fun n => weight A n * witness (radius p n)) (spectralCost p A) := by
  have h1 := sum_addUp (v := valueOf) (sum_atom hA hd p)
  have h2 := sum_addUp (v := fun t => addUp (valueOf t)) h1
  have ht := sum_addUp (v := fun t => addUp (addUp (valueOf t))) h2 chunks
  have hs := (((weight_sum hA hd).mul_right 48250630394).add
    ((cosine_moment hA hd hg).mul_right 3136164011)).add ht
  simp only [one_mul,zero_mul,add_zero] at hs
  refine hs.congr_fun ?_
  intro n
  rw [witness, sum_value]
  ring

theorem scalar_moment {A : Set Torus} (p : ℝ) (d : ℕ) (c : ℤ) :
    momentOf p A (.scalar d,c) = c * radial p A (d/1000) := by
  simp only [momentOf, Atom.eval, radial]
  congr 1
  apply tsum_congr; intro n
  rw [show (d:ℝ)*radius p n/1000 = radius p n*(d/1000) by ring]

theorem cost_iff : CostBound (10^12) (1241 / 10000) (1234 / 10000) witness ↔
    ∀ p : ℝ, 2 < p → ∀ A : Set Torus, IsCompact A → HasGap p A →
      1234 / 10000 < density A → spectralCost p A ≤ 124100000000 := by
  constructor
  · intro h p hp A hc hg hd
    obtain ⟨a,hs,ha⟩ := h p hp A hc hg hd
    rw [(witness_sum hc.measurableSet (by linarith) hg).unique hs]
    norm_num at ha; exact ha
  · intro h p hp A hc hg hd
    refine ⟨_, witness_sum hc.measurableSet (by linarith) hg, ?_⟩
    norm_num
    exact h p hp A hc hg hd

end
end Track175.Record
