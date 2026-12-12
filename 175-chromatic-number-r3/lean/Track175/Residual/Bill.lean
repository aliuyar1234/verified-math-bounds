module

public import Track175.Residual.Charges
public import Track175.Residual.Low

@[expose] public section

namespace Track175.Words

/-- An upper-triangle position. Both incidences count, even on the diagonal. -/
structure Entry where
  i : ℕ
  j : ℕ
  r : ℕ
  s : ℕ
  qs : List Link
  z : ℤ

def Entry.prefixData (c : Entry) := lead c.r c.s c.qs c.z

def Entry.mass (c : Entry) := cost c.r c.s c.qs
def Entry.ok (c : Entry) :=
  decide (c.i < 18 ∧ c.j < 18) && boundedColumn c.mass c.z

def Entry.Valid (c : Entry) := Certified c.r c.s c.qs c.z ∧ c.ok

def wt (i : ℕ) := weights[i]?.getD 1
def errAt (i : ℕ) := errors[i]?.getD 0 * 2^54
def capAt (i : ℕ) := budgets[i]?.getD 0 * S

def incident (w : ℕ → ℤ) (i : ℕ) (c : Entry) : ℤ :=
  (if i = c.i then w c.j else 0) + (if i = c.j then w c.i else 0)

def charge (p : Entry → ℤ) (es : List Entry) : ℤ := (es.map p).sum

def smallFee (k : ℕ) (c : Entry) := incident (fun _ => 1) k c * (c.mass*2^54)
def lateFee (k : ℕ) (c : Entry) := incident wt k c * tailCost c.qs
def packedFee (k : ℕ) (c : Entry) :=
  let w := incident wt k c
  if w = 0 then 0 else w * allowance c.mass c.z

def passes (k : ℕ) (es : List Entry) :=
  let u := capAt k * wt k
  decide (charge (smallFee k) es ≤ errAt k ∧
    charge (lateFee k) es ≤ u ∧ |u| ≤ 2^180 ∧
    charge (fun c => incident wt k c * 2^163) es ≤ 2^185) &&
  budgetPass (charge (packedFee k) es) u

noncomputable section

def Entry.exact (c : Entry) (l : ℕ) := (S:ℝ) * angular c.r c.s l c.qs
def Entry.discrepancy (c : Entry) (l : ℕ) := c.exact l -
  (if l < 1200 then c.prefixData.read l else c.prefixData.base l : ℤ)

def pay (l k : ℕ) (c : Entry) : ℝ :=
  (incident (if l < 1200 then fun _ => 1 else wt) k c:ℝ) * |c.discrepancy l|

theorem wt_pos (k : ℕ) : 0 < wt k := by
  have hw : weights.all (fun w => decide (0 < w)) = true := by decide +kernel
  unfold wt
  cases h : weights[k]? with
  | none => decide
  | some a => exact of_decide_eq_true (List.all_eq_true.mp hw a (List.mem_of_getElem? h))

theorem inc_nonneg (k : ℕ) (c : Entry) : 0 ≤ incident wt k c := by
  unfold incident
  have := wt_pos c.i
  have := wt_pos c.j
  split <;> split <;> omega

theorem Entry.bounded {c : Entry} (h : c.Valid) : boundedColumn c.mass c.z := by
  have he := h.2
  rw [Entry.ok, Bool.and_eq_true] at he
  exact he.2

theorem pay_small {c : Entry} (h : c.Valid) (k : ℕ) {l : ℕ} (hl : l < 1200) :
    pay l k c ≤ (smallFee k c:ℝ) := by
  unfold pay smallFee Entry.discrepancy Entry.exact Entry.prefixData Entry.mass
  rw [ite_eq_left hl, ite_eq_left hl, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  apply mul_le_mul_of_nonneg_left (lead_error h.1 hl (Entry.bounded h))
  unfold incident
  split <;> split <;> norm_num

theorem pay_large {c : Entry} (h : c.Valid) (k : ℕ) {l : ℕ} (hl : N ≤ l) :
    pay l k c ≤ (lateFee k c:ℝ) := by
  have hu : ¬ l < 1200 := by unfold N at hl; omega
  unfold pay lateFee Entry.discrepancy Entry.exact Entry.prefixData
  rw [ite_eq_right hu, ite_eq_right hu, lead_exact, Int.cast_mul]
  exact mul_le_mul_of_nonneg_left (h.1.high (by unfold N at hl; omega))
    (by exact_mod_cast inc_nonneg k c)

theorem pay_middle {c : Entry} (h : c.Valid) (k : ℕ) {l : ℕ} (hl : 1200 ≤ l) (hu : l < N) :
    Majorizes l (packedFee k c) (incident wt k c * 2^163) (pay l k c) := by
  unfold pay Entry.discrepancy Entry.exact Entry.prefixData
  rw [ite_eq_right (not_lt.mpr hl), ite_eq_right (not_lt.mpr hl), lead_exact]
  have he := ((h.1.low hu).allow hu (Entry.bounded h)).mul (inc_nonneg k c)
  simp only [packedFee]
  split
  · rename_i h0
    rw [h0, zero_mul, Int.cast_zero, zero_mul]
    exact Majorizes.zero _
  · exact he

theorem charge_le {es : List Entry} (h : ∀ c ∈ es, c.Valid) {f : Entry → ℤ} {g : Entry → ℝ}
    (hfg : ∀ c, c.Valid → g c ≤ (f c:ℝ)) : (es.map g).sum ≤ (charge f es:ℝ) := by
  induction es with
  | nil => simp [charge]
  | cons c cs ih =>
    rw [List.forall_mem_cons] at h
    simp only [charge,List.map_cons,List.sum_cons,Int.cast_add]
    exact add_le_add (hfg c h.1) (ih h.2)

theorem middle_sum {es : List Entry} (h : ∀ c ∈ es, c.Valid)
    (k : ℕ) {l : ℕ} (hl : 1200 ≤ l) (hu : l < N) :
    Majorizes l (charge (packedFee k) es) (charge (fun c => incident wt k c * 2^163) es)
      (es.map (pay l k)).sum := by
  induction es with
  | nil => exact Majorizes.zero _
  | cons c cs ih =>
    rw [List.forall_mem_cons] at h
    simp only [charge,List.map_cons,List.sum_cons]
    exact (pay_middle h.1 k hl hu).add (ih h.2)

def rowWeight (l : ℕ) : ℕ → ℤ := if l < 1200 then fun _ => 1 else wt
def rowBudget (l : ℕ) : ℕ → ℤ := if l < 1200 then errAt else capAt

theorem paid {es : List Entry} (h : ∀ c ∈ es, c.Valid)
    {k : ℕ} (hp : passes k es) (l : ℕ) :
    (es.map (pay l k)).sum ≤ (rowBudget l k:ℝ) * rowWeight l k := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨ha,hb,hc,hd⟩,he⟩ := hp
  unfold rowBudget rowWeight
  rcases lt_or_ge l 1200 with hl|hl
  · rw [ite_eq_left hl, ite_eq_left hl, Int.cast_one, mul_one]
    exact (charge_le h (f := smallFee k) (fun _ hv => pay_small hv k hl)).trans
      (by exact_mod_cast ha)
  rw [ite_eq_right (not_lt.mpr hl),ite_eq_right (not_lt.mpr hl),← Int.cast_mul]
  rcases lt_or_ge l N with hu|hu
  · exact (middle_sum h k hl hu).budget hu hl hd hc he
  · exact (charge_le h (f := lateFee k) (fun _ hv => pay_large hv k hu)).trans
      (by exact_mod_cast hb)

end
end Track175.Words
