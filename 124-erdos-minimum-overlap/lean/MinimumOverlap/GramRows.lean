import MinimumOverlap.Matrix

namespace MinimumOverlap.Certificate.GramRows

/-- Integer coefficients of a polynomial in ascending degree. -/
def eval (q : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + q * eval q n (fun j => f (j+1))

private theorem unique_digits (q : ℤ) (hq : 0 < q) (n : ℕ) (f : ℕ → ℤ)
    (hb : ∀ j < n, |f j| < q) (he : eval q n f = 0) : ∀ j < n, f j = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [eval] at he
    have hd : q ∣ f 0 := ⟨-eval q n (fun j => f (j+1)), by linarith⟩
    have hz : f 0 = 0 := by
      by_contra h
      have hd' : q ∣ |f 0| := by
        rcases le_or_gt 0 (f 0) with hp | hp
        · simpa [abs_of_nonneg hp] using hd
        · simpa [abs_of_neg hp] using (dvd_neg.mpr hd)
      exact (not_le_of_gt (hb 0 (by omega))) (Int.le_of_dvd (abs_pos.mpr h) hd')
    rw [hz,zero_add,mul_eq_zero] at he
    intro j hj
    cases j with
    | zero => exact hz
    | succ j => exact ih _ (fun k hk => hb (k+1) (by omega)) (he.resolve_left hq.ne') j (by omega)

private theorem eval_sub (q : ℤ) (n : ℕ) (a b : ℕ → ℤ) :
    eval q n (fun j => a j - b j) = eval q n a - eval q n b := by
  induction n generalizing a b with
  | zero => simp [eval]
  | succ n ih => simp only [eval]; rw [ih (fun j => a (j+1)) (fun j => b (j+1))]; ring

private theorem eval_add (q : ℤ) (n : ℕ) (a b : ℕ → ℤ) :
    eval q n (fun j => a j + b j) = eval q n a + eval q n b := by
  induction n generalizing a b with
  | zero => simp [eval]
  | succ n ih => simp only [eval]; rw [ih (fun j => a (j+1)) (fun j => b (j+1))]; ring

private theorem eval_mul (q : ℤ) (n : ℕ) (c : ℤ) (a : ℕ → ℤ) :
    eval q n (fun j => c * a j) = c * eval q n a := by
  induction n generalizing a with
  | zero => simp [eval]
  | succ n ih => simp only [eval]; rw [ih (fun j => a (j+1))]; ring

def limb (w p : ℕ) : ℤ := ((p % 2^w : ℕ) : ℤ) - (2^w : ℕ)/2

def digit (w p j : ℕ) : ℤ := limb w (p / 2^(w*j))

private theorem digit_bound (w p j : ℕ) : |digit w p j| ≤ (2:ℤ)^w := by
  unfold digit limb
  have h := Nat.mod_lt (p / 2^(w*j)) (show 0 < 2 ^ w by positivity)
  have he : (((2:ℕ)^w : ℕ) : ℤ) = (2:ℤ)^w := by simp
  rw [← he,abs_le]
  omega

def widen (w : ℕ) (q : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, p => limb w p + q * widen w q n (p / 2^w)

private theorem widen_spec (w : ℕ) (q : ℤ) (n p : ℕ) :
    widen w q n p = eval q n (digit w p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [widen,eval,ih,digit,Nat.mul_zero,pow_zero,Nat.div_one]
    congr 3
    funext j
    simp [digit, Nat.div_div_eq_div_mul, Nat.mul_add,pow_add,Nat.mul_comm]

structure Config where
  n : ℕ
  wa : ℕ
  wb : ℕ
  we : ℕ
  q : ℤ
  weight : ℤ

structure Row where
  entries : ℕ
  errors : ℕ
  diagonal : ℤ

abbrev Column := ℕ × ℤ

def dot (cols : List Column) (f : Column → ℤ) : ℤ := (cols.map f).sum

private theorem eval_dot (q : ℤ) (n : ℕ) (cols : List Column) (f : Column → ℕ → ℤ) :
    eval q n (fun j => dot cols (fun c => f c j)) = dot cols (fun c => eval q n (f c)) := by
  induction cols with
  | nil =>
    change eval q n (fun _ => 0) = 0
    induction n with | zero => rfl | succ n ih => simpa [eval] using congrArg (q * ·) ih
  | cons c cs ih =>
    simp only [dot, List.map_cons,List.sum_cons] at *
    rw [eval_add q n (f c) (fun j => (cs.map (fun k => f k j)).sum),ih]

private theorem abs_dot (cols : List Column) (f : Column → ℤ) (b : ℤ)
    (h : ∀ c ∈ cols, |f c| ≤ b) : |dot cols f| ≤ (cols.length:ℤ)*b := by
  induction cols with
  | nil => simp [dot]
  | cons c cs ih =>
    simp only [dot,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    have hcs := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    unfold dot at hcs
    exact (abs_add_le ..).trans (by linarith [h c List.mem_cons_self])

private theorem eval_single (q : ℤ) (n i : ℕ) (d : ℤ) (hi : i < n) :
    eval q n (fun j => if i = j then d else 0) = d*q^i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have h : eval q n (fun _ => 0) = 0 := by
        simpa [dot] using eval_dot q n [] (fun _ _ => 0)
      simp [eval,h]
    | succ i => simp only [eval,Nat.succ_ne_zero,ite_false,zero_add,Nat.succ.injEq]; rw [ih i (by omega),pow_succ]; ring

def gram (cfg : Config) (cols : List Column) (i j : ℕ) : ℤ :=
  dot cols (fun c => digit cfg.wb c.1 i * digit cfg.wb c.1 j)

def checkCol (cfg : Config) (c : Column) : Bool :=
  decide (widen cfg.wb cfg.q cfg.n c.1 = c.2)

def checkRow (cfg : Config) (cols : List Column) (i : ℕ) (r : Row) : Bool :=
  decide ((cfg.n+1:ℤ)*2^cfg.we ≤ r.diagonal ∧
    (2:ℤ)^cfg.wa + cfg.weight*(cols.length*((2:ℤ)^cfg.wb)^2) + r.diagonal + 2^cfg.we < cfg.q ∧
    widen cfg.wa cfg.q cfg.n r.entries =
      cfg.weight * dot cols (fun c => digit cfg.wb c.1 i * c.2) + r.diagonal * cfg.q^i +
      widen cfg.we cfg.q cfg.n r.errors)

private theorem row_eq (cfg : Config) (cols : List Column) (i : Fin cfg.n) (r : Row)
    (hw : 0 ≤ cfg.weight) (hc : ∀ c ∈ cols, checkCol cfg c = true)
    (hr : checkRow cfg cols i r = true) (j : Fin cfg.n) :
    digit cfg.wa r.entries j = cfg.weight * gram cfg cols i j +
      (if (i:ℕ) = j then r.diagonal else 0) + digit cfg.we r.errors j := by
  obtain ⟨hd,hb,he⟩ := of_decide_eq_true hr
  have hd0 : 0 ≤ r.diagonal := le_trans (by positivity) hd
  let ds := fun k : ℕ => if (i:ℕ) = k then r.diagonal else 0
  let gap := fun k : ℕ => digit cfg.wa r.entries k -
    (cfg.weight * gram cfg cols i k + ds k + digit cfg.we r.errors k)
  have hzero : eval cfg.q cfg.n gap = 0 := by
    change eval _ _ (fun k => _ - (_ + _ + _)) = 0
    rw [eval_sub,eval_add,eval_add,eval_mul,← widen_spec,← widen_spec]
    unfold gram ds
    rw [eval_single _ _ _ _ i.isLt,eval_dot]
    have hh : dot cols (fun c => eval cfg.q cfg.n (fun j => digit cfg.wb c.1 i * digit cfg.wb c.1 j)) =
        dot cols (fun c => digit cfg.wb c.1 i * c.2) := by
      unfold dot
      congr 1
      apply List.map_congr_left
      intro c h
      rw [eval_mul,← widen_spec,of_decide_eq_true (hc c h)]
    rw [hh,he,sub_self]
  have hg (k : ℕ) : |gram cfg cols i k| ≤ (cols.length:ℤ)*((2:ℤ)^cfg.wb)^2 := by
    apply abs_dot
    intro c _
    rw [abs_mul,pow_two]
    exact mul_le_mul (digit_bound ..) (digit_bound ..) (abs_nonneg _) (by positivity)
  have hq : 0 < cfg.q := lt_of_le_of_lt (by positivity) hb
  have hz := unique_digits cfg.q hq cfg.n gap (fun k _ => by
    have hds : |ds k| ≤ r.diagonal := by simp only [ds]; split <;> simp [abs_of_nonneg hd0,hd0]
    apply lt_of_le_of_lt _ hb
    simp only [gap]
    have hmul := mul_le_mul_of_nonneg_left (hg k) hw
    calc
      _ ≤ |digit cfg.wa r.entries k| + |cfg.weight * gram cfg cols i k + ds k + digit cfg.we r.errors k| := abs_sub ..
      _ ≤ _ := by linarith [abs_add_le (cfg.weight * gram cfg cols i k + ds k) (digit cfg.we r.errors k),
                            abs_add_le (cfg.weight * gram cfg cols i k) (ds k),
                            show |cfg.weight * gram cfg cols i k| = cfg.weight * |gram cfg cols i k| by rw [abs_mul,abs_of_nonneg hw],
                            digit_bound cfg.wa r.entries k,digit_bound cfg.we r.errors k]) hzero j j.isLt
  exact sub_eq_zero.mp hz

def consecutive (f : ℕ → Prop) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, i => f i ∧ consecutive f n (i+1)

theorem consecutive_sound (f : ℕ → Prop) (n i : ℕ) (h : consecutive f n i) :
    ∀ j < n, f (i+j) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j => simpa [Nat.add_assoc,Nat.add_comm 1 j] using ih (i+1) h.2 j (by omega)

/-- The diagonal and one triangle determine the symmetric source matrix. -/
def matrix (cfg : Config) (rows : Fin cfg.n → Row) : Matrix (Fin cfg.n) (Fin cfg.n) ℤ :=
  fun i j => digit cfg.wa (rows (min i j)).entries (max i j)

/-- The row checks establish exact Gram identities at every entry. The signed
error digits and the diagonal reserve imply diagonal dominance of the residual. -/
theorem positive_semidefinite (cfg : Config) (cols : List Column) (rows : Fin cfg.n → Row)
    (hw : 0 ≤ cfg.weight) (hc : cols.all (checkCol cfg) = true)
    (hr : ∀ i : Fin cfg.n, checkRow cfg cols i (rows i) = true) : (toReal (matrix cfg rows)).PosSemidef := by
  let R : Matrix (Fin cfg.n) (Fin cfg.n) ℤ := fun i j =>
    matrix cfg rows i j - cfg.weight * gram cfg cols i j
  have gs (i j : Fin cfg.n) : gram cfg cols i j = gram cfg cols j i := by
    simp only [gram,dot,mul_comm]
  have rs (i j : Fin cfg.n) : R i j = R j i := by
    dsimp [R,matrix]; rw [min_comm,max_comm,gs]
  have re (i j : Fin cfg.n) (h : i ≤ j) : R i j =
      (if (i:ℕ) = j then (rows i).diagonal else 0) + digit cfg.we (rows i).errors j := by
    have H := row_eq cfg cols i (rows i) hw (List.all_eq_true.mp hc) (hr i) j
    dsimp [R,matrix]
    rw [min_eq_left h,max_eq_right (show (i:ℕ) ≤ j from h),H]; ring
  have off (i j : Fin cfg.n) (hne : i ≠ j) : |R i j| ≤ (2:ℤ)^cfg.we := by
    rcases le_total i j with hij | hji
    · rw [re i j hij,ite_eq_right (fun e => hne (Fin.ext e)),zero_add]; exact digit_bound ..
    · rw [rs,re j i hji,ite_eq_right (fun e => hne.symm (Fin.ext e)),zero_add]; exact digit_bound ..
  have rps := rows_posSemidef R ⟨rs,by
    intro i
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (2:ℤ)^cfg.we :=
        Finset.sum_le_sum (fun j hj => off i j (Finset.ne_of_mem_erase hj).symm)
      _ ≤ (cfg.n:ℤ)*2^cfg.we := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_erase_le.trans_eq (Finset.card_fin cfg.n))) (by positivity)
      _ ≤ R i i := by
        rw [re i i le_rfl, ite_eq_left rfl]
        have h := (of_decide_eq_true (hr i)).1
        have he := (abs_le.mp (digit_bound cfg.we (rows i).errors i)).1
        linarith⟩
  let B : Matrix (Fin cfg.n) (Fin cols.length) ℝ := fun i k => (digit cfg.wb cols[k].1 i : ℝ)
  have g : (B * B.conjTranspose).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
  convert rps.add (g.smul (show 0 ≤ (cfg.weight:ℝ) by exact_mod_cast hw)) using 1
  ext i j
  have sum_cols (f : Column → ℤ) : dot cols f = ∑ k : Fin cols.length, f cols[k] := by
    simp [dot,← List.sum_ofFn]
  change _ = (toReal R) i j + (cfg.weight:ℝ) * ((B * B.conjTranspose) i j)
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial]
  simp [toReal,R,B,gram,sum_cols]

end MinimumOverlap.Certificate.GramRows
