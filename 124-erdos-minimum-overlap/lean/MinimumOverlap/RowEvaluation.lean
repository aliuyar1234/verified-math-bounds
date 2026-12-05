import MinimumOverlap.CutPacking

namespace MinimumOverlap.Certificate.Forms.CutPacking
open MinimumOverlap.Certificate.Dual

def Stats.zero : Stats := ⟨0,0,true⟩
def Stats.smul (w : ℤ) (s : Stats) : Stats := ⟨w*s.code,w.natAbs*s.budget,s.fits⟩

def Denotes (n : ℕ) (s : Stats) (f : ℕ → ℤ) : Prop := s.fits=true →
  (∀ j : Fin n, (f j).natAbs ≤ s.budget) ∧ s.code=∑ j : Fin n, f j*(Packed.place j:ℤ)

private theorem absCoeff (s : Terms) (a : ℕ) : (s.coeff a).natAbs ≤ s.budget := by
  induction s with
  | nil => simp [Terms.coeff,Terms.budget]
  | cons p ps ih =>
    simp only [Terms.coeff,Terms.budget,List.map_cons,List.sum_cons] at ih ⊢
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (by split <;> simp) ih)

theorem inspect_denotes (n : ℕ) (s : Terms) : Denotes n (inspect n s) s.coeff := by
  intro h; refine ⟨fun _ => absCoeff ..,?_⟩; rw [inspect,Terms.eval_coeff s n _]; simp
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem Denotes.add {n s t f g} (h : Denotes n s f) (k : Denotes n t g) : Denotes n (s.add t) (fun j => f j + g j) := by
  intro ok
  simp only [Stats.add,Bool.and_eq_true] at ok
  obtain ⟨ha,hb⟩ := h ok.1; obtain ⟨ka,kb⟩ := k ok.2
  exact ⟨fun j => (Int.natAbs_add_le ..).trans (Nat.add_le_add (ha j) (ka j)),by simp [Stats.add,hb,kb,add_mul,Finset.sum_add_distrib]⟩

theorem Denotes.smul {n s f} (h : Denotes n s f) (w : ℤ) : Denotes n (s.smul w) (fun j => w*f j) := by
  intro ok; obtain ⟨ha,hb⟩ := h ok
  exact ⟨fun j => by simpa [Stats.smul,Int.natAbs_mul] using Nat.mul_le_mul_left w.natAbs (ha j),
    by simp [Stats.smul,hb,Finset.mul_sum,mul_assoc]⟩

theorem denotes_zero (n : ℕ) : Denotes n Stats.zero (fun _ => 0) := by simp [Denotes,Stats.zero]

def total (rows : List Stats) := rows.foldr Stats.add Stats.zero

theorem denotes_map {α : Type*} (n : ℕ) (xs : List α) (s : α → Stats) (f : α → ℕ → ℤ)
    (h : ∀ i ∈ xs, Denotes n (s i) (f i)) : Denotes n (total (xs.map s)) (fun j => (xs.map (fun x => f x j)).sum) := by
  induction xs with
  | nil => simpa [total] using denotes_zero n
  | cons a xs ih =>
    simpa [total] using (h a List.mem_cons_self).add (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)))

def gridInner (m : Model) (dim i : ℕ) (swap : Bool) : Stats :=
  total ((List.range (m.n+1)).map fun k =>
    (inspect dim (cellForm m.n k (!swap))).smul (m.lag[if swap then m.n+i-k else m.n+k-i]?.getD 0))

def gridCoeff (m : Model) (i : ℕ) (swap : Bool) (j : ℕ) : ℤ :=
  ∑ k : Fin (m.n+1), (m.lag[if swap then m.n+i-k.val else m.n+k.val-i]?.getD 0)*(cellForm m.n k (!swap)).coeff j

theorem grid_inner (m : Model) (dim i : ℕ) (swap : Bool) : Denotes dim (gridInner m dim i swap) (gridCoeff m i swap) := by
  have H := denotes_map dim (List.range (m.n+1)) _ _
    (fun (k : ℕ) _ => (inspect_denotes dim (cellForm m.n k (!swap))).smul (m.lag[if swap then m.n+i-k else m.n+k-i]?.getD 0))
  have eq (g : ℕ → ℤ) : ((List.range (m.n+1)).map g).sum = ∑ k : Fin (m.n+1), g k := by
    rw [← List.sum_toFinset _ List.nodup_range,Fin.sum_univ_eq_sum_range g]
    rw [show (List.range (m.n+1)).toFinset = Finset.range (m.n+1) by ext; simp]
  change Denotes dim (gridInner m dim i swap) (fun j => gridCoeff m i swap j)
  simpa only [gridInner,gridCoeff,eq] using H

def gridOuter (m : Model) (a : ℕ) (swap : Bool) (cached : Bool → ℕ → Stats) : Stats :=
  total ((visit m.n a swap).map fun t => (cached swap t.1).smul t.2)

private theorem visit_in (n a : ℕ) (b : Bool) (t : ℕ × ℤ) (ht : t ∈ visit n a b) : t.1 ≤ n := by
  unfold visit at ht; split at ht
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; exact Nat.le_of_lt_succ i.isLt
  · split at ht <;> simp_all

theorem grid_outer (m : Model) (dim a : ℕ) (swap : Bool) (cached : Bool → ℕ → Stats)
    (hc : ∀ b i, i≤m.n → cached b i=gridInner m dim i b) :
    Denotes dim (gridOuter m a swap cached) (fun j => if swap then entry m.objective j a else entry m.objective a j) := by
  have H := denotes_map dim (visit m.n a swap) (fun t => (cached swap t.1).smul t.2) _
    (fun t ht => by rw [hc _ _ (visit_in _ _ _ _ ht)]; exact (grid_inner m dim t.1 swap).smul t.2)
  change Denotes dim (gridOuter m a swap cached) (fun j => visitDot m.n a swap (fun i => gridCoeff m i swap j)) at H
  have eq (j : ℕ) : visitDot m.n a swap (fun i => gridCoeff m i swap j) =
      (if swap then entry m.objective j a else entry m.objective a j) := by
    rw [visit_sum]; simp only [gridCoeff,Model.objective,entry,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Finset.mul_sum]
    cases swap
    · simp only [Bool.not_false,Bool.false_eq_true,ite_false]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _; ring
    · simp only [Bool.not_true,ite_true]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _; ring
  simpa only [eq] using H

theorem project_denotes (n i : ℕ) (p : Form) :
    Denotes n (projectStats n i (symForm p)) (fun j => entry p i j + entry p j i) := by
  rw [project_stats,← show (project (symForm p) i).coeff = (fun j => entry p i j + entry p j i) by funext j; rw [project_coeff,sym_entry]]
  exact inspect_denotes n (project (symForm p) i)

theorem tree_denotes (t : Tree) (n dim i : ℕ) (ht : t.valid n=true) :
    Denotes dim (t.stats n dim i) (fun j => entry (t.cuts.map (Cut.form n)).flatten i j +
      entry (t.cuts.map (Cut.form n)).flatten j i) := by
  rw [stats_spec,← funext (fun j => terms_coeff t n i j ht)]
  exact inspect_denotes dim (t.terms n i)

end MinimumOverlap.Certificate.Forms.CutPacking
