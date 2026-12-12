import ES7.Thresholds

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n i j k : ℕ} (D : Contact β n)

/-- An outgoing cap can end with one further step outside the selection
if the last selected point is rejected. -/
def O : ℕ → ℕ → ℕ → Prop
  | i,j,0 => D.live i j
  | i,j,r+1 => D.live i j ∧ ((r = 0 ∧ red β n j) ∨ ∃ k, O j k r ∧ ¬ D.T i j k)
termination_by _ _ r => r
decreasing_by omega

theorem liveO (i j r : ℕ) (u : D.O i j r) : D.live i j := by
  cases r
  · rwa [O] at u
  rw [O] at u
  exact u.1

theorem baseO (i j : ℕ) (h : D.live i j) : D.O i j 0 := by rwa [O]
theorem redO (i j : ℕ) (g : decide (red β n j) = true) (h : D.live i j) : D.O i j 1 := by
  rw [O]
  exact ⟨h,.inl ⟨rfl,of_decide_eq_true g⟩⟩

theorem growO (i j k r : ℕ) (u : D.O j k r) (g : D.live i j) (t : ¬ D.T i j k) : D.O i j (r+1) := by
  rw [O]
  exact ⟨g,.inr ⟨k,u,t⟩⟩

theorem downO (i j r : ℕ) (u : D.O i j (r+1)) : D.O i j r := by
  induction r generalizing i j with
  | zero => exact D.baseO _ _ (D.liveO _ _ _ u)
  | succ r ih =>
    rw [O] at u
    obtain ⟨g,⟨h,_⟩ | ⟨k,h,t⟩⟩ := u
    · omega
    exact D.growO _ _ _ _ (ih _ _ h) g t

theorem realO (i j r : ℕ) (u : D.O i j r) : D.F.out D.F.Q false r (D.p i) (D.p j) := by
  induction r generalizing i j with
  | zero => exact out.zero
  | succ r ih =>
    rw [O] at u
    obtain ⟨g,⟨rfl,h⟩ | ⟨k,h,t⟩⟩ := u
    · obtain ⟨q,hq,jq,neg⟩ := D.w.no_prepend D.gp D.avoid (D.inR g.2.1 h) (D.inQ g.1) g.2.2
      exact out.next out.zero (D.w.bal.1 hq) jq neg
    have z := D.liveO _ _ _ h
    exact (ih _ _ h).next (D.inQ z.2.1) z.2.2 (D.read false g z t)

theorem limit (i j r s : ℕ) (g : decide (r+s = 4) = true)
    (u : D.I false i j r) (v : D.O i j s) : False := by
  have hh := glue (u.2.widen D.coreQ) (D.realO _ _ _ v) Subset.rfl
    (D.inQ u.1.1) (D.inQ u.1.2.1) u.1.2.2
  rw [of_decide_eq_true g] at hh
  exact no_six_cap D.avoid Subset.rfl hh

theorem capStops (high : 20 ≤ i) (hi : i < n+20) (red' : red β n j)
    (g : D.live i j) (out' : D.F.out D.F.Q false 3 (D.p i) (D.p j)) : False := by
  have im := D.high_mem high hi
  obtain ⟨V,vs,t,tk,vl,vc,span⟩ := D.w.retained (D.sub (mem_high.mp im).1)
  obtain ⟨J,js,jl,jc,ij,jj,first⟩ := (out'.witness Subset.rfl (D.inQ g.1) (D.inQ g.2.1) g.2.2).2
  exact bridge D.gp D.avoid ((mem_high.mp im).2.mono D.WQ)
    (Subset.trans vs (insert_subset (D.inQ g.1) D.w.bal.1)) vl vc span js jl jc ij jj g.2.2 first
    (fun e => disjoint_left.mp D.w.disj tk (e ▸ D.inR g.2.1 red'))

theorem lateO (i j r : ℕ) (u : D.O i j r) (h : right β n j) : j + r ≤ n+24+lastIdx β := by
  induction r generalizing i j with
  | zero => exact D.range (D.liveO _ _ _ u).2.1
  | succ r ih =>
    rw [O] at u
    unfold right at h
    obtain ⟨_,⟨_,bad⟩ | ⟨k,v,_⟩⟩ := u
    · unfold red at bad
      have l := lim (β := β)
      omega
    have lt := D.succ (D.liveO _ _ _ v) (by omega)
    have le := ih _ _ v (show n+19+lastIdx β < k by omega)
    omega

theorem absentO (i j r : ℕ)
    (g : decide (r = 4 ∨ (special β n i ∧ r ≥ 2) ∨
      (20 ≤ i ∧ i < n+20 ∧ red β n j ∧ r = 3) ∨ (right β n j ∧ n+24+lastIdx β < j+r)) = true)
    (u : D.O i j r) : False := by
  have ij := D.liveO _ _ _ u
  rcases of_decide_eq_true g with rfl | ⟨s,h⟩ | ⟨lo,hi,rj,rfl⟩ | ⟨late,gt⟩
  · exact D.limit i j 0 4 rfl (D.baseI _ _ _ ij) u
  · have u' : D.O i j 2 := by
      have dec : ∀ l, D.O i j l → 2 ≤ l → D.O i j 2 := by
        intro l v le
        induction le with
        | refl => exact v
        | step _ ih => exact ih (D.downO _ _ _ v)
      exact dec r u h
    exact D.w.no_start_four D.gp D.avoid (D.specialEnds s)
      ((D.realO _ _ _ u').witness Subset.rfl (D.inQ ij.1) (D.inQ ij.2.1) ij.2.2).1
  · exact D.capStops lo hi rj ij (D.realO _ _ _ u)
  exact gt.not_ge (D.lateO _ _ _ u late)

end ES7.Contact
