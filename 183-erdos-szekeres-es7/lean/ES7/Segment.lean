import ES7.ContactRules

noncomputable section
namespace ES7
open Finset Frame

/-- A six-cup entirely inside the selection. -/
structure Segment {S : Finset Point} (F : Frame S) (V : Finset ℝ) (q : ℕ → ℝ) : Prop where
  mem : ∀ i, i ≤ 5 → q i ∈ V
  ord : ∀ i j, i < j → j ≤ 5 → q i < q j
  cup : ∀ i j k, i < j → j < k → k ≤ 5 → F.turn true (q i) (q j) (q k)

namespace Segment
variable {S : Finset Point} {F : Frame S} {V : Finset ℝ} {q : ℕ → ℝ}
    (p : Segment F V q) {i j : ℕ}
include p

theorem incoming (ij : i < j) (hj : j ≤ 5) : F.inc V true i (q i) (q j) := by
  induction i generalizing j with
  | zero => exact inc.zero
  | succ i ih =>
    have i5 : i+1 ≤ 5 := by omega
    exact (ih (Nat.lt_succ_self i) i5).next (p.mem _ (by omega)) (p.ord _ _ (by omega) i5)
      (p.cup _ _ _ (by omega) ij hj)

theorem outgoing (ij : i < j) (hj : j ≤ 5) : F.out V true (5-j) (q i) (q j) := by
  generalize he : 5-j = d
  induction d generalizing i j with
  | zero => exact out.zero
  | succ d ih =>
    exact (ih (Nat.lt_succ_self j) (by omega) (by omega)).next (p.mem _ (by omega))
      (p.ord _ _ (by omega) (by omega)) (p.cup _ _ _ ij (by omega) (by omega))

theorem upper (avoid : ¬ HasHeptagon S) (sub : V ⊆ F.Q)
    (ij : i < j) (hj : j ≤ 5) {r : ℕ} (u : F.inc V true r (q i) (q j)) : r < j := by
  have hh := glue u (p.outgoing ij hj) sub (p.mem _ (by omega)) (p.mem _ hj) (p.ord _ _ ij hj)
  by_contra! h
  exact no_seven avoid sub (hh.shrink (by omega))

end Segment

namespace Contact
variable {β : Bool} {n i j k : ℕ} (D : Contact β n)

theorem seg (r : ℕ) (hr : r = 0 ∨ r = lastIdx β) :
    Segment D.F D.core (fun x => D.q (r+x)) := by
  refine ⟨fun i hi => D.qMem (by omega),fun i j ij hj => D.mono _ _ (by omega) (by omega),?_⟩
  intro i j k ij jk hk
  exact D.cups _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem endsSpecial (i : ℕ) (h : 6 ≤ i ∧ (i = 6 ∨ i < lastIdx β)) :
    D.F.Ends true D.R 6 (D.q i) := by
  obtain ⟨x,hx,a,ha,b,hb,d,hd,f,hf,p,q⟩ := D.shared
  have bound := lim (β := β)
  have ir := D.rejected i h.1 (by omega)
  rcases (show i = 6 ∨ (i = 7 ∧ β = true) by
    cases β <;> simp [lastIdx] at h ⊢ <;> omega) with rfl | ⟨rfl,hβ⟩
  · exact p.toEnd (D.sub hx) (D.sub ha) (D.sub hb) (D.sub hd) (D.sub hf) ir
  exact (q hβ).toEnd (D.sub hx) (D.sub ha) (D.sub hb) (D.sub hd) (D.sub hf) ir

abbrev special (β : Bool) (n i : ℕ) : Prop :=
  n+25 ≤ i ∧ (i = n+25 ∨ i < n+19+lastIdx β)

abbrev red (β : Bool) (n i : ℕ) : Prop :=
  i < n+20 ∨ (n+25 ≤ i ∧ i ≤ n+19+lastIdx β)

theorem specialRed (h : special β n i) : red β n i := by
  have lim' := lim (β := β)
  unfold special at h
  unfold red
  omega

theorem specialEnds (h : special β n i) : D.F.Ends true D.R 6 (D.p i) := by
  unfold special at h
  rw [D.tailEq (by omega)]
  exact D.endsSpecial _ (by omega)

theorem specialCap (g : D.live i j) (h : special β n i) : D.I false i j 1 := by
  obtain ⟨x,_,a,_,b,_,d,_,f,hf,p,q⟩ := D.shared
  have g' : D.F.Path6 true x a b d f (D.p i) := by
    unfold special at h
    rcases h.2 with rfl | lt
    · rw [D.tailEq (by omega),show n+25-(n+19) = 6 by omega]
      exact p
    have e : β = true := by cases β <;> simp [lastIdx] at lt ⊢; omega
    have ii : i = n+26 ∨ i = n+25 := by rw [e] at lt; change i < n+19+8 at lt; omega
    rw [D.tailEq (by omega)]
    rcases ii with rfl | rfl
    · rw [show n+26-(n+19) = 7 by omega]
      exact q e
    rw [show n+25-(n+19) = 6 by omega]
    exact p
  exact ⟨g,inc.next inc.zero (D.Wcore hf) g'.lfg (g'.after D.gp D.avoid (D.inQ g.2.1) g.2.2)⟩

end Contact
end ES7
