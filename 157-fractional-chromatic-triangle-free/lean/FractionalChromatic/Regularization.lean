import FractionalChromatic.Graph

namespace FractionalChromatic

private def matching (G : SimpleGraph n) (d : Nat) (u v : Fin n) : Bool :=
  (u == v) && decide (degree G u < d)

private theorem matching_symm (G : SimpleGraph n) (d : Nat) (u v : Fin n) :
    matching G d u v = matching G d v u := by
  by_cases h : u = v
  · subst v; rfl
  · simp [matching, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

def double (G : SimpleGraph n) (d : Nat) : SimpleGraph (n+n) where
  adj := Fin.addCases (fun u => Fin.addCases (G.adj u) (matching G d u))
                      (fun u => Fin.addCases (matching G d u) (G.adj u))
  loopless := by
    intro v
    induction v using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat, G.loopless]
  symm := by
    intro u v
    induction u using Fin.addCases <;> induction v using Fin.addCases <;>
      simp [-Fin.natAdd_eq_addNat, G.symm, matching_symm]

theorem triangleFree_double (G : SimpleGraph n) (d : Nat) (ht : TriangleFree G) :
    TriangleFree (double G d) := by
  intro u v w
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    induction w using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat, double, matching] <;> grind [G.loopless, TriangleFree]

private theorem finRange_add (n : Nat) :
    List.finRange (n+n) = (List.finRange n).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd n) := by
  simp only [List.finRange, List.map_ofFn, Function.comp_def]
  exact List.ofFn_add

private theorem matching_degree (G : SimpleGraph n) (d : Nat) (u : Fin n) :
    (List.finRange n).countP (matching G d u) = if degree G u < d then 1 else 0 := by
  by_cases h : degree G u < d
  · have eqp : matching G d u = (fun v => v == u) := by
      funext v
      simp [matching, h, BEq.comm]
    rw [eqp, ite_eq_left h]
    exact (List.nodup_finRange n).count_of_mem (List.mem_finRange u)
  · simp [matching, h]

theorem degree_double (G : SimpleGraph n) (d : Nat) (x : Fin (n+n)) :
    ∃ u : Fin n, degree (double G d) x = degree G u + (if degree G u < d then 1 else 0) := by
  induction x using Fin.addCases with
  | left v =>
    refine ⟨v, ?_⟩
    unfold degree
    rw [finRange_add]
    simp [-Fin.natAdd_eq_addNat, double, Function.comp_def, matching_degree, degree] <;> rfl
  | right v =>
    refine ⟨v, ?_⟩
    unfold degree
    rw [finRange_add]
    simp [-Fin.natAdd_eq_addNat, double, Function.comp_def, matching_degree, degree, Nat.add_comm] <;> rfl

/-- Retains the exact order of the completion and the induced copy of the input. -/
theorem regular_completion (G : SimpleGraph n) (d : Nat) (ht : TriangleFree G)
    (hd : ∀ v, degree G v ≤ d) :
    ∃ (H : SimpleGraph (2^d*n)) (f : Fin n → Fin (2^d*n)),
      Function.Injective f ∧ (∀ u v, H.adj (f u) (f v) = G.adj u v) ∧
      TriangleFree H ∧ ∀ x, degree H x = d := by
  suffices iter : ∀ t : Nat, ∃ (m : Nat) (H : SimpleGraph m) (f : Fin n → Fin m),
      m = 2^t*n ∧ Function.Injective f ∧ (∀ u v, H.adj (f u) (f v) = G.adj u v) ∧
      TriangleFree H ∧ ∀ x, min t d ≤ degree H x ∧ degree H x ≤ d by
    obtain ⟨m, H, f, rfl, hf, he, ht', hdeg⟩ := iter d
    exact ⟨H, f, hf, he, ht', fun x => by have := hdeg x; omega⟩
  intro t
  induction t with
  | zero => exact ⟨n, G, id, by simp, fun _ _ h => h, fun _ _ => rfl, ht, fun x => ⟨by simp, hd x⟩⟩
  | succ t ih =>
    obtain ⟨m, H, f, hm, hf, he, ht', hdeg⟩ := ih
    refine ⟨m+m, double H d, fun v => (f v).castAdd m, ?_, ?_, ?_, triangleFree_double _ _ ht', ?_⟩
    · simp [hm, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    · intro u v h; apply hf; exact Fin.ext (congrArg (fun x : Fin (m+m) => x.val) h)
    · intro u v; simpa [-Fin.natAdd_eq_addNat, double] using he u v
    · intro x
      obtain ⟨v, e⟩ := degree_double H d x
      have := hdeg v
      rw [e]
      split <;> omega

/-- A natural-weight guarantee on regular graphs transfers along the induced copy. -/
theorem weighted_regular_reduction {d p q : Nat}
    (regular : ∀ {m} (H : SimpleGraph m), TriangleFree H → (∀ v, degree H v = d) →
      ∀ w : Fin m → Nat, ∃ J, J.Nodup ∧ IsIndep H J ∧
        q * weightSum w (List.finRange m) ≤ p * weightSum w J)
    (G : SimpleGraph n) (ht : TriangleFree G) (hd : ∀ v, degree G v ≤ d) (w : Fin n → Nat) :
    ∃ I, I.Nodup ∧ IsIndep G I ∧ q * weightSum w (List.finRange n) ≤ p * weightSum w I := by
  classical
  obtain ⟨H, f, hf, he, ht', hreg⟩ := regular_completion G d ht hd
  let back (x : Fin (2^d*n)) : Option (Fin n) :=
    if h : ∃ v, f v = x then some h.choose else none
  have inv (x) (v) : back x = some v ↔ f v = x := by
    unfold back
    split
    next h =>
      have e := h.choose_spec
      simp only [Option.some.injEq]
      exact ⟨fun h' => h' ▸ e, fun h' => hf (e.trans h'.symm)⟩
    next h => exact ⟨fun e => by contradiction, fun e => (h ⟨v,e⟩).elim⟩
  let w' x := ((back x).map w).getD 0
  have mass (L : List (Fin (2^d*n))) : weightSum w (L.filterMap back) = weightSum w' L := by
    simp only [weightSum_eq_sum]
    induction L with
    | nil => rfl
    | cons x L ih => cases h : back x <;> simp [h, w', ih]
  have nodup (L : List (Fin (2^d*n))) (h : L.Nodup) : (L.filterMap back).Nodup := by
    apply List.Pairwise.filterMap back _ h
    intro x y hxy v hv u hu e
    exact hxy (((inv x v).mp hv).symm.trans (e ▸ (inv y u).mp hu))
  have perm : ((List.finRange _).filterMap back).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (nodup _ (List.nodup_finRange _)) (List.nodup_finRange _)).mpr
    intro x
    simp only [List.mem_finRange, iff_true, List.mem_filterMap, true_and]
    exact ⟨f x, (inv _ _).mpr rfl⟩
  obtain ⟨J, hn, hi, h⟩ := regular H ht' hreg w'
  refine ⟨J.filterMap back, nodup J hn, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨x, hx, ex⟩ := List.mem_filterMap.mp hu
    obtain ⟨y, hy, ey⟩ := List.mem_filterMap.mp hv
    rw [← he, (inv _ _).mp ex, (inv _ _).mp ey]
    exact hi _ hx _ hy
  · have total : weightSum w (List.finRange n) = weightSum w' (List.finRange _) := by
      rw [← mass, weightSum_eq_sum, weightSum_eq_sum]
      exact (perm.map w).sum_nat.symm
    simpa only [total, mass] using h

end FractionalChromatic
