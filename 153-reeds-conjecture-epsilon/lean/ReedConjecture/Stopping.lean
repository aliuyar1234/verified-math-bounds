import Init
namespace Reed.Stopping

/-- Natural subtraction implements the two positive parts in (2). -/
def target (h m E : Nat) := (m-E)*(h-m-E)

inductive Removal where | matched | singleton | pair
deriving DecidableEq

def orderAfter (h : Nat) : Removal → Nat
  | .pair => h-2
  | _ => h-1

def matchesAfter (m : Nat) : Removal → Nat
  | .singleton => m
  | _ => m-1

def charge (h m E : Nat) : Removal → Nat
  | .matched => h-m-E
  | .singleton => m-E
  | .pair => h-2*E-1

theorem target_drop (h m E : Nat) (hm : E < m) (hh : m+E < h) (r : Removal) :
    target h m E = target (orderAfter h r) (matchesAfter m r) E + charge h m E r := by
  let a := m-E-1
  let b := h-m-E-1
  have ha : m-E = a+1 := by dsimp [a]; omega
  have hb : h-m-E = b+1 := by dsimp [b]; omega
  cases r
  · simp only [target,orderAfter,matchesAfter,charge]
    rw [show m-1-E = a by dsimp [a]; omega,
        show h-1-(m-1)-E = h-m-E by omega,ha]
    grind
  · simp only [target,orderAfter,matchesAfter,charge]
    rw [show h-1-m-E = b by dsimp [b]; omega,hb]
    grind
  · simp only [target,orderAfter,matchesAfter,charge]
    rw [show m-1-E = a by dsimp [a]; omega,show h-2-(m-1)-E = b by dsimp [b]; omega,
        show h-2*E-1 = a+b+1 by dsimp [a,b]; omega,ha,hb]
    grind

/-- State may be an induced vertex set together with its surviving matching. The step
hypothesis is required only while both factors are positive. -/
theorem induction {S : Type} (order matchingSize edges : S → Nat) (E : Nat)
    (step : ∀ s, E < matchingSize s → matchingSize s+E < order s →
      ∃ (r : Removal) (t : S), order t = orderAfter (order s) r ∧
        matchingSize t = matchesAfter (matchingSize s) r ∧
        edges t + charge (order s) (matchingSize s) E r ≤ edges s)
    (s : S) : target (order s) (matchingSize s) E ≤ edges s := by
  by_cases hm : E < matchingSize s
  · by_cases hh : matchingSize s+E < order s
    · obtain ⟨r,t,ho,hmat,c⟩ := step s hm hh
      have ih := induction order matchingSize edges E step t
      rw [ho,hmat] at ih
      rw [target_drop _ _ _ hm hh r]
      omega
    · simp [target,show order s-matchingSize s-E = 0 by omega]
  · simp [target,show matchingSize s-E = 0 by omega]
termination_by order s
decreasing_by cases r <;> simp only [orderAfter] at ho <;> omega
end Reed.Stopping
