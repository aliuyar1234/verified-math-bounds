import FractionalChromatic.Sums

namespace FractionalChromatic
namespace TwoHop

def neighbors (G : SimpleGraph n) (a : Fin n → Rat) (v : Fin n) :=
  vsum (fun y => if G.adj v y then a y else 0)

def closed (G : SimpleGraph n) (v z : Fin n) := v == z || G.adj v z
def eraseClosed (G : SimpleGraph n) (a : Fin n → Rat) (z y : Fin n) :=
  if closed G z y then 0 else a y

def common (G : SimpleGraph n) (a : Fin n → Rat) (v z : Fin n) :=
  vsum fun y => if G.adj v y && G.adj z y then a y else 0

def lost (G : SimpleGraph n) (a : Fin n → Rat) (v z : Fin n) :=
  if closed G v z then 0 else common G a v z

theorem closed_comm (G : SimpleGraph n) (v z : Fin n) : closed G v z = closed G z v := by
  simp only [closed, BEq.comm, G.symm]

theorem closed_mass (G : SimpleGraph n) (a : Fin n → Rat) (v : Fin n) :
    vsum (fun z => if closed G v z then a z else 0) = a v + neighbors G a v := by
  rw [← vsum_single v a]
  unfold neighbors vsum
  rw [← sumL_add]
  apply sumL_congr
  intro z _
  by_cases e : z = v
  · subst z; simp [closed, G.loopless]; grind
  · cases h : G.adj v z <;> simp [closed, beq_eq_false_iff_ne.mpr (Ne.symm e), e, h] <;> grind

theorem after_delete (G : SimpleGraph n) (a : Fin n → Rat) (v z : Fin n)
    (h : closed G v z = false) :
    neighbors G (eraseClosed G a z) v + common G a v z = neighbors G a v := by
  unfold neighbors common vsum
  rw [← sumL_add]
  apply sumL_congr
  intro y _
  by_cases yz : y = z
  · subst y
    have e : G.adj v z = false := by simp only [closed, Bool.or_eq_false_iff] at h; exact h.2
    simp [e]; grind
  · cases u : G.adj v y <;> cases b : G.adj z y <;>
      simp [eraseClosed, closed, beq_eq_false_iff_ne.mpr (Ne.symm yz), b] <;> grind

theorem common_diag (G : SimpleGraph n) (a : Fin n → Rat) (v : Fin n) :
    common G a v v = neighbors G a v := by simp [common, neighbors]

theorem common_adj (G : SimpleGraph n) (ht : TriangleFree G) (a : Fin n → Rat)
    (v z : Fin n) (h : G.adj v z = true) : common G a v z = 0 := by
  calc
    _ = sumL (List.finRange n) (fun _ => 0) := by
      apply sumL_congr
      intro y _
      by_cases hy : G.adj z y = true
      · have hv : G.adj v y = false := (G.symm v y).trans (ht v z y h hy)
        simp [hv]
      · simp [hy]
    _ = _ := by simp [sumL_const]

theorem common_total (G : SimpleGraph n) (a : Fin n → Rat) (v : Fin n) :
    vsum (fun z => a z * common G a v z) =
      neighbors G (fun y => a y*neighbors G a y) v := by
  unfold common neighbors vsum
  calc
    _ = sumL (List.finRange n) (fun z => sumL (List.finRange n)
          (fun y => a z * (if G.adj v y && G.adj z y then a y else 0))) := by
      apply sumL_congr
      intro z _; rw [sumL_mul]
    _ = _ := by
      rw [sumL_swap]
      apply sumL_congr
      intro y _
      cases h : G.adj v y
      · simp [sumL_const]
      · simp only [Bool.true_and, ite_true]
        rw [← sumL_mul]
        apply sumL_congr
        intro z _
        rw [G.symm z y]
        cases G.adj y z <;> simp [Rat.mul_comm]

/-- Every length-two walk with a distinct endpoint can be charged outside
    the root's closed neighborhood, including when several walks share an endpoint. -/
theorem lost_total (G : SimpleGraph n) (ht : TriangleFree G) (a : Fin n → Rat) (v : Fin n) :
    vsum (fun z => a z*lost G a v z) + a v*neighbors G a v =
      neighbors G (fun y => a y*neighbors G a y) v := by
  rw [← common_total G a v]
  calc
    _ = vsum (fun z => a z*lost G a v z) +
          vsum (fun z => if z = v then a z*neighbors G a v else 0) := by rw [vsum_single v]
    _ = _ := by
      unfold vsum
      rw [← sumL_add]
      apply sumL_congr
      intro z _
      by_cases e : z = v
      · subst z; simp [lost, closed, common_diag]; grind
      · cases h : G.adj v z <;>
          simp [lost, closed, beq_eq_false_iff_ne.mpr (Ne.symm e), e, h] <;>
          first | rw [common_adj G ht a v z h]; grind | grind

end TwoHop
end FractionalChromatic
