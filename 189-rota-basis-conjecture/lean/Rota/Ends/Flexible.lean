import Rota.Ends.ScheduleExistence
import Rota.Ends.ScheduleChoice
import Rota.Ends.Reindex

namespace Rota.Ends
open Matroid

/-- Three independent four-element rows, without a shared saturated point
or line, allow the rank-four schedule after rowwise relabelling. -/
theorem rank_four_schedule {N : Matroid Grid} (rows : ∀ i, N.IsBase (band i)) (diff : Apart N) :
    ∃ p : Indexing, Flexible (rank (N.comap (move p))) := by
  obtain ⟨p,hp⟩ := matched rows
  let M := N.comap (move p)
  have hi : ∀ i, M.Indep (band i) := moved_rows (fun i => (rows i).indep) p
  have dar := moved_apart diff p
  obtain ⟨u,hu,o,ok⟩ : Schedule (rank M) := by
    by_contra hn
    exact ScheduleExistence.impossible _ (laws dar hi)
      (show Matched (rank M) ∧ ¬ Schedule (rank M) from ⟨hp,hn⟩)
  let q := indexOf hu o
  have init : good (rank (M.comap (move q))) standard 0 := normalized hu ok
  have flex : Flexible (rank (M.comap (move q))) := by
    by_contra hn
    exact ScheduleChoice.impossible _ (laws (moved_apart dar q) (moved_rows hi q))
      (show good (rank (M.comap (move q))) standard 0 ∧ ¬ Flexible (rank (M.comap (move q))) from
        ⟨init,hn⟩)
  let a : Indexing := fun i => (q i).trans (p i)
  have eq : rank (N.comap (move a)) = rank (M.comap (move q)) := by
    funext s
    simp only [rank,M,eRk_comap,Set.image_image]
    rfl
  exact ⟨a,eq.symm ▸ flex⟩

end Rota.Ends
