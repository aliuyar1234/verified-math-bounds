import ES7.Refutations
import ES7.Reduction
import ES7.High
import ES7.Terminal

/-! The precise semantic obligations at the interface between ordered sets
of points and the certificate inputs. -/
namespace ES7

structure Encoding (S : Finset Point) (F : Frame S) : Prop where
  single : ∀ K W e, 3 ≤ (F.high W).card → (F.high W).card < 12 → F.ForbiddenF K W e →
    ∃ v, FInput (F.high W).card v
  double : ∀ K W a b z, 1 ≤ (F.high W).card → (F.high W).card < 10 → F.ForbiddenJ K W a b z →
    ∃ v, JInput (F.high W).card v

theorem convex_seven_of_encoding
    (encode : ∀ (S : Finset Point), GeneralPosition S → ¬ HasHeptagon S →
      ∀ F : Frame S, Encoding S F)
    (S : Finset (ℝ × ℝ)) (size : 72 ≤ S.card) (gp : GeneralPosition S) :
    HasHeptagon S := by
  by_contra no
  obtain ⟨F⟩ := makeFrame gp (Finset.card_pos.mp (by omega))
  have enc := encode S gp no F
  have term := terminal_bound F gp no
  have reject : F.RejectionBound := by
    apply Frame.rejection_of_cases gp no term
    · intro K W e h pat
      obtain ⟨v,hv⟩ := enc.single K W e h (pat.high_bound gp no) pat
      exact no_FInput _ v hv
    intro K W a b z h pat
    obtain ⟨v,hv⟩ := enc.double K W a b z h (pat.high_bound gp no) pat
    exact no_JInput _ v hv
  have bound := F.count_avoiding gp no term reject
  omega

end ES7
