import FugledeCyclic.Defs

namespace FugledeCyclic
open Finset
variable {N : ℕ} {A D : Finset (ZMod N)}

theorem TilesWith.symm (h : TilesWith N A D) : TilesWith N D A := by
  refine ⟨h.2.1, h.1, fun g => ?_⟩
  obtain ⟨⟨a,d⟩, ⟨ha,hd,had⟩, hu⟩ := h.2.2 g
  refine ⟨(d,a), ⟨hd,ha,(add_comm _ _).trans had⟩, ?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  exact congrArg Prod.swap (hu (y,x) ⟨hy,hx,(add_comm _ _).trans hxy⟩)

def sumMap (A D : Finset (ZMod N)) (x : A × D) : ZMod N := x.1.val + x.2.val

theorem TilesWith.bijective (h : TilesWith N A D) : Function.Bijective (sumMap A D) := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨d,hd⟩⟩ ⟨⟨b,hb⟩,⟨e,he⟩⟩ hsum
    have h' : (a,d) = (b,e) := (h.2.2 (b+e)).unique ⟨ha,hd,hsum⟩ ⟨hb,he,rfl⟩
    cases Prod.mk.inj h' with
    | intro h₁ h₂ => subst b; subst e; rfl
  · intro g
    obtain ⟨⟨a,d⟩, ⟨ha,hd,had⟩, _⟩ := h.2.2 g
    exact ⟨(⟨a,ha⟩, ⟨d,hd⟩), had⟩

variable [NeZero N]

theorem TilesWith.card (h : TilesWith N A D) : A.card * D.card = N := by
  simpa [Fintype.card_prod, ZMod.card] using Fintype.card_congr (Equiv.ofBijective _ h.bijective)

theorem tilesWith_of_card_inj (hcard : A.card * D.card = N)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ D, ∀ e ∈ D, a + d = b + e → a = b) :
    TilesWith N A D := by
  have hp : 0 < A.card * D.card := hcard.symm ▸ NeZero.pos N
  have hi : Function.Injective (sumMap A D) := by
    rintro ⟨⟨a,ha⟩,⟨d,hd⟩⟩ ⟨⟨b,hb⟩,⟨e,he⟩⟩ h
    change a + d = b + e at h
    obtain rfl := hinj a ha b hb d hd e he h
    obtain rfl := add_left_cancel h
    rfl
  have hc : Fintype.card (A × D) = Fintype.card (ZMod N) := by
    simpa [Fintype.card_prod, ZMod.card] using hcard
  have hs := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩
  refine ⟨card_pos.mp (Nat.pos_of_mul_pos_right hp), card_pos.mp (Nat.pos_of_mul_pos_left hp), ?_⟩
  intro g
  obtain ⟨⟨⟨a,ha⟩,⟨d,hd⟩⟩, heq⟩ := hs.2 g
  refine ⟨(a,d), ⟨ha,hd,heq⟩, ?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  have h : (⟨x,hx⟩, ⟨y,hy⟩) = ((⟨a,ha⟩, ⟨d,hd⟩) : A × D) :=
    hi (hxy.trans heq.symm)
  exact congrArg (fun z : A × D => (z.1.val,z.2.val)) h

end FugledeCyclic
