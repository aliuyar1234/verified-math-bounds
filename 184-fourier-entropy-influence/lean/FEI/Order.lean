module

public import FEI.AxisBase
public import FEI.Ladder
public import FEI.RelabelBase

/-! Arrange a signed linear threshold in decreasing order of absolute
weight, allowing ties and zero weights. Each new coordinate is extracted
from the actual input product. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube
open scoped Classical
variable {a b : Cube}

namespace GateOrder

/-- All coefficients have absolute value at least m. -/
private inductive FloorScore (m : ℝ) : ∀ {a : Cube}, Fn a → Prop
  | nil : FloorScore m (a := unit) (fun _ => 0)
  | single (w : ℝ) (hw : m ≤ |w|) : FloorScore m (a := bit) (fun x => w * lit x)
  | pair {a b : Cube} {f : Fn a} {g : Fn b} :
      FloorScore m f → FloorScore m g → FloorScore m (a := a ⊗ᶜ b) (fun (x,y) => f x + g y)

private theorem floor_zero {w : Fn a} (hw : LinearScore w) : FloorScore 0 w := by
  induction hw with
  | nil => exact .nil
  | single v => exact .single _ (abs_nonneg v)
  | pair _ _ ih ig => exact .pair ih ig

private theorem floor_mono {w : Fn a} {r m : ℝ} (hm : r ≤ m) (hw : FloorScore m w) :
    FloorScore r w := by
  induction hw with
  | nil => exact .nil
  | single _ h => exact .single _ (hm.trans h)
  | pair _ _ ih ig => exact .pair ih ig

private def Extract (w : Fn a) (c : ℝ) :=
  ∃ (i : Axis a) (v : Fn i.rest), FloorScore |c| v ∧
    ∀ z x, w (i.split.symm (z,x)) = v x + c * lit z

private theorem extract_left {f : Fn a} {g : Fn b} {c : ℝ} (h : Extract f c)
    (hg : FloorScore |c| g) :
    Extract (a := a ⊗ᶜ b) (fun (x,y) => f x + g y) c := by
  obtain ⟨i,v,hv,he⟩ := h
  refine ⟨Sum.inl i,_,hv.pair hg,?_⟩
  rintro z ⟨x,y⟩
  change f (i.split.symm (z,x)) + g y = v x + g y + c * lit z
  rw [he]
  ring

private theorem extract_right {f : Fn a} {g : Fn b} {c : ℝ} (hf : FloorScore |c| f)
    (h : Extract g c) :
    Extract (a := a ⊗ᶜ b) (fun (x,y) => f x + g y) c := by
  obtain ⟨i,v,hv,he⟩ := h
  refine ⟨Sum.inr i,_,hf.pair hv,?_⟩
  rintro z ⟨x,y⟩
  change f x + g (i.split.symm (z,y)) = f x + v y + c * lit z
  rw [he]
  ring

private theorem extract {m : ℝ} {w : Fn a} (hw : FloorScore m w) :
    ((∀ x : a.X, x = a.nil) ∧ ∀ c, FloorScore c w) ∨
    ∃ c : ℝ, m ≤ |c| ∧ FloorScore |c| w ∧ Extract w c := by
  induction hw with
  | nil => exact .inl ⟨fun _ => rfl, fun _ => .nil⟩
  | single v hv =>
    refine .inr ⟨v,hv,.single _ le_rfl,(),_,FloorScore.nil,?_⟩
    intro z x
    change v * lit z = 0 + v * lit z
    rw [zero_add]
  | pair _ _ ih ig =>
    rcases ih with ⟨hf,hf'⟩|⟨c,hc,hf,he⟩ <;> rcases ig with ⟨hg,hg'⟩|⟨d,hd,hg,he'⟩
    · exact .inl ⟨fun x => Prod.ext (hf x.1) (hg x.2),fun r => .pair (hf' r) (hg' r)⟩
    · exact .inr ⟨d,hd,.pair (hf' _) hg,extract_right (hf' _) he'⟩
    · exact .inr ⟨c,hc,.pair hf (hg' _),extract_left he (hg' _)⟩
    rcases le_total |c| |d| with h|h
    · exact .inr ⟨c,hc,.pair hf (floor_mono h hg),extract_left he (floor_mono h hg)⟩
    · exact .inr ⟨d,hd,.pair (floor_mono h hf) hg,extract_right (floor_mono h hf) he'⟩

private theorem rest_lt (i : Axis a) : i.rest.n < a.n := by
  induction a with
  | unit => exact isEmptyElim i
  | bit => exact Nat.zero_lt_one
  | pair a b ha hb =>
    cases i with
    | inl i => exact Nat.add_lt_add_right (ha i) _
    | inr i => exact Nat.add_lt_add_left (hb i) _

private def Rising (m : ℝ) (w : Fn a) :=
  ∀ s t, a.sub s t → s ≠ t → w s + m ≤ w t

private def Gates (w : Fn a) :=
  ∀ K : ℝ → ℝ, Monotone K → (∀ t, K t = 0 ∨ K t = 1) →
    SortedGate (a := a) (fun x => K (w x))

private theorem gates_snoc {w : Fn a} {m : ℝ} (hm : 0 ≤ m) (hr : Rising m w)
    (hg : Gates w) (c : ℝ) :
    Gates (a := a ⊗ᶜ bit) (fun (x,z) => w x + c + m * lit z) := by
  intro K hk hb
  let l : Fn a := fun x => K (w x + c)
  let u : Fn a := fun x => K (w x + c + m)
  have he : (fun p : (a ⊗ᶜ bit).X => K (w p.1 + c + m * lit p.2)) = appendBit l u := by
    funext ⟨x,z⟩
    cases z <;> simp [appendBit,flip,mux,l,u,lit]
  rw [he]
  refine .step (hg (fun t => K (t+c)) (fun _ _ h => hk (add_le_add_left h _)) (fun _ => hb _))
    (hg (fun t => K (t+c+m)) (fun _ _ h => hk (add_le_add_left (add_le_add_left h _) _)) (fun _ => hb _))
    ⟨fun _ => hb _,fun _ => hb _,fun _ => hk (le_add_of_nonneg_right hm),?_⟩
  intro s t h hne hs
  have hh : u s ≤ l t := hk (by linarith only [hr s t h hne])
  rcases hb (w t + c) with ht|ht
  · change l t = 0 at ht
    change u s = 1 at hs
    linarith
  · exact ht

private theorem rising_snoc {w : Fn a} {m r : ℝ} (hm : 0 ≤ m) (h : r ≤ m)
    (hr : Rising m w) (c : ℝ) :
    Rising r (a := a ⊗ᶜ bit) (fun (x,z) => w x + c + m * lit z) := by
  rintro ⟨s,z⟩ ⟨t,z'⟩ hst hne
  have h₁ : a.sub s t := hst.1
  have h₂ : z = true → z' = true := hst.2
  by_cases he : s = t
  · subst t
    cases z <;> cases z' <;> simp [lit] at h₂ hne ⊢
    linarith
  have hi := hr s t h₁ he
  cases z <;> cases z' <;> simp [lit] at h₂ ⊢ <;> linarith

private theorem orient (c : ℝ) :
    ∃ (p : Bool ≃ Bool) (k : ℝ), ∀ z, c * lit (p z) = k + |c| * lit z := by
  rcases le_total 0 c with h|h
  · exact ⟨Equiv.refl _,0,fun _ => by simp [abs_of_nonneg h]⟩
  let p : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  refine ⟨p,c,?_⟩
  intro z
  cases z <;> simp [p,lit,abs_of_nonpos h]

private theorem arrange {w : Fn a} {m : ℝ} (hw : FloorScore m w) :
    ∃ (b : Cube) (r : Relabel a b), Rising (a := b) m (w ∘ r.e) ∧ Gates (a := b) (w ∘ r.e) := by
  induction a using (measure Cube.n).wf.induction generalizing m with
  | h a ih =>
    rcases extract hw with ⟨he,_⟩|⟨c,hc,_,i,v,hv,he⟩
    · refine ⟨unit,.empty he,?_,?_⟩
      · exact fun _ _ _ h => False.elim (h rfl)
      · intro K _ hb
        exact .start (K (w a.nil)) (hb _)
    obtain ⟨b,r,hr,hg⟩ := ih i.rest (rest_lt i) hv
    obtain ⟨p,k,hp⟩ := orient c
    refine ⟨b ⊗ᶜ bit,.snoc i r p,?_⟩
    have hu : w ∘ (Relabel.snoc i r p).e =
        fun s : (b ⊗ᶜ bit).X => v (r.e s.1) + k + |c| * lit s.2 := by
      funext ⟨x,z⟩
      rw [Function.comp_apply,Relabel.snoc_apply,he,hp,← add_assoc]
    rw [hu]
    exact ⟨rising_snoc (abs_nonneg c) hc hr k,gates_snoc (abs_nonneg c) hr hg k⟩

private theorem score_neg {w : Fn a} (hw : LinearScore w) :
    LinearScore (a := a) (fun x => -w x) := by
  induction hw with
  | nil => simpa using LinearScore.nil
  | single v => simpa [neg_mul] using LinearScore.single (-v)
  | pair _ _ ih ig =>
    convert ih.pair ig using 1
    funext ⟨x,y⟩
    simp [add_comm]

private theorem avg_eq (w : Fn a) (r : Relabel a b) : avg (c := b) (w ∘ r.e) = avg w := by
  unfold avg
  rw [Fintype.card_congr r.e]
  congr 1
  exact Fintype.sum_equiv r.e _ _ (fun _ => rfl)

private theorem arranged {w f : Fn a} (hw : LinearScore w)
    (K : ℝ → ℝ) (hk : Monotone K) (hb : ∀ t, K t = 0 ∨ K t = 1)
    (h : ∀ x, f x = K (w x)) :
    ∃ (b : Cube) (r : Relabel a b), SortedGate (a := b) (f ∘ r.e) := by
  obtain ⟨b,r,_,hg⟩ := arrange (floor_zero hw)
  refine ⟨b,r,?_⟩
  have he : f ∘ r.e = fun s => K ((w ∘ r.e) s) := funext (fun s => h (r.e s))
  rw [he]
  exact hg K hk hb

end GateOrder

open GateOrder in
theorem Threshold.sorted {f : Fn a} (hf : Threshold f) :
    ∃ (b : Cube) (g : Fn b) (r : Relabel a b), SortedGate g ∧ avg g ≤ 1/2 ∧
      ((∀ x, g x = f (r.e x)) ∨ (∀ x, g x = 1 - f (r.e x))) := by
  obtain ⟨w,t,hw,h⟩ := hf
  rcases le_total (avg f) (1/2) with hl|hl
  · let K : ℝ → ℝ := fun s => if t ≤ s then 1 else 0
    have hm : Monotone K := by
      intro x y he
      unfold K
      split <;> split <;> linarith
    have hb (s : ℝ) : K s = 0 ∨ K s = 1 := by unfold K; split <;> simp
    obtain ⟨b,r,hg⟩ := arranged (f := f) hw K hm hb h
    exact ⟨b,_,r,hg,by rw [avg_eq]; exact hl,.inl (fun _ => rfl)⟩
  · let K : ℝ → ℝ := fun s => if t ≤ -s then 0 else 1
    have hm : Monotone K := by
      intro x y he
      unfold K
      split <;> split <;> linarith
    have hb (s : ℝ) : K s = 0 ∨ K s = 1 := by unfold K; split <;> simp
    have he (x : a.X) : neg f x = K (-w x) := by
      simp only [neg,K,neg_neg,h]
      split <;> simp
    obtain ⟨b,r,hg⟩ := arranged (f := neg f) (score_neg hw) K hm hb he
    exact ⟨b,_,r,hg,by rw [avg_eq,avg_neg]; linarith,.inr (fun _ => rfl)⟩

end FEI
