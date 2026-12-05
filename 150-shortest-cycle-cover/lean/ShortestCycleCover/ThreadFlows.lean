import ShortestCycleCover.FlowLift

namespace ShortestCycleCover.Graph

abbrev Color := Bool × Bool
def label {G : Graph} (q : G.Flow) (e : G.Edge) : Color := (q.fst e, q.snd e)
def classCount {G : Graph} (C : G.Mask) (q : G.Flow) (a : Color) :=
  G.size (fun e => C e && decide (label q e=a))

theorem zero_class {G : Graph} (C : G.Mask) (q : G.Flow) :
    zeros C q=classCount C q (false,false) := by
  apply congrArg List.length
  apply List.filter_congr; intro e _
  unfold label Flow.support
  cases C e <;> cases q.fst e <;> cases q.snd e <;> rfl

theorem classes_sum {G : Graph} (C : G.Mask) (q : G.Flow) :
    classCount C q (false,false)+classCount C q (false,true)+classCount C q (true,false)+
      classCount C q (true,true)=G.size C := by
  unfold classCount size
  simp only [← nsum_bool, ← nsum_add]
  apply nsum_congr; intro e _
  unfold label; cases C e <;> cases q.fst e <;> cases q.snd e <;> rfl

theorem circuit_even {G : Graph} {C : G.Mask} (h : G.Circuit C) : G.Even C := by
  apply (even_iff_degree ..).mpr; intro v
  rcases h.2.1 v with hz|ht <;> omega

def flipBit {G : Graph} (f C : G.Mask) (b : Bool) : G.Mask := if b then fun e => f e ^^ C e else f

theorem flip_even {G : Graph} {f C : G.Mask} (ef : G.Even f) (ec : G.Even C) (b : Bool) :
    G.Even (flipBit f C b) := by cases b <;> first | exact ef | exact even_xor ef ec

def translate {G : Graph} (q : G.Flow) (C : G.Mask) (ec : G.Even C) (a : Color) : G.Flow :=
  ⟨flipBit q.fst C a.1, flipBit q.snd C a.2,flip_even q.fst_even ec _,flip_even q.snd_even ec _⟩

theorem translate_outside {G : Graph} (q : G.Flow) (C : G.Mask) (ec : G.Even C) (a : Color) :
    sameOutside C q (translate q C ec a) := by
  intro e he
  rcases a with ⟨a,b⟩; cases a <;> cases b <;> simp [translate,Flow.support,flipBit,he]

theorem translate_zeros {G : Graph} (q : G.Flow) (C : G.Mask) (ec : G.Even C) (a : Color) :
    zeros C (translate q C ec a)=classCount C q a := by
  apply congrArg List.length
  apply List.filter_congr; intro e _
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> cases h : C e <;>
    simp [translate,Flow.support,flipBit,label,h] <;> grind

def MinimizesZeros {G : Graph} (C : G.Mask) (initial optimum : G.Flow) :=
  sameOutside C initial optimum ∧ ∀ t, sameOutside C initial t → zeros C optimum ≤ zeros C t

theorem minimum_zeros {G : Graph} (C : G.Mask) (q : G.Flow) : ∃ t, MinimizesZeros C q t := by
  obtain ⟨_,⟨t,ext,rfl⟩,h⟩ := min_exists
    (fun z => ∃ t : G.Flow, sameOutside C q t ∧ zeros C t=z) ⟨q,fun _ _ => rfl,rfl⟩
  exact ⟨t,ext,fun t' h' => h _ ⟨t',h',rfl⟩⟩

theorem class_minimum {G : Graph} {C : G.Mask} (ec : G.Even C) {q t : G.Flow}
    (m : MinimizesZeros C q t) {s : G.Flow} (ext : sameOutside C q s) (a : Color) :
    zeros C t ≤ classCount C s a := by
  rw [← translate_zeros s C ec a]
  exact m.2 _ (fun e he => (ext e he).trans (translate_outside s C ec a e he))

theorem admissible_range {G : Graph} {C : G.Mask} (ec : G.Even C) {q t : G.Flow}
    (m : MinimizesZeros C q t) {s : G.Flow} (ext : sameOutside C q s) :
    zeros C t ≤ zeros C s ∧ zeros C s + 3*zeros C t ≤ G.size C := by
  refine ⟨m.2 s ext,?_⟩
  have a := class_minimum ec m ext (false,true)
  have b := class_minimum ec m ext (true,false)
  have c := class_minimum ec m ext (true,true)
  have := classes_sum C s
  rw [zero_class C s]; omega

def surviving {G : Graph} (C P : G.Mask) : G.Mask := fun e => C e && !P e

/-- Prefix zeros can add any count between zero and the prefix size. -/
theorem lift_zero_bounds {G : Graph} (C P : G.Mask) (a : (G.collapse P).Flow) (g : G.Flow)
    (same : ∀ e, P e=false → g.fst e=a.fst e ∧ g.snd e=a.snd e) :
    zeros (G:=G.collapse P) (surviving C P) a ≤ zeros C g ∧
    zeros C g ≤ zeros (G:=G.collapse P) (surviving C P) a+G.size P := by
  unfold zeros size; simp only [← nsum_bool]
  change nsum G.edges _ ≤ nsum G.edges _ ∧ nsum G.edges _ ≤ nsum G.edges _+nsum G.edges _
  rw [← nsum_add]
  constructor <;> apply nsum_mono <;> intro e _ <;>
    cases he : P e <;> simp only [surviving,he,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.zero_le] <;>
    first | simp [Flow.support,(same e he).1,(same e he).2]
          | cases C e <;> cases g.support e <;> decide

def projectFlow {G : Graph} (P : G.Mask) (q : G.Flow) : (G.collapse P).Flow :=
  ⟨q.fst,q.snd,G.project_even P _ q.fst_even,G.project_even P _ q.snd_even⟩

theorem restore {G : Graph} (C P : G.Mask) (inside : ∀ e, P e=true → C e=true)
    (q : G.Flow) (a : (G.collapse P).Flow)
    (ext : sameOutside (G:=G.collapse P) (surviving C P) (projectFlow P q) a) :
    ∃ g : G.Flow, sameOutside C q g ∧
      zeros (G:=G.collapse P) (surviving C P) a ≤ zeros C g ∧
      zeros C g ≤ zeros (G:=G.collapse P) (surviving C P) a+G.size P := by
  obtain ⟨g,agree⟩ := G.lift_flow P a
  refine ⟨g,?_,lift_zero_bounds C P a g agree⟩
  intro e h
  have hp : P e=false := by have := inside e; cases he : P e <;> simp_all
  have hs := ext e (by simp [surviving,h])
  change q.support e = a.support e at hs
  rw [hs]; simp [Flow.support,(agree e hp).1,(agree e hp).2]

theorem contraction_alternative (sz : SongZhuThreads) {G : Graph} (C P : G.Mask)
    (inside : ∀ e, P e=true → C e=true) (ec : G.Even C)
    (circ : (G.collapse P).Circuit (surviving C P)) (w : Nat)
    (threads : (G.collapse P).LongThreads (surviving C P) w)
    (q t : G.Flow) (m : MinimizesZeros C q t) :
    G.size C ≤ 4*G.size P+(G.size C-4*zeros C t) ∨
    w ≤ G.size P+(G.size C-4*zeros C t) := by
  have ⟨_,base⟩ := admissible_range ec m m.1
  rcases sz.alternative _ _ (projectFlow P q) w circ threads with ⟨a,ext,hz⟩ | ⟨a,b,ea,eb,gap⟩
  · obtain ⟨g,eg,_,upper⟩ := restore C P inside q a ext
    have low := m.2 g eg
    left; omega
  · obtain ⟨left,el,_,ul⟩ := restore C P inside q a ea
    obtain ⟨right,er,lr,_⟩ := restore C P inside q b eb
    have low := m.2 left el
    have upper := (admissible_range ec m er).2
    right; omega

/-- At the terminal contraction three representatives suffice whenever each
    surviving thread is constant and contains one of the representative edges. -/
theorem terminal_missing {G : Graph} (C : G.Mask) (ec : G.Even C) (q : G.Flow)
    (a b c : Color) (three : ∀ e, C e=true → label q e=a ∨ label q e=b ∨ label q e=c) :
    ∃ s : G.Flow, sameOutside C q s ∧ zeros C s=0 := by
  have h (a b c : Color) : ∃ d : Color, d≠a ∧ d≠b ∧ d≠c := by
    obtain ⟨a₁,a₂⟩ := a; obtain ⟨b₁,b₂⟩ := b; obtain ⟨c₁,c₂⟩ := c
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
      first | exact ⟨(false,false),by decide⟩ | exact ⟨(false,true),by decide⟩
            | exact ⟨(true,false),by decide⟩ | exact ⟨(true,true),by decide⟩
  obtain ⟨d,hda,hdb,hdc⟩ := h a b c
  refine ⟨translate q C ec d,translate_outside q C ec d,?_⟩
  rw [translate_zeros]; unfold classCount size
  rw [List.filter_eq_nil_iff.mpr]; rfl
  intro e _; cases he : C e with
  | false => simp
  | true =>
    have := three e he
    simp only [Bool.true_and, decide_eq_true_eq]
    grind

end ShortestCycleCover.Graph
