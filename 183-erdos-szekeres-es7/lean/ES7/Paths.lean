import ES7.Endpoints

/-! Fixed-length chains. Each input requests only consecutive signs. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {c : Bool} {T : Finset ℝ}

structure Path3 (F : Frame S) (c : Bool) (a b d : ℝ) : Prop where
  ma : a ∈ F.Q
  mb : b ∈ F.Q
  md : d ∈ F.Q
  lab : a < b
  lbd : b < d
  tabd : F.turn c a b d

namespace Path3
variable {a b d : ℝ} (h : F.Path3 c a b d)
include h

theorem sub : ({a,b,d} : Finset ℝ) ⊆ F.Q :=
  (insert_subset h.ma (insert_subset h.mb (singleton_subset_iff.mpr h.md)))

theorem card : ({a,b,d} : Finset ℝ).card = 3 := by
  rw [card_insert_of_notMem (by simp [h.lab.ne, (h.lab.trans h.lbd).ne])]
  rw [card_pair h.lbd.ne]

theorem span : Between {a,b,d} a d := by
  refine ⟨(mem_insert_self _ _),(mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨le_rfl,(h.lab.trans h.lbd).le⟩
  · exact ⟨h.lab.le,h.lbd.le⟩
  · exact ⟨(h.lab.trans h.lbd).le,le_rfl⟩

theorem chain : F.chain c {a,b,d} := by
  exact triple h.ma h.mb h.md h.lab h.lbd h.tabd

end Path3

structure Path4 (F : Frame S) (c : Bool) (a b d e : ℝ) : Prop where
  ma : a ∈ F.Q
  mb : b ∈ F.Q
  md : d ∈ F.Q
  me : e ∈ F.Q
  lab : a < b
  lbd : b < d
  lde : d < e
  tabd : F.turn c a b d
  tbde : F.turn c b d e

namespace Path4
variable {a b d e : ℝ} (h : F.Path4 c a b d e)
include h

theorem sub : ({a,b,d,e} : Finset ℝ) ⊆ F.Q :=
  (insert_subset h.ma (insert_subset h.mb (insert_subset h.md (singleton_subset_iff.mpr h.me))))

theorem card : ({a,b,d,e} : Finset ℝ).card = 4 := by
  rw [card_insert_of_notMem (by simp [h.lab.ne, (h.lab.trans h.lbd).ne, (h.lab.trans (h.lbd.trans h.lde)).ne])]
  rw [card_insert_of_notMem (by simp [h.lbd.ne, (h.lbd.trans h.lde).ne])]
  rw [card_pair h.lde.ne]

theorem span : Between {a,b,d,e} a e := by
  refine ⟨(mem_insert_self _ _),(mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl,(h.lab.trans (h.lbd.trans h.lde)).le⟩
  · exact ⟨h.lab.le,(h.lbd.trans h.lde).le⟩
  · exact ⟨(h.lab.trans h.lbd).le,h.lde.le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans h.lde)).le,le_rfl⟩

theorem chain : F.chain c {a,b,d,e} := by
  have p : F.Path3 c b d e := ⟨h.mb,h.md,h.me,h.lbd,h.lde,h.tbde⟩
  refine p.chain.prepend p.sub h.ma (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) h.lab h.lbd ?_ h.tabd
  intro i hi ne
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact le_rfl
  · exact h.lde.le

end Path4

structure Path5 (F : Frame S) (c : Bool) (a b d e f : ℝ) : Prop where
  ma : a ∈ F.Q
  mb : b ∈ F.Q
  md : d ∈ F.Q
  me : e ∈ F.Q
  mf : f ∈ F.Q
  lab : a < b
  lbd : b < d
  lde : d < e
  lef : e < f
  tabd : F.turn c a b d
  tbde : F.turn c b d e
  tdef : F.turn c d e f

namespace Path5
variable {a b d e f : ℝ} (h : F.Path5 c a b d e f)
include h

theorem sub : ({a,b,d,e,f} : Finset ℝ) ⊆ F.Q :=
  (insert_subset h.ma (insert_subset h.mb (insert_subset h.md (insert_subset h.me (singleton_subset_iff.mpr h.mf)))))

theorem card : ({a,b,d,e,f} : Finset ℝ).card = 5 := by
  rw [card_insert_of_notMem (by simp [h.lab.ne, (h.lab.trans h.lbd).ne, (h.lab.trans (h.lbd.trans h.lde)).ne, (h.lab.trans (h.lbd.trans (h.lde.trans h.lef))).ne])]
  rw [card_insert_of_notMem (by simp [h.lbd.ne, (h.lbd.trans h.lde).ne, (h.lbd.trans (h.lde.trans h.lef)).ne])]
  rw [card_insert_of_notMem (by simp [h.lde.ne, (h.lde.trans h.lef).ne])]
  rw [card_pair h.lef.ne]

theorem span : Between {a,b,d,e,f} a f := by
  refine ⟨(mem_insert_self _ _),(mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))),?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact ⟨le_rfl,(h.lab.trans (h.lbd.trans (h.lde.trans h.lef))).le⟩
  · exact ⟨h.lab.le,(h.lbd.trans (h.lde.trans h.lef)).le⟩
  · exact ⟨(h.lab.trans h.lbd).le,(h.lde.trans h.lef).le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans h.lde)).le,h.lef.le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans (h.lde.trans h.lef))).le,le_rfl⟩

theorem chain : F.chain c {a,b,d,e,f} := by
  have p : F.Path4 c b d e f := ⟨h.mb,h.md,h.me,h.mf,h.lbd,h.lde,h.lef,h.tbde,h.tdef⟩
  refine p.chain.prepend p.sub h.ma (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) h.lab h.lbd ?_ h.tabd
  intro i hi ne
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact le_rfl
  · exact h.lde.le
  · exact (h.lde.trans h.lef).le

end Path5

theorem unpack5 (hs : T ⊆ F.Q) (sz : T.card = 5) (ch : F.chain c T) :
    ∃ a b d e f, F.Path5 c a b d e f ∧ T = {a,b,d,e,f} := by
  let p := T.orderEmbOfFin sz
  have m0 : p 0 ∈ T := orderEmbOfFin_mem T sz 0
  have m1 : p 1 ∈ T := orderEmbOfFin_mem T sz 1
  have m2 : p 2 ∈ T := orderEmbOfFin_mem T sz 2
  have m3 : p 3 ∈ T := orderEmbOfFin_mem T sz 3
  have m4 : p 4 ∈ T := orderEmbOfFin_mem T sz 4
  have l0 : p 0 < p 1 := p.strictMono (by decide)
  have l1 : p 1 < p 2 := p.strictMono (by decide)
  have l2 : p 2 < p 3 := p.strictMono (by decide)
  have l3 : p 3 < p 4 := p.strictMono (by decide)
  have h : F.Path5 c (p 0) (p 1) (p 2) (p 3) (p 4) :=
    ⟨hs m0,hs m1,hs m2,hs m3,hs m4,l0,l1,l2,l3,
      ch _ m0 _ m1 _ m2 l0 l1,
      ch _ m1 _ m2 _ m3 l1 l2,
      ch _ m2 _ m3 _ m4 l2 l3⟩
  refine ⟨p 0,p 1,p 2,p 3,p 4,h,?_⟩
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [h.card,sz])
  exact (insert_subset m0 (insert_subset m1 (insert_subset m2 (insert_subset m3 (singleton_subset_iff.mpr m4)))))

structure Path6 (F : Frame S) (c : Bool) (a b d e f g : ℝ) : Prop where
  ma : a ∈ F.Q
  mb : b ∈ F.Q
  md : d ∈ F.Q
  me : e ∈ F.Q
  mf : f ∈ F.Q
  mg : g ∈ F.Q
  lab : a < b
  lbd : b < d
  lde : d < e
  lef : e < f
  lfg : f < g
  tabd : F.turn c a b d
  tbde : F.turn c b d e
  tdef : F.turn c d e f
  tefg : F.turn c e f g

namespace Path6
variable {a b d e f g : ℝ} (h : F.Path6 c a b d e f g)
include h

theorem sub : ({a,b,d,e,f,g} : Finset ℝ) ⊆ F.Q :=
  (insert_subset h.ma (insert_subset h.mb (insert_subset h.md (insert_subset h.me (insert_subset h.mf (singleton_subset_iff.mpr h.mg))))))

theorem card : ({a,b,d,e,f,g} : Finset ℝ).card = 6 := by
  rw [card_insert_of_notMem (by simp [h.lab.ne, (h.lab.trans h.lbd).ne, (h.lab.trans (h.lbd.trans h.lde)).ne, (h.lab.trans (h.lbd.trans (h.lde.trans h.lef))).ne, (h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans h.lfg)))).ne])]
  rw [card_insert_of_notMem (by simp [h.lbd.ne, (h.lbd.trans h.lde).ne, (h.lbd.trans (h.lde.trans h.lef)).ne, (h.lbd.trans (h.lde.trans (h.lef.trans h.lfg))).ne])]
  rw [card_insert_of_notMem (by simp [h.lde.ne, (h.lde.trans h.lef).ne, (h.lde.trans (h.lef.trans h.lfg)).ne])]
  rw [card_insert_of_notMem (by simp [h.lef.ne, (h.lef.trans h.lfg).ne])]
  rw [card_pair h.lfg.ne]

theorem span : Between {a,b,d,e,f,g} a g := by
  refine ⟨(mem_insert_self _ _),(mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))),?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨le_rfl,(h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans h.lfg)))).le⟩
  · exact ⟨h.lab.le,(h.lbd.trans (h.lde.trans (h.lef.trans h.lfg))).le⟩
  · exact ⟨(h.lab.trans h.lbd).le,(h.lde.trans (h.lef.trans h.lfg)).le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans h.lde)).le,(h.lef.trans h.lfg).le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans (h.lde.trans h.lef))).le,h.lfg.le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans h.lfg)))).le,le_rfl⟩

theorem chain : F.chain c {a,b,d,e,f,g} := by
  have p : F.Path5 c b d e f g := ⟨h.mb,h.md,h.me,h.mf,h.mg,h.lbd,h.lde,h.lef,h.lfg,h.tbde,h.tdef,h.tefg⟩
  refine p.chain.prepend p.sub h.ma (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) h.lab h.lbd ?_ h.tabd
  intro i hi ne
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact le_rfl
  · exact h.lde.le
  · exact (h.lde.trans h.lef).le
  · exact (h.lde.trans (h.lef.trans h.lfg)).le

theorem last : ∀ i ∈ ({a,b,d,e,f,g} : Finset ℝ), i ≠ g → i ≤ f := by
  intro i hi hne
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h.lab.trans (h.lbd.trans (h.lde.trans h.lef))).le
  · exact (h.lbd.trans (h.lde.trans h.lef)).le
  · exact (h.lde.trans h.lef).le
  · exact h.lef.le
  · exact le_rfl
  · exact (hne rfl).elim

end Path6

theorem unpack6 (hs : T ⊆ F.Q) (sz : T.card = 6) (ch : F.chain c T) :
    ∃ a b d e f g, F.Path6 c a b d e f g ∧ T = {a,b,d,e,f,g} := by
  let p := T.orderEmbOfFin sz
  have m0 : p 0 ∈ T := orderEmbOfFin_mem T sz 0
  have m1 : p 1 ∈ T := orderEmbOfFin_mem T sz 1
  have m2 : p 2 ∈ T := orderEmbOfFin_mem T sz 2
  have m3 : p 3 ∈ T := orderEmbOfFin_mem T sz 3
  have m4 : p 4 ∈ T := orderEmbOfFin_mem T sz 4
  have m5 : p 5 ∈ T := orderEmbOfFin_mem T sz 5
  have l0 : p 0 < p 1 := p.strictMono (by decide)
  have l1 : p 1 < p 2 := p.strictMono (by decide)
  have l2 : p 2 < p 3 := p.strictMono (by decide)
  have l3 : p 3 < p 4 := p.strictMono (by decide)
  have l4 : p 4 < p 5 := p.strictMono (by decide)
  have h : F.Path6 c (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) :=
    ⟨hs m0,hs m1,hs m2,hs m3,hs m4,hs m5,l0,l1,l2,l3,l4,
      ch _ m0 _ m1 _ m2 l0 l1,
      ch _ m1 _ m2 _ m3 l1 l2,
      ch _ m2 _ m3 _ m4 l2 l3,
      ch _ m3 _ m4 _ m5 l3 l4⟩
  refine ⟨p 0,p 1,p 2,p 3,p 4,p 5,h,?_⟩
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [h.card,sz])
  exact (insert_subset m0 (insert_subset m1 (insert_subset m2 (insert_subset m3 (insert_subset m4 (singleton_subset_iff.mpr m5))))))

structure Path7 (F : Frame S) (c : Bool) (a b d e f g z : ℝ) : Prop where
  ma : a ∈ F.Q
  mb : b ∈ F.Q
  md : d ∈ F.Q
  me : e ∈ F.Q
  mf : f ∈ F.Q
  mg : g ∈ F.Q
  mz : z ∈ F.Q
  lab : a < b
  lbd : b < d
  lde : d < e
  lef : e < f
  lfg : f < g
  lgz : g < z
  tabd : F.turn c a b d
  tbde : F.turn c b d e
  tdef : F.turn c d e f
  tefg : F.turn c e f g
  tfgz : F.turn c f g z

namespace Path7
variable {a b d e f g z : ℝ} (h : F.Path7 c a b d e f g z)
include h

theorem sub : ({a,b,d,e,f,g,z} : Finset ℝ) ⊆ F.Q :=
  (insert_subset h.ma (insert_subset h.mb (insert_subset h.md (insert_subset h.me (insert_subset h.mf (insert_subset h.mg (singleton_subset_iff.mpr h.mz)))))))

theorem card : ({a,b,d,e,f,g,z} : Finset ℝ).card = 7 := by
  rw [card_insert_of_notMem (by simp [h.lab.ne, (h.lab.trans h.lbd).ne, (h.lab.trans (h.lbd.trans h.lde)).ne, (h.lab.trans (h.lbd.trans (h.lde.trans h.lef))).ne, (h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans h.lfg)))).ne, (h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans (h.lfg.trans h.lgz))))).ne])]
  rw [card_insert_of_notMem (by simp [h.lbd.ne, (h.lbd.trans h.lde).ne, (h.lbd.trans (h.lde.trans h.lef)).ne, (h.lbd.trans (h.lde.trans (h.lef.trans h.lfg))).ne, (h.lbd.trans (h.lde.trans (h.lef.trans (h.lfg.trans h.lgz)))).ne])]
  rw [card_insert_of_notMem (by simp [h.lde.ne, (h.lde.trans h.lef).ne, (h.lde.trans (h.lef.trans h.lfg)).ne, (h.lde.trans (h.lef.trans (h.lfg.trans h.lgz))).ne])]
  rw [card_insert_of_notMem (by simp [h.lef.ne, (h.lef.trans h.lfg).ne, (h.lef.trans (h.lfg.trans h.lgz)).ne])]
  rw [card_insert_of_notMem (by simp [h.lfg.ne, (h.lfg.trans h.lgz).ne])]
  rw [card_pair h.lgz.ne]

theorem span : Between {a,b,d,e,f,g,z} a z := by
  refine ⟨(mem_insert_self _ _),(mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))))),?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨le_rfl,(h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans (h.lfg.trans h.lgz))))).le⟩
  · exact ⟨h.lab.le,(h.lbd.trans (h.lde.trans (h.lef.trans (h.lfg.trans h.lgz)))).le⟩
  · exact ⟨(h.lab.trans h.lbd).le,(h.lde.trans (h.lef.trans (h.lfg.trans h.lgz))).le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans h.lde)).le,(h.lef.trans (h.lfg.trans h.lgz)).le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans (h.lde.trans h.lef))).le,(h.lfg.trans h.lgz).le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans h.lfg)))).le,h.lgz.le⟩
  · exact ⟨(h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans (h.lfg.trans h.lgz))))).le,le_rfl⟩

theorem chain : F.chain c {a,b,d,e,f,g,z} := by
  have p : F.Path6 c b d e f g z := ⟨h.mb,h.md,h.me,h.mf,h.mg,h.mz,h.lbd,h.lde,h.lef,h.lfg,h.lgz,h.tbde,h.tdef,h.tefg,h.tfgz⟩
  refine p.chain.prepend p.sub h.ma (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) h.lab h.lbd ?_ h.tabd
  intro i hi ne
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact le_rfl
  · exact h.lde.le
  · exact (h.lde.trans h.lef).le
  · exact (h.lde.trans (h.lef.trans h.lfg)).le
  · exact (h.lde.trans (h.lef.trans (h.lfg.trans h.lgz))).le

end Path7

end ES7.Frame
