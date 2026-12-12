import ES7.Fixed

noncomputable section
namespace ES7.Fixed
open Frame
variable {m : ℕ} (D : Fixed m)

theorem chord (i j k : ℕ) (h : decide (i < j ∧ j < k ∧ k < 27) = true)
    (u : D.C i k) : D.T i j k := by
  obtain ⟨ij,jk,hk⟩ := of_decide_eq_true h
  obtain ⟨_,_,_,_,p⟩ := u
  exact p.inside D.gp D.avoid (D.memQ _ (by omega)) (D.ord _ _ ij (by omega)) (D.ord _ _ jk hk)

theorem four (c : Bool) (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.A c i k l := by
  obtain ⟨ij,jk,kl,hl⟩ := of_decide_eq_true h
  exact ⟨D.p j,D.memQ i (by omega),D.memQ j (by omega),D.memQ k (by omega),D.memQ l hl,
    D.ord _ _ ij (by omega),D.ord _ _ jk (by omega),D.ord _ _ kl hl,
    D.read c _ _ _ ij jk (by omega) u,D.read c _ _ _ jk kl hl v⟩

theorem ends (c : Bool) (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.E c i l := by
  obtain ⟨x,p⟩ := D.four c i j k l h u v
  exact ⟨x,D.p k,p⟩

theorem append (c : Bool) (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.A c i j k) (v : D.sign c j k l) :
    ∃ x, D.F.Path5 c (D.p i) x (D.p j) (D.p k) (D.p l) := by
  obtain ⟨_,jk,kl,hl⟩ := of_decide_eq_true h
  obtain ⟨x,p⟩ := u
  exact ⟨x,p.ma,p.mb,p.md,p.me,D.memQ _ hl,p.lab,p.lbd,p.lde,D.ord _ _ kl hl,
    p.tabd,p.tbde,D.read c _ _ _ jk kl hl v⟩

theorem five (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.A true i j k) (v : D.T j k l) : D.B i k l := by
  obtain ⟨x,p⟩ := D.append true i j k l h u v
  exact ⟨x,D.p j,p⟩

theorem six (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.B i j k) (v : D.T j k l) : D.C i l := by
  obtain ⟨_,_,kl,hl⟩ := of_decide_eq_true h
  obtain ⟨x,y,p⟩ := u
  exact ⟨x,y,D.p j,D.p k,p.ma,p.mb,p.md,p.me,p.mf,D.memQ _ hl,p.lab,p.lbd,p.lde,p.lef,
    D.ord _ _ kl hl,p.tabd,p.tbde,p.tdef,v⟩

theorem polygon (c : Bool) (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.A c i j k) (v : D.sign c j k l) (w : D.E (!c) i l) : False := by
  obtain ⟨_,p⟩ := D.append c i j k l h u v
  obtain ⟨_,_,q⟩ := w
  exact clash54 D.avoid p q

theorem packet0 (c : Bool) (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.sign c i j k) (v : D.sign c i k l) : D.sign c i j l := by
  obtain ⟨ij,jk,kl,hl⟩ := of_decide_eq_true h
  have t := skip_right (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k (by omega))
    (D.memQ l hl) (D.ord i j ij (by omega)) (D.ord j k jk (by omega)) (D.ord k l kl hl)
    (D.read c i j k (by omega) (by omega) (by omega) u)
    (D.read c i k l (by omega) (by omega) (by omega) v)
  exact D.write c i j l t

theorem packet1 (c : Bool) (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.sign c i j l := by
  obtain ⟨ij,jk,kl,hl⟩ := of_decide_eq_true h
  have t := join (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k (by omega))
    (D.memQ l hl) (D.ord i j ij (by omega)) (D.ord j k jk (by omega)) (D.ord k l kl hl)
    (D.read c i j k (by omega) (by omega) (by omega) u)
    (D.read c j k l (by omega) (by omega) (by omega) v)
  exact D.write c i j l t.1

theorem packet2 (c : Bool) (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.sign c i k l := by
  obtain ⟨ij,jk,kl,hl⟩ := of_decide_eq_true h
  have t := join (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k (by omega))
    (D.memQ l hl) (D.ord i j ij (by omega)) (D.ord j k jk (by omega)) (D.ord k l kl hl)
    (D.read c i j k (by omega) (by omega) (by omega) u)
    (D.read c j k l (by omega) (by omega) (by omega) v)
  exact D.write c i k l t.2

theorem packet3 (c : Bool) (i j k l : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < l ∧ l < 27) = true)
    (u : D.sign c i j l) (v : D.sign c j k l) : D.sign c i k l := by
  obtain ⟨ij,jk,kl,hl⟩ := of_decide_eq_true h
  have t := skip_left (D.memQ i (by omega)) (D.memQ j (by omega)) (D.memQ k (by omega))
    (D.memQ l hl) (D.ord i j ij (by omega)) (D.ord j k jk (by omega)) (D.ord k l kl hl)
    (D.read c i j l (by omega) (by omega) (by omega) u)
    (D.read c j k l (by omega) (by omega) (by omega) v)
  exact D.write c i k l t

end ES7.Fixed
