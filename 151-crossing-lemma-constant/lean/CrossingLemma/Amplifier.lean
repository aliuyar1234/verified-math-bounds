import CrossingLemma.Sampling
import CrossingLemma.RandomOrdering
import CrossingLemma.Splitting
namespace CrossingLemma

theorem foreign_condition (p : Q) (n) (c : Mask n) (xs : List (Feature n))
    (foreign : ∀ e ∈ xs, disjoint n c e.2) (g : Nat → Q) :
    expect p n (fun s => oneIf (survives n c s)*g (featureCount xs s)) =
      p^(size n c)*expect p n (fun s => g (featureCount xs s)) := by
  induction n with
  | zero => simp [survives,expect,oneIf,size]
  | succ n ih =>
    obtain ⟨cb,c⟩ := c
    have H (b : Bool) := ih c (xs.map (dropBit b)) (by
      intro e he; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he; exact (foreign v hv).2)
    cases ecb : cb
    · simp only [expect,survives,Bool.not_false,Bool.true_or,Bool.true_and,size,
        Bool.false_eq_true,ite_false,Nat.add_zero,drop_count,H,mix]
      grind
    · have eq : xs.map (dropBit false) = xs.map (dropBit true) := by
        apply List.map_congr_left
        intro e he
        have F := (foreign e he).1
        rw [ecb] at F
        obtain ⟨a,b,t⟩ := e
        cases b <;> simp [dropBit] at *
      simp only [expect,survives,Bool.not_true,Bool.false_or,Bool.false_and,Bool.true_and,
        size,ite_true,drop_count,eq,show oneIf false = 0 by rfl,Rat.zero_mul,expect_const,H,mix,Rat.pow_succ]
      grind

/-- All indices are edges of the original drawing. The crossing partners in
each row have two foreign endpoints; the degree handshake counts crossings twice. -/
structure OrderingChart (n : Nat) where
  edges : List Nat
  distinct : edges.Nodup
  endpoints : Nat → Mask n
  edgeSize : ∀ e ∈ edges, size n (endpoints e) = 2
  conflict : Nat → Nat → Bool
  loopless : ∀ e, conflict e e = false
  foreign : ∀ e ∈ edges, ∀ f ∈ edges, conflict e f = true → disjoint n (endpoints e) (endpoints f)
  vertices : List (Mask n)
  vertexSize : ∀ v ∈ vertices, size n v = 1

def OrderingChart.partners (C : OrderingChart n) (e : Nat) := C.edges.filter (C.conflict e)
def OrderingChart.sample (C : OrderingChart n) (s : Mask n) := C.edges.filter fun e => survives n (C.endpoints e) s

theorem degree_sample (C : OrderingChart n) (e : Nat) (s : Mask n) :
    (C.sample s).countP (C.conflict e) =
      ((C.partners e).map C.endpoints).countP (fun w => survives n w s) := by
  simp [OrderingChart.sample,OrderingChart.partners,List.countP_map,List.countP_filter,Bool.and_comm,Function.comp_def]

theorem total_filter (xs : List α) (p : α → Bool) (f : α → Q) :
    total (xs.filter p) f = total xs (fun x => oneIf (p x)*f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,oneIf,ih,Rat.zero_add]

def sampleKeptLine (C : OrderingChart n) (a b : Q) : Prop :=
  ∀ s ys, ys.Perm (C.sample s) → let counts := ordersCore C.conflict a (fun _ => 0) (fun _ => 0) ys
    a*counts.1-counts.2.1 ≤ b*observed C.vertices s

theorem ordering_expectation (C : OrderingChart n) {p a b : Q}
    (hl : 0 < p) (hu : p ≤ 1) (line : sampleKeptLine C a b) :
    p*total C.edges (fun e => binomial (p^2) (C.partners e).length (priority a) 0) ≤ b*C.vertices.length := by
  let val := fun s e => priority a ((C.sample s).countP (C.conflict e))
  have point (s) := priority_inequality C.conflict C.loopless a (b*observed C.vertices s)
    (C.sample s) (C.distinct.filter _) (line s)
  have ex := expect_mono (Rat.le_of_lt hl) hu n point
  have eq (s) : total (C.sample s) (val s) = total C.edges (fun e => oneIf (survives n (C.endpoints e) s)*val s e) :=
    total_filter _ _ _
  change expect p n (fun s => total (C.sample s) (val s)) ≤ _ at ex
  simp only [eq,expect_total] at ex
  have el := expect_linear p b 0 n (observed C.vertices) (fun _ => 0)
  simp only [Rat.zero_mul,Rat.add_zero,expected_uniform _ _ 1 C.vertexSize] at el
  rw [el] at ex
  have marginal (e) (he : e ∈ C.edges) :
      p^2*binomial (p^2) (C.partners e).length (priority a) 0 ≤
      expect p n (fun s => oneIf (survives n (C.endpoints e) s)*val s e) := by
    let ws := (C.partners e).map C.endpoints
    let features := ws.map fun w => (true,w)
    have dis (z) (hz : z ∈ features) : disjoint n (C.endpoints e) z.2 := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
      obtain ⟨f₁,f₂⟩ := List.mem_filter.mp hf; exact C.foreign e he f f₁ f₂
    have size' (w) (hw : w ∈ ws) : size n w = 2 := by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw; exact C.edgeSize f (List.mem_filter.mp hf).1
    have cond := foreign_condition p n (C.endpoints e) features dis (priority a)
    have comp := convex_partner_comparison (Rat.le_of_lt hl) hu ws size' (priority_convex a)
    have cc (s) : featureCount features s = ws.countP (fun w => survives n w s) := by
      simp [features,featureCount,List.countP_map,Function.comp_def]
    simp only [cc,C.edgeSize e he] at cond
    dsimp only [ws] at cond comp
    simp only [List.length_map] at comp
    simp only [val,degree_sample]
    rw [cond]; exact Rat.mul_le_mul_of_nonneg_left comp (Rat.pow_nonneg (Rat.le_of_lt hl))
  have sum := total_mono C.edges marginal
  have factor := total_linear C.edges (p^2) 0 (fun e => binomial (p^2) (C.partners e).length (priority a) 0) (fun _ => 0)
  simp only [Rat.zero_mul,Rat.add_zero] at factor; rw [factor] at sum
  apply Rat.le_of_mul_le_mul_right (c := p) _ hl; grind

theorem ordering_amplifier (C : OrderingChart n) {p a b X : Q}
    (hl : 0 < p) (hu : p ≤ 1) (line : sampleKeptLine C a b) (k : Nat)
    (handshake : total C.edges (fun e => ((C.partners e).length : Q)) = 2*X)
    (hs : 0 < binomial (p^2) k (priority a) 0-binomial (p^2) (k+1) (priority a) 0) :
    let F := fun j => binomial (p^2) j (priority a) 0
    let s := F k-F (k+1)
    ((k : Q)/2+F k/(2*s))*C.edges.length-b/(2*p*s)*C.vertices.length ≤ X := by
  have hp := ordering_expectation C hl hu line
  have q₀ := Rat.pow_nonneg (n := 2) (Rat.le_of_lt hl)
  have q₁ := pow_antitone (Rat.le_of_lt hl) hu (Nat.zero_le 2)
  have cv := sampled_convex q₀ (show p^2 ≤ 1 by simpa using q₁) (priority_convex a) 0
  let js := C.edges.map (fun e => (C.partners e).length)
  have hand : total js (fun j => (j : Q)) = 2*X := by simpa [js,total,List.map_map,Function.comp_def] using handshake
  have sum : p*total js (fun j => binomial (p^2) j (priority a) 0) ≤ b*C.vertices.length := by
    simpa [js,total,List.map_map,Function.comp_def] using hp
  simpa [js,List.length_map] using secant_linearization cv js hl k hs hand sum
end CrossingLemma
