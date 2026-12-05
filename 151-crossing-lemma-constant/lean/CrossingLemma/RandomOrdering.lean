import CrossingLemma.Convex
import CrossingLemma.Sum
namespace CrossingLemma

/-- A row of the conflict graph in chronological order pays for its earlier
crossing partners. The retained partners form a sublist of those partners. -/
def kept (a : Q) (i : Nat) : Bool := decide ((i : Q) < a)

theorem kept_edge_budget (a : Q) (earlier earlierKept : Nat) (h : earlierKept ≤ earlier) :
    gain a earlier ≤ (if kept a earlier then a-(earlierKept : Q) else 0) := by
  have := Rat.natCast_le_natCast.mpr h; unfold gain kept; split <;> grind

/-- The order itself is a list of distinct edge identifiers. -/
def ordersCore (R : α → α → Bool) (a : Q) (history retained : α → Nat) :
    List α → Q × Q × Q
  | [] => (0,0,0)
  | e::es =>
    let k := kept a (history e)
    let rest := ordersCore R a
      (fun x => history x + (R x e).toNat)
      (fun x => retained x + (k && R x e).toNat) es
    (oneIf k+rest.1, (if k then (retained e : Q) else 0)+rest.2.1, gain a (history e)+rest.2.2)

theorem kept_order_inequality (R : α → α → Bool) (a : Q) (es : List α)
    (history retained : α → Nat) (h : ∀ i, retained i ≤ history i) :
    let v := ordersCore R a history retained es
    v.2.2 ≤ a*v.1-v.2.1 := by
  induction es generalizing history retained with
  | nil => simp [ordersCore]; grind
  | cons e es ih =>
    let k := kept a (history e)
    let hist := fun x => history x+(R x e).toNat
    let ret := fun x => retained x+(k && R x e).toNat
    have H := ih hist ret (by intro i; have := h i; dsimp [hist,ret]; cases k <;> cases R i e <;> simp <;> omega)
    have one := kept_edge_budget a (history e) (retained e) (h e)
    change gain a (history e)+(ordersCore R a hist ret es).2.2 ≤
      a*(oneIf k+(ordersCore R a hist ret es).1) -
      ((if k then (retained e : Q) else 0)+(ordersCore R a hist ret es).2.1)
    change gain a (history e) ≤ (if k then a-(retained e : Q) else 0) at one
    dsimp only at H
    by_cases hk : k = true <;> simp [hk,oneIf] at one ⊢ <;> grind

def reward (R : α → α → Bool) (g : Nat → Q) (h : α → Nat) : List α → Q
  | [] => 0
  | e::es => g (h e)+reward R g (fun x => h x+(R x e).toNat) es

theorem order_reward (R : α → α → Bool) (a : Q) (h t : α → Nat) (xs : List α) :
    (ordersCore R a h t xs).2.2 = reward R (gain a) h xs := by
  induction xs generalizing h t with
  | nil => rfl
  | cons e xs ih => simp only [ordersCore,reward,ih]

def window (g : Nat → Q) (r j : Nat) := rankMean (fun i => g (r+i)) j

theorem prefix_shift (g : Nat → Q) (r j : Nat) :
    prefixSum (fun i => g (r+i)) (j+1) = g r+prefixSum (fun i => g (r+1+i)) j := by
  induction j with
  | zero => simp [prefixSum]
  | succ j ih =>
    rw [prefixSum,ih]; rw [prefixSum]; simp only [Nat.add_assoc,Nat.add_comm 1]; grind

theorem window_cons (g : Nat → Q) (r j : Nat) :
    ((j : Q)+2)*window g r (j+1) = g r+((j : Q)+1)*window g (r+1) j := by
  have a := mean_count (fun i => g (r+i)) (j+1)
  have b := mean_count (fun i => g (r+1+i)) j
  rw [prefix_shift] at a; unfold window; grind

/-- Exact first-choice recurrence for the marginal rank of one edge. The
j crossing partners give the next window, all other first choices preserve it. -/
theorem rank_first_choice (g : Nat → Q) (r j others : Nat) :
    ((j : Q)+others+1)*window g r j = g r +
      (j : Q)*window g (r+1) (j-1)+(others : Q)*window g r j := by
  cases j with
  | zero => simp [window,rankMean,prefixSum]; grind
  | succ j => have := window_cons g r j; simp; grind

private theorem sum_cases (xs : List α) (f : α → Bool) (x y : Q) :
    total xs (fun i => if f i then x else y) =
      (xs.countP f : Q)*x+((xs.length : Q)-xs.countP f)*y := by
  induction xs with
  | nil => simp; grind
  | cons i xs ih =>
    simp only [total_cons,List.countP_cons,List.length_cons]; rw [ih]
    cases f i <;> simp <;> grind

private theorem erase_total [DecidableEq α] (xs : List α) {v : α} (mem : v ∈ xs) (f : α → Q) :
    total xs f = f v+total (xs.erase v) f := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases h : x = v
    · subst x; simp [List.erase_cons_head]
    · have h' : (x == v) = false := by simp [h]
      have h'' : (v == x) = false := by simp [Ne.symm h]
      simp only [List.erase_cons,h',Bool.false_eq_true,ite_false,total_cons]
      rw [ih (by grind)]; grind

def potential (R : α → α → Bool) (g : Nat → Q) (h : α → Nat) (xs : List α) :=
  total xs fun v => window g (h v) (xs.countP (R v))

private theorem total_indicator [DecidableEq α] (xs : List α) (nd : xs.Nodup) {v : α} (hv : v ∈ xs)
    (f : α → Q) : total xs (fun x => if x = v then f v else 0) = f v := by
  rw [erase_total xs hv]
  have zero := total_congr (xs.erase v) (f := fun x => if x = v then f v else 0) (g := fun _ => 0)
    (by intro x hx; have ne : x ≠ v := by intro e; subst x; exact (List.Nodup.not_mem_erase nd) hx
        simp [ne])
  simp only [ite_true,zero,total_const]; grind

private theorem erased_degree [DecidableEq α] (R : α → Bool) (xs : List α) {e : α} (he : e ∈ xs) :
    xs.countP R = (xs.erase e).countP R+(R e).toNat := by
  have perm := List.perm_cons_erase he
  have h := perm.countP_eq R
  simpa [List.countP_cons,Bool.toNat] using h

/-- Uniformly choosing the first edge preserves the potential in expectation. -/
theorem ordering_recurrence [DecidableEq α] (R : α → α → Bool) (noLoops : ∀ i, R i i = false)
    (g : Nat → Q) (h : α → Nat) (xs : List α) (nd : xs.Nodup) :
    total xs (fun e => g (h e)+potential R g (fun x => h x+(R x e).toNat) (xs.erase e)) =
      (xs.length : Q)*potential R g h xs := by
  let value := fun e v => if e = v then g (h v) else if R v e then
    window g (h v+1) (xs.countP (R v)-1) else window g (h v) (xs.countP (R v))
  have row (e) (he : e ∈ xs) : total xs (value e) =
      g (h e)+potential R g (fun x => h x+(R x e).toNat) (xs.erase e) := by
    rw [erase_total xs he]; unfold potential
    have eq := total_congr (xs.erase e) (f := value e)
      (g := fun v => window g (h v+(R v e).toNat) ((xs.erase e).countP (R v))) (by
        intro v hv; have ne : e ≠ v := by intro t; subst v; exact (List.Nodup.not_mem_erase nd) hv
        have deg := erased_degree (R v) xs he
        cases hh : R v e <;> simp [value,ne,hh,Bool.toNat] at deg ⊢ <;> grind)
    rw [eq]; simp [value]
  have col (v) (hv : v ∈ xs) : total xs (fun e => value e v) =
      (xs.length : Q)*window g (h v) (xs.countP (R v)) := by
    let j := xs.countP (R v)
    let u := window g (h v+1) (j-1)
    let w := window g (h v) j
    have ex := total_indicator xs nd hv (fun _ => g (h v)-w)
    have eq := total_linear xs 1 1 (fun e => if e = v then g (h v)-w else 0)
      (fun e => if R v e then u else w)
    have same := total_congr xs (f := fun e => (1 : Q)*(if e = v then g (h v)-w else 0)+1*(if R v e then u else w))
      (g := fun e => value e v) (by intro e _; by_cases he : e = v <;> simp [he,value,u,w,j,noLoops,Rat.zero_add] <;> grind)
    rw [same,ex,sum_cases] at eq
    have step := rank_first_choice g (h v) j 0
    dsimp only [u,w,j] at *; grind
  rw [← total_congr xs (fun e he => row e he),total_swap,total_congr xs col]
  have lin := total_linear xs xs.length 0 (fun v => window g (h v) (xs.countP (R v))) (fun _ => 0)
  simpa [potential,Rat.add_zero] using lin

/-- Uniform permutation expectation by drawing an edge without replacement. -/
def orderAverage [DecidableEq α] (R : α → α → Bool) (g : Nat → Q) :
    Nat → List α → (α → Nat) → Q
  | 0, _, _ => 0
  | l+1, xs, h => total xs (fun e => g (h e)+orderAverage R g l (xs.erase e)
      (fun x => h x+(R x e).toNat)) / xs.length

theorem order_average_eq [DecidableEq α] (R : α → α → Bool) (r : ∀ i, R i i = false)
    (g : Nat → Q) (xs : List α) (nd : xs.Nodup) (hist : α → Nat) :
    orderAverage R g xs.length xs hist = potential R g hist xs := by
  generalize he : xs.length = l
  induction l generalizing xs hist with
  | zero => have emp := List.length_eq_zero_iff.mp he; subst xs; rfl
  | succ l ih =>
    rw [orderAverage]
    have eq := total_congr xs (f := fun e => g (hist e)+orderAverage R g l (xs.erase e)
        (fun x => hist x+(R x e).toNat)) (g := fun e => g (hist e)+potential R g
        (fun x => hist x+(R x e).toNat) (xs.erase e)) (by
      intro e he'; rw [ih _ (nd.erase _) _ (by rw [List.length_erase_of_mem he',he]; omega)])
    rw [eq,ordering_recurrence R r g hist xs nd]
    have hn : (xs.length : Q) ≠ 0 := by exact_mod_cast (show xs.length ≠ 0 by omega)
    rw [Rat.mul_comm,Rat.mul_div_cancel hn]

theorem order_average_bound [DecidableEq α] (R : α → α → Bool) (g : Nat → Q) (xs : List α)
    (hist : α → Nat) (B : Q) (h : ∀ ys, ys.Perm xs → reward R g hist ys ≤ B) :
    orderAverage R g xs.length xs hist ≤ B := by
  generalize he : xs.length = l
  induction l generalizing xs hist B with
  | zero => have emp := List.length_eq_zero_iff.mp he; subst xs; exact h [] (.refl _)
  | succ l ih =>
    rw [orderAverage]
    have hh := total_mono xs (f := fun e => g (hist e)+orderAverage R g l (xs.erase e)
        (fun x => hist x+(R x e).toNat)) (g := fun _ => B) (by
      intro e he'
      have len : (xs.erase e).length = l := by rw [List.length_erase_of_mem he',he]; omega
      have u := ih (xs.erase e) (fun x => hist x+(R x e).toNat) (B-g (hist e)) (by
        intro ys py
        have v := h (e::ys) ((py.cons e).trans (List.perm_cons_erase he').symm)
        simp only [reward] at v; grind) len
      grind)
    rw [total_const] at hh
    have pos : 0 < (xs.length : Q) := by exact_mod_cast (show 0 < xs.length by omega)
    apply Rat.le_of_mul_le_mul_right (c := (xs.length : Q)) _ pos
    rw [Rat.div_mul_cancel (by grind),Rat.mul_comm B]; exact hh

theorem priority_inequality [DecidableEq α] (R : α → α → Bool) (r : ∀ i, R i i = false)
    (a B : Q) (xs : List α) (nd : xs.Nodup)
    (line : ∀ ys, ys.Perm xs → let v := ordersCore R a (fun _ => 0) (fun _ => 0) ys
      a*v.1-v.2.1 ≤ B) : total xs (fun e => priority a (xs.countP (R e))) ≤ B := by
  have b := order_average_bound R (gain a) xs (fun _ => 0) B (by
    intro ys perm
    have u := kept_order_inequality R a ys (fun _ => 0) (fun _ => 0) (fun _ => Nat.le_refl _)
    dsimp only at u; rw [order_reward] at u; exact Rat.le_trans u (line ys perm))
  rw [order_average_eq R r _ xs nd] at b
  simpa [potential,window,priority,Nat.zero_add] using b

theorem secant_linearization {F : Nat → Q} (cv : Convex F) (js : List Nat)
    {p b n X : Q} (hp : 0 < p) (k : Nat) (hs : 0 < F k-F (k+1))
    (handshake : total js (fun j => (j : Q)) = 2*X)
    (expectation : p*total js F ≤ b*n) :
    ((k : Q)/2+F k/(2*(F k-F (k+1))))*js.length-
      b/(2*p*(F k-F (k+1)))*n ≤ X := by
  let s := F k-F (k+1)
  have scalar (j : Nat) : (F k+k*s)+(-s)*(j : Q) ≤ F j := by
    have h := extended_secant cv k j; unfold delta at h; dsimp [s]; grind
  have agg := total_mono js (fun j _ => scalar j)
  have lin := total_linear js (F k+k*s) (-s) (fun _ => 1) (fun j => (j : Q))
  simp only [Rat.mul_one,total_const,handshake] at lin; rw [lin] at agg
  have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left agg (Rat.le_of_lt hp)) expectation
  have h2 : 0 < 2*s := by dsimp [s]; grind
  have prod := Rat.mul_pos hp h2
  have nz : 2*p*s ≠ 0 := by grind
  have f := Rat.div_mul_cancel (a := F k) (show 2*s ≠ 0 by grind)
  have d := Rat.div_mul_cancel (a := b) nz
  change ((k : Q)/2+F k/(2*s))*js.length-b/(2*p*s)*n ≤ X
  apply Rat.le_of_mul_le_mul_right (c := 2*p*s) _ (by grind)
  have eq : (((k : Q)/2+F k/(2*s))*js.length-b/(2*p*s)*n)*(2*p*s) =
      p*((F k+k*s)*js.length)-b*n := by grind
  rw [eq]; grind

end CrossingLemma
