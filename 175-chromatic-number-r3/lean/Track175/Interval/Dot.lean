module

public import Track175.Interval.MatrixLink
public import Track175.Interval.Compress
public import Track175.Interval.RadialSlots

@[expose] public section

namespace Track175.Interval.Exact
open Words Finset ScalarBook
set_option maxHeartbeats 600000

def raw (x i : ℕ) := (digit x (20-i):ℤ)

theorem mat_facts {l : ℕ} (hl : l < 135) :
    (∀ i ≤ 460, digit (mat l) i ≤ 2^49) ∧
    ∀ i < m, (∑ j ∈ range m, coef (mat l) i j) = 0 ∧
    ∀ j < m, coef (mat l) i j = coef (mat l) j i ∧
      (i < 20 → j < 20 → coef (mat l) i j = net l i j) := by
  have he := List.all_eq_true.mp matrix_link l (List.mem_range.mpr hl)
  simp only [consistent,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at he
  refine ⟨fun i hi => (small_le he.1 (by decide) (by omega : i < 461)).trans (Nat.sub_le _ _),
    fun i hi => ?_⟩
  rw [range_list]
  exact he.2 i hi

theorem raw_part {l x : ℕ} (hl : l < 135) (hx : x < B^m) (hd : ∀ i < m, digit x i ≤ 2^65) :
    part x (mat l) = ∑ j ∈ range m, ∑ i ∈ range m, coef (mat l) i j * raw x i * raw x j := by
  have he : (↑(x%(B-1)):ℤ) = ∑ i ∈ range m, raw x i := by
    rw [scalar_sum hx hd,Nat.cast_sum,← sum_range_reflect (fun i => (digit x i:ℤ))]
    rfl
  rw [part,he,dot_eq hx hd (mat_facts hl).1,sq,← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold coef raw
  ring

theorem center {l : ℕ} (hl : l < 135) (x : ℕ → ℤ) :
    (∑ j ∈ range m, ∑ i ∈ range m, coef (mat l) i j*x i*x j) =
    ∑ j ∈ range m, ∑ i ∈ range m, coef (mat l) i j*(x i-O)*(x j-O) := by
  have hr := (mat_facts hl).2
  have hc (j : ℕ) (hj : j < m) : (∑ i ∈ range m, coef (mat l) i j) = 0 := by
    refine Eq.trans ?_ (hr j hj).1
    exact sum_congr rfl fun i hi => ((hr i (mem_range.mp hi)).2 j hj).1
  have he (j : ℕ) (hj : j ∈ range m) :
      (∑ i ∈ range m, coef (mat l) i j*(x i-O)*(x j-O)) =
      ∑ i ∈ range m, coef (mat l) i j*x i*(x j-O) := by
    simp only [← Finset.sum_mul,mul_sub (coef _ _ _),Finset.sum_sub_distrib]
    rw [hc _ (mem_range.mp hj),zero_mul,sub_zero]
  rw [sum_congr rfl he,Finset.sum_comm,Finset.sum_comm (s := range m) (t := range m)
    (f := fun j i => coef (mat l) i j*x i*(x j-O))]
  apply sum_congr rfl
  intro i hi
  simp only [mul_sub _ (x _),Finset.sum_sub_distrib,← Finset.sum_mul,(hr i (mem_range.mp hi)).1,
    zero_mul,sub_zero]

def tile (y l : ℕ) := (y >>> (192*(m*l)))%B^m

theorem tile_digit {i : ℕ} (hi : i < m) (y l : ℕ) :
    digit (tile y l) i = digit y (m*l+i) := by
  rw [tile,← digit_drop]
  generalize y >>> (192*(m*l)) = a
  have hh := digit_low hi (a%B^m) (a/B^m)
  rwa [Nat.mod_add_div,eq_comm] at hh

theorem first_zero {k s c y l : ℕ} (ht : shellCheck k s c y) (hl : l < rows k) :
    entry y l 0 = 0 := by
  simp only [shellCheck,Bool.and_eq_true,beq_iff_eq] at ht
  have hh := congrArg (fun z => digit z (m*l+0)) ht.1.1.1.1.2
  have hs : Selected (lane (rows k) 0) (m*l+0) := by
    rw [lane_eq]
    exact band_sel hl (by decide) le_rfl (by decide)
  rw [col_read hs,hs O (by decide)] at hh
  rw [entry,get,read_eq,hh,sub_self]

theorem part_form {k s c y l : ℕ} (ht : shellCheck k s c y) (hl : l < 135) :
    part (tile y l) (mat l) = ∑ j ∈ range 20, ∑ i ∈ range 20,
      net l i j*entry y l (20-i)*entry y l (20-j) := by
  have hn : 135 ≤ rows k := by unfold rows; split <;> decide
  have hz := first_zero ht (hl.trans_le hn)
  simp only [shellCheck,Bool.and_eq_true] at ht
  have hd : ∀ i < m, digit (tile y l) i ≤ 2^65 := by
    intro i hi
    rw [tile_digit hi]
    apply packed ht.1.1.1.1.1
    unfold m at *
    omega
  have he (i : ℕ) : raw (tile y l) i - O = entry y l (20-i) := by
    rw [raw,tile_digit (by unfold m; omega),entry,get,read_eq]
  rw [raw_part (x := tile y l) hl (Nat.mod_lt _ (pow_pos pos _)) hd,center hl]
  simp only [he]
  change (∑ j ∈ range (20+1), ∑ i ∈ range (20+1), _) = _
  rw [sum_range_succ]
  simp only [sum_range_succ (n := 20),Nat.sub_self,hz,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  have hu := mem_range.mp hi
  have hv := mem_range.mp hj
  rw [(((mat_facts hl).2 i (by unfold m; omega)).2 j (by unfold m; omega)).2 hu hv]

end Track175.Interval.Exact
