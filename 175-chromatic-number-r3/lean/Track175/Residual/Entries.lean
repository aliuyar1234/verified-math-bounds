module

public import Track175.Residual.Columns
public import Track175.Residual.Bill

@[expose] public section

namespace Track175.Words

def tagRow (i : ℕ) : ℕ → List Cell → List Entry
  | _, [] => []
  | j, c :: cs => ⟨i,j,c.r,c.s,c.links,c.z⟩ :: tagRow i (j+1) cs

def tag : ℕ → List (List Cell) → List (List Entry)
  | _, [] => []
  | i, r :: rs => tagRow i i r :: tag (i+1) rs

noncomputable def table := tag 0 rows
noncomputable def entries := table.flatten

theorem certified_row {cs : List Cell} (i j : ℕ) (h : Valid cs) :
    ∀ c ∈ tagRow i j cs, Certified c.r c.s c.qs c.z := by
  induction cs generalizing j with
  | nil => simp [tagRow]
  | cons c cs ih =>
    rw [tagRow, List.forall_mem_cons]
    exact ⟨h c (by simp), ih (j+1) (fun d hd => h d (List.mem_cons_of_mem _ hd))⟩

theorem certified_table {rs : List (List Cell)} (i : ℕ) (h : ∀ r ∈ rs, Valid r) :
    ∀ c ∈ (tag i rs).flatten, Certified c.r c.s c.qs c.z := by
  induction rs generalizing i with
  | nil => simp [tag]
  | cons r rs ih =>
    rw [tag, List.flatten_cons]
    intro c hc
    rcases List.mem_append.mp hc with he|he
    · exact certified_row i i (h r (by simp)) c he
    · exact ih (i+1) (fun d hd => h d (List.mem_cons_of_mem _ hd)) c he

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem actual_links : (entries.map (fun c => c.qs.length)).sum = 4858 := by decide +kernel

theorem prefix_agreement : table.map (List.map Entry.prefixData) = leads := by decide +kernel

theorem entries_ok : entries.all Entry.ok = true := by decide +kernel

theorem valid_entries : ∀ c ∈ entries, c.Valid :=
  fun c hc => ⟨certified_table 0 valid c hc, List.all_eq_true.mp entries_ok c hc⟩

end Track175.Words
