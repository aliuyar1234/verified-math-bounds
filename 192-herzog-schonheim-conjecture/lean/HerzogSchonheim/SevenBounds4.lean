module

public import HerzogSchonheim.SevenUse

/-! # Union bounds for the exceptional families, part 4 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem coversRow8x12x18x21 : Enough [8,12,18,21] 43 := by
  intro F hf
  have s8 : Size F 8 := hf 8 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  have s21 : Size F 21 := hf 21 (by decide)
  refine fork s12 s18 (top s12 s18) 3 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
  · exact finish (raise s8 (raise s21 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).cap s21 (by decide)) (by decide)) (together (together (contact (top s8 s12)) (contact (top s8 s18))) (contact (top s8 s21))) (by decide)) (by decide)
  · exact finish (raise s8 (raise s12 (raise s18 (one s21) (contact (top s18 s21)) (by decide)) (together (contact _u12x18) (contact (top s12 s21))) (by decide)) (together (together (contact (top s8 s12)) (contact (top s8 s18))) (contact (top s8 s21))) (by decide)) (by decide)

theorem coversRow9x12x20x21 : Enough [9,12,20,21] 49 := by
  intro F hf
  have s9 : Size F 9 := hf 9 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  have s20 : Size F 20 := hf 20 (by decide)
  have s21 : Size F 21 := hf 21 (by decide)
  refine fork s12 s20 (top s12 s20) 2 (by decide) (fun _e12x20 => ?_) (fun _u12x20 => ?_)
  · refine fork s9 s12 (top s9 s12) 1 (by decide) (fun _e9x12 => ?_) (fun _u9x12 => ?_)
    · exact finish (raise s20 (raise s21 (raise s9 (one s12) (contact _e9x12.up) (by decide)) ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).cap s21 (by decide)) (by decide)) (together (rebate (top s20 s9) _e12x20.flip.up (forced s12 _e12x20 _e9x12.flip 1 (by decide)).swap.last) (contact (top s20 s21))) (by decide)) (by decide)
    · exact finish (raise s9 (raise s12 (raise s20 (one s21) (contact (top s20 s21)) (by decide)) (together (contact _e12x20.up) (contact (top s12 s21))) (by decide)) (together (together (contact _u9x12) (contact (top s9 s20))) (contact (top s9 s21))) (by decide)) (by decide)
  · exact finish (raise s9 (raise s12 (raise s20 (one s21) (contact (top s20 s21)) (by decide)) (together (contact _u12x20) (contact (top s12 s21))) (by decide)) (together (together (contact (top s9 s12)) (contact (top s9 s20))) (contact (top s9 s21))) (by decide)) (by decide)

theorem coversRow10x12x18x21 : Enough [10,12,18,21] 45 := by
  intro F hf
  have s10 : Size F 10 := hf 10 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  have s21 : Size F 21 := hf 21 (by decide)
  refine fork s12 s18 (top s12 s18) 3 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
  · exact finish (raise s10 (raise s21 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).cap s21 (by decide)) (by decide)) (together ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (contact (top s10 s21))) (by decide)) (by decide)
  · exact finish (raise s10 (raise s12 (raise s18 (one s21) (contact (top s18 s21)) (by decide)) (together (contact _u12x18) (contact (top s12 s21))) (by decide)) (together (together (contact (top s10 s12)) (contact (top s10 s18))) (contact (top s10 s21))) (by decide)) (by decide)

theorem coversRow10x18x21x24 : Enough [10,18,21,24] 57 := by
  intro F hf
  have s10 : Size F 10 := hf 10 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  have s21 : Size F 21 := hf 21 (by decide)
  have s24 : Size F 24 := hf 24 (by decide)
  refine fork s18 s24 (top s18 s24) 3 (by decide) (fun _e18x24 => ?_) (fun _u18x24 => ?_)
  · exact finish (raise s10 (raise s21 (raise s18 (one s24) (contact _e18x24.up) (by decide)) ((duo7x18x24 s18 s24 (_e18x24.down 6 (by decide))).cap s21 (by decide)) (by decide)) (together (together (contact (top s10 s18)) (contact (top s10 s21))) (contact (top s10 s24))) (by decide)) (by decide)
  · exact finish (raise s10 (raise s18 (raise s21 (one s24) (contact (top s21 s24)) (by decide)) (together (contact (top s18 s21)) (contact _u18x24)) (by decide)) (together (together (contact (top s10 s18)) (contact (top s10 s21))) (contact (top s10 s24))) (by decide)) (by decide)

theorem coversRow10x21x24x36 : Enough [10,21,24,36] 69 := by
  intro F hf
  have s10 : Size F 10 := hf 10 (by decide)
  have s21 : Size F 21 := hf 21 (by decide)
  have s24 : Size F 24 := hf 24 (by decide)
  have s36 : Size F 36 := hf 36 (by decide)
  refine fork s24 s36 (top s24 s36) 6 (by decide) (fun _e24x36 => ?_) (fun _u24x36 => ?_)
  · exact finish (raise s10 (raise s21 (raise s24 (one s36) (contact _e24x36.up) (by decide)) ((duo7x24x36 s36 s24 (_e24x36.flip.down 12 (by decide))).cap s21 (by decide)) (by decide)) (together ((duo5x24x36 s36 s24 (_e24x36.flip.down 12 (by decide))).cap s10 (by decide)) (contact (top s10 s21))) (by decide)) (by decide)
  · exact finish (raise s10 (raise s21 (raise s24 (one s36) (contact _u24x36) (by decide)) (together (contact (top s21 s24)) (contact (top s21 s36))) (by decide)) (together (together (contact (top s10 s21)) (contact (top s10 s24))) (contact (top s10 s36))) (by decide)) (by decide)


end HerzogSchonheim.Exponents.Alt7.Costs
