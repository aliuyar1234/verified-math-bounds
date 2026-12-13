module

public import HerzogSchonheim.SevenUse

/-! # Union bounds for the exceptional families, part 5 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem coversRow12x18x20x21 : Enough [12,18,20,21] 55 := by
  intro F hf
  have s12 : Size F 12 := hf 12 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  have s20 : Size F 20 := hf 20 (by decide)
  have s21 : Size F 21 := hf 21 (by decide)
  refine fork s12 s18 (top s12 s18) 3 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
  · exact finish (raise s20 (raise s21 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).cap s21 (by decide)) (by decide)) (together ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s20 (by decide)) (contact (top s20 s21))) (by decide)) (by decide)
  · exact finish (raise s12 (raise s18 (raise s20 (one s21) (contact (top s20 s21)) (by decide)) (together (contact (top s18 s20)) (contact (top s18 s21))) (by decide)) (together (together (contact _u12x18) (contact (top s12 s20))) (contact (top s12 s21))) (by decide)) (by decide)

theorem coversRow20x21x24x36 : Enough [20,21,24,36] 75 := by
  intro F hf
  have s20 : Size F 20 := hf 20 (by decide)
  have s21 : Size F 21 := hf 21 (by decide)
  have s24 : Size F 24 := hf 24 (by decide)
  have s36 : Size F 36 := hf 36 (by decide)
  refine fork s24 s36 (top s24 s36) 6 (by decide) (fun _e24x36 => ?_) (fun _u24x36 => ?_)
  · exact finish (raise s20 (raise s21 (raise s24 (one s36) (contact _e24x36.up) (by decide)) ((duo7x24x36 s36 s24 (_e24x36.flip.down 12 (by decide))).cap s21 (by decide)) (by decide)) (together ((duo5x24x36 s36 s24 (_e24x36.flip.down 12 (by decide))).cap s20 (by decide)) (contact (top s20 s21))) (by decide)) (by decide)
  · exact finish (raise s20 (raise s21 (raise s24 (one s36) (contact _u24x36) (by decide)) (together (contact (top s21 s24)) (contact (top s21 s36))) (by decide)) (together (together (contact (top s20 s21)) (contact (top s20 s24))) (contact (top s20 s36))) (by decide)) (by decide)

theorem coversRow4x5x6x7x9 : Enough [4,5,6,7,9] 21 := by
  intro F hf
  have s4 : Size F 4 := hf 4 (by decide)
  have s5 : Size F 5 := hf 5 (by decide)
  have s6 : Size F 6 := hf 6 (by decide)
  have s7 : Size F 7 := hf 7 (by decide)
  have s9 : Size F 9 := hf 9 (by decide)
  refine fork s6 s9 (top s6 s9) 1 (by decide) (fun _e6x9 => ?_) (fun _u6x9 => ?_)
  · exact finish (raise s5 (raise s7 (raise s6 (one s9) (contact _e6x9.up) (by decide)) ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).cap s7 (by decide)) (by decide)) (together ((duo5x6x9 s6 s9 (_e6x9.down 3 (by decide))).cap s5 (by decide)) (contact (top s5 s7))) (by decide)) (by decide)
  · exact finish (raise s5 (raise s6 (raise s7 (one s9) (contact (top s7 s9)) (by decide)) (together (contact (top s6 s7)) (contact _u6x9)) (by decide)) (together (together (contact (top s5 s6)) (contact (top s5 s7))) (contact (top s5 s9))) (by decide)) (by decide)

theorem coversRow5x6x7x8x9 : Enough [5,6,7,8,9] 25 := by
  intro F hf
  have s5 : Size F 5 := hf 5 (by decide)
  have s6 : Size F 6 := hf 6 (by decide)
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s9 : Size F 9 := hf 9 (by decide)
  refine fork s6 s9 (top s6 s9) 1 (by decide) (fun _e6x9 => ?_) (fun _u6x9 => ?_)
  · refine fork s6 s8 (top s6 s8) 1 (by decide) (fun _e6x8 => ?_) (fun _u6x8 => ?_)
    · exact finish (raise s5 (raise s7 (raise s6 (raise s8 (one s9) (contact (top s8 s9)) (by decide)) (rebate _e6x8.up _e6x9.up (forced s6 _e6x8 _e6x9 1 (by decide))) (by decide)) (together ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).cap s7 (by decide)) (contact (top s7 s8))) (by decide)) (together ((duo5x6x9 s6 s9 (_e6x9.down 3 (by decide))).cap s5 (by decide)) (together (contact (top s5 s7)) (contact (top s5 s8)))) (by decide)) (by decide)
    · exact finish (raise s5 (raise s7 (raise s6 (raise s8 (one s9) (contact (top s8 s9)) (by decide)) (together (contact _u6x8) (contact _e6x9.up)) (by decide)) (together ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).cap s7 (by decide)) (contact (top s7 s8))) (by decide)) (together ((duo5x6x9 s6 s9 (_e6x9.down 3 (by decide))).cap s5 (by decide)) (together (contact (top s5 s7)) (contact (top s5 s8)))) (by decide)) (by decide)
  · refine fork s6 s8 (top s6 s8) 1 (by decide) (fun _e6x8 => ?_) (fun _u6x8 => ?_)
    · refine fork s5 s6 (top s5 s6) 0 (by decide) (fun _e5x6 => ?_) (fun _u5x6 => ?_)
      · refine fork s5 s8 (top s5 s8) 0 (by decide) (fun _e5x8 => ?_) (fun _u5x8 => ?_)
        · exact finish (raise s7 (raise s5 (raise s6 (raise s8 (one s9) (contact (top s8 s9)) (by decide)) (together (contact _e6x8.up) (contact _u6x9)) (by decide)) (together (together (contact _e5x6.up) (contact _e5x8.up)) (contact (top s5 s9))) (by decide)) (together ((deny7x8x6x5 s8 s6 s5 (_e6x8.flip.down 2 (by decide)) (_e5x8.flip.down 1 (by decide)) (_e5x6.flip.down 1 (by decide))).cap s7 (by decide)) (contact (top s7 s9))) (by decide)) (by decide)
        · exact finish (raise s5 (raise s6 (raise s7 (raise s8 (one s9) (contact (top s8 s9)) (by decide)) (together (contact (top s7 s8)) (contact (top s7 s9))) (by decide)) (together (together (contact (top s6 s7)) (contact _e6x8.up)) (contact _u6x9)) (by decide)) (together (together (together (contact _e5x6.up) (contact (top s5 s7))) (contact _u5x8)) (contact (top s5 s9))) (by decide)) (by decide)
      · exact finish (raise s5 (raise s6 (raise s7 (raise s8 (one s9) (contact (top s8 s9)) (by decide)) (together (contact (top s7 s8)) (contact (top s7 s9))) (by decide)) (together (together (contact (top s6 s7)) (contact _e6x8.up)) (contact _u6x9)) (by decide)) (together (together (together (contact _u5x6) (contact (top s5 s7))) (contact (top s5 s8))) (contact (top s5 s9))) (by decide)) (by decide)
    · exact finish (raise s5 (raise s6 (raise s7 (raise s8 (one s9) (contact (top s8 s9)) (by decide)) (together (contact (top s7 s8)) (contact (top s7 s9))) (by decide)) (together (together (contact (top s6 s7)) (contact _u6x8)) (contact _u6x9)) (by decide)) (together (together (together (contact (top s5 s6)) (contact (top s5 s7))) (contact (top s5 s8))) (contact (top s5 s9))) (by decide)) (by decide)

theorem coversRow5x7x8x9x12 : Enough [5,7,8,9,12] 29 := by
  intro F hf
  have s5 : Size F 5 := hf 5 (by decide)
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s9 : Size F 9 := hf 9 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  refine fork s8 s12 (top s8 s12) 2 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
  · refine fork s9 s12 (top s9 s12) 1 (by decide) (fun _e9x12 => ?_) (fun _u9x12 => ?_)
    · exact finish (raise s5 (raise s7 (raise s8 (raise s9 (one s12) (contact _e9x12.up) (by decide)) (rebate (top s8 s9) _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (by decide)) (together ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).cap s7 (by decide)) (contact (top s7 s9))) (by decide)) (together ((deny5x9x12x8 s9 s12 s8 (_e9x12.down 3 (by decide)) (zero F 9 8) (_e8x12.flip.down 4 (by decide))).cap s5 (by decide)) (contact (top s5 s7))) (by decide)) (by decide)
    · exact finish (raise s5 (raise s7 (raise s8 (raise s9 (one s12) (contact _u9x12) (by decide)) (together (contact (top s8 s9)) (contact _e8x12.up)) (by decide)) (together ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).cap s7 (by decide)) (contact (top s7 s9))) (by decide)) (together (together (together (contact (top s5 s7)) (contact (top s5 s8))) (contact (top s5 s9))) (contact (top s5 s12))) (by decide)) (by decide)
  · refine fork s9 s12 (top s9 s12) 1 (by decide) (fun _e9x12 => ?_) (fun _u9x12 => ?_)
    · exact finish (raise s5 (raise s7 (raise s8 (raise s9 (one s12) (contact _e9x12.up) (by decide)) (together (contact (top s8 s9)) (contact _u8x12)) (by decide)) (together ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).cap s7 (by decide)) (contact (top s7 s8))) (by decide)) (together (together (together (contact (top s5 s7)) (contact (top s5 s8))) (contact (top s5 s9))) (contact (top s5 s12))) (by decide)) (by decide)
    · exact finish (raise s5 (raise s7 (raise s8 (raise s9 (one s12) (contact _u9x12) (by decide)) (together (contact (top s8 s9)) (contact _u8x12)) (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s9))) (contact (top s7 s12))) (by decide)) (together (together (together (contact (top s5 s7)) (contact (top s5 s8))) (contact (top s5 s9))) (contact (top s5 s12))) (by decide)) (by decide)


end HerzogSchonheim.Exponents.Alt7.Costs
