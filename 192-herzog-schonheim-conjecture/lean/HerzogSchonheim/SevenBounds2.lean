module

public import HerzogSchonheim.SevenUse

/-! # Union bounds for the exceptional families, part 2 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem coversRow7x8x12x18 : Enough [7,8,12,18] 33 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  refine fork s12 s18 (top s12 s18) 3 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
  · refine fork s8 s12 (top s8 s12) 2 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
    · exact finish (raise s7 (raise s8 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (rebate _e8x12.up (top s8 s18) (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (by decide)) (together ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).cap s7 (by decide)) (contact (top s7 s18))) (by decide)) (by decide)
    · exact finish (raise s7 (raise s8 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _u8x12) (contact (top s8 s18))) (by decide)) (together ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).cap s7 (by decide)) (contact (top s7 s8))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s8 (raise s12 (one s18) (contact _u12x18) (by decide)) (together (contact (top s8 s12)) (contact (top s8 s18))) (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s12))) (contact (top s7 s18))) (by decide)) (by decide)

theorem coversRow7x9x12x20 : Enough [7,9,12,20] 39 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s9 : Size F 9 := hf 9 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  have s20 : Size F 20 := hf 20 (by decide)
  refine fork s12 s20 (top s12 s20) 2 (by decide) (fun _e12x20 => ?_) (fun _u12x20 => ?_)
  · refine fork s9 s12 (top s9 s12) 1 (by decide) (fun _e9x12 => ?_) (fun _u9x12 => ?_)
    · exact finish (raise s7 (raise s9 (raise s12 (one s20) (contact _e12x20.up) (by decide)) (rebate _e9x12.up (top s9 s20) (forced s12 _e9x12.flip _e12x20 1 (by decide)).swap) (by decide)) (together ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).cap s7 (by decide)) (contact (top s7 s20))) (by decide)) (by decide)
    · exact finish (raise s7 (raise s9 (raise s12 (one s20) (contact _e12x20.up) (by decide)) (together (contact _u9x12) (contact (top s9 s20))) (by decide)) (together (together (contact (top s7 s9)) (contact (top s7 s12))) (contact (top s7 s20))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s9 (raise s12 (one s20) (contact _u12x20) (by decide)) (together (contact (top s9 s12)) (contact (top s9 s20))) (by decide)) (together (together (contact (top s7 s9)) (contact (top s7 s12))) (contact (top s7 s20))) (by decide)) (by decide)

theorem coversRow7x10x12x18 : Enough [7,10,12,18] 35 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  refine fork s12 s18 (top s12 s18) 3 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
  · exact finish (raise s7 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).cap s7 (by decide)) (contact (top s7 s10))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s10 (raise s12 (one s18) (contact _u12x18) (by decide)) (together (contact (top s10 s12)) (contact (top s10 s18))) (by decide)) (together (together (contact (top s7 s10)) (contact (top s7 s12))) (contact (top s7 s18))) (by decide)) (by decide)

theorem coversRow7x10x18x24 : Enough [7,10,18,24] 47 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  have s24 : Size F 24 := hf 24 (by decide)
  refine fork s18 s24 (top s18 s24) 3 (by decide) (fun _e18x24 => ?_) (fun _u18x24 => ?_)
  · exact finish (raise s7 (raise s10 (raise s18 (one s24) (contact _e18x24.up) (by decide)) (together (contact (top s10 s18)) (contact (top s10 s24))) (by decide)) (together ((duo7x18x24 s18 s24 (_e18x24.down 6 (by decide))).cap s7 (by decide)) (contact (top s7 s10))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s10 (raise s18 (one s24) (contact _u18x24) (by decide)) (together (contact (top s10 s18)) (contact (top s10 s24))) (by decide)) (together (together (contact (top s7 s10)) (contact (top s7 s18))) (contact (top s7 s24))) (by decide)) (by decide)

theorem coversRow7x10x24x36 : Enough [7,10,24,36] 59 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  have s24 : Size F 24 := hf 24 (by decide)
  have s36 : Size F 36 := hf 36 (by decide)
  refine fork s24 s36 (top s24 s36) 6 (by decide) (fun _e24x36 => ?_) (fun _u24x36 => ?_)
  · exact finish (raise s7 (raise s10 (raise s24 (one s36) (contact _e24x36.up) (by decide)) ((duo5x24x36 s36 s24 (_e24x36.flip.down 12 (by decide))).cap s10 (by decide)) (by decide)) (together ((duo7x24x36 s36 s24 (_e24x36.flip.down 12 (by decide))).cap s7 (by decide)) (contact (top s7 s10))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s10 (raise s24 (one s36) (contact _u24x36) (by decide)) (together (contact (top s10 s24)) (contact (top s10 s36))) (by decide)) (together (together (contact (top s7 s10)) (contact (top s7 s24))) (contact (top s7 s36))) (by decide)) (by decide)


end HerzogSchonheim.Exponents.Alt7.Costs
