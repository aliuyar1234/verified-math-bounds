module

public import HerzogSchonheim.SevenUse

/-! # Union bounds for the exceptional families, part 1 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem coversRow6x7x8x10 : Enough [6,7,8,10] 23 := by
  intro F hf
  have s6 : Size F 6 := hf 6 (by decide)
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  refine fork s6 s8 (top s6 s8) 1 (by decide) (fun _e6x8 => ?_) (fun _u6x8 => ?_)
  · refine fork s6 s10 (top s6 s10) 1 (by decide) (fun _e6x10 => ?_) (fun _u6x10 => ?_)
    · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
      · exact finish (raise s7 (raise s6 (raise s8 (one s10) (contact _e8x10.up) (by decide)) (together (contact _e6x8.up) (contact _e6x10.up)) (by decide)) ((deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).cap s7 (by decide)) (by decide)) (by decide)
      · exact finish (raise s6 (raise s7 (raise s8 (one s10) (contact _u8x10) (by decide)) (together (contact (top s7 s8)) (contact (top s7 s10))) (by decide)) (together (together (contact (top s6 s7)) (contact _e6x8.up)) (contact _e6x10.up)) (by decide)) (by decide)
    · exact finish (raise s6 (raise s7 (raise s8 (one s10) (contact (top s8 s10)) (by decide)) (together (contact (top s7 s8)) (contact (top s7 s10))) (by decide)) (together (together (contact (top s6 s7)) (contact _e6x8.up)) (contact _u6x10)) (by decide)) (by decide)
  · exact finish (raise s6 (raise s7 (raise s8 (one s10) (contact (top s8 s10)) (by decide)) (together (contact (top s7 s8)) (contact (top s7 s10))) (by decide)) (together (together (contact (top s6 s7)) (contact _u6x8)) (contact (top s6 s10))) (by decide)) (by decide)

theorem coversRow7x8x9x12 : Enough [7,8,9,12] 27 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s9 : Size F 9 := hf 9 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  refine fork s8 s12 (top s8 s12) 2 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
  · refine fork s9 s12 (top s9 s12) 1 (by decide) (fun _e9x12 => ?_) (fun _u9x12 => ?_)
    · exact finish (raise s7 (raise s8 (raise s9 (one s12) (contact _e9x12.up) (by decide)) (rebate (top s8 s9) _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (by decide)) (together ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).cap s7 (by decide)) (contact (top s7 s9))) (by decide)) (by decide)
    · exact finish (raise s7 (raise s8 (raise s9 (one s12) (contact _u9x12) (by decide)) (together (contact (top s8 s9)) (contact _e8x12.up)) (by decide)) (together ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).cap s7 (by decide)) (contact (top s7 s9))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s8 (raise s9 (one s12) (contact (top s9 s12)) (by decide)) (together (contact (top s8 s9)) (contact _u8x12)) (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s9))) (contact (top s7 s12))) (by decide)) (by decide)

theorem coversRow7x8x10x12 : Enough [7,8,10,12] 27 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  refine fork s8 s12 (top s8 s12) 2 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
  · exact finish (raise s7 (raise s8 (raise s10 (one s12) (contact (top s10 s12)) (by decide)) (together (contact (top s8 s10)) (contact _e8x12.up)) (by decide)) (together ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).cap s7 (by decide)) (contact (top s7 s10))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s8 (raise s10 (one s12) (contact (top s10 s12)) (by decide)) (together (contact (top s8 s10)) (contact _u8x12)) (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (contact (top s7 s12))) (by decide)) (by decide)

theorem coversRow7x8x10x18 : Enough [7,8,10,18] 35 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
  · refine fork s8 s18 (top s8 s18) 1 (by decide) (fun _e8x18 => ?_) (fun _u8x18 => ?_)
    · refine fork s10 s18 (top s10 s18) 1 (by decide) (fun _e10x18 => ?_) (fun _u10x18 => ?_)
      · exact finish (raise s7 (raise s8 (raise s10 (one s18) (contact _e10x18.up) (by decide)) (together (contact _e8x10.up) (contact _e8x18.up)) (by decide)) ((deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).cap s7 (by decide)) (by decide)) (by decide)
      · exact finish (raise s7 (raise s8 (raise s10 (one s18) (contact _u10x18) (by decide)) (together (contact _e8x10.up) (contact _e8x18.up)) (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (contact (top s7 s18))) (by decide)) (by decide)
    · exact finish (raise s7 (raise s8 (raise s10 (one s18) (contact (top s10 s18)) (by decide)) (together (contact _e8x10.up) (contact _u8x18)) (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (contact (top s7 s18))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s8 (raise s10 (one s18) (contact (top s10 s18)) (by decide)) (together (contact _u8x10) (contact (top s8 s18))) (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (contact (top s7 s18))) (by decide)) (by decide)

theorem coversRow7x8x10x36 : Enough [7,8,10,36] 51 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  have s36 : Size F 36 := hf 36 (by decide)
  refine fork s8 s36 (top s8 s36) 2 (by decide) (fun _e8x36 => ?_) (fun _u8x36 => ?_)
  · exact finish (raise s7 (raise s8 (raise s10 (one s36) (contact (top s10 s36)) (by decide)) (together (contact (top s8 s10)) (contact _e8x36.up)) (by decide)) (together ((duo7x8x36 s8 s36 (_e8x36.down 4 (by decide))).cap s7 (by decide)) (contact (top s7 s10))) (by decide)) (by decide)
  · exact finish (raise s7 (raise s8 (raise s10 (one s36) (contact (top s10 s36)) (by decide)) (together (contact (top s8 s10)) (contact _u8x36)) (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (contact (top s7 s36))) (by decide)) (by decide)


end HerzogSchonheim.Exponents.Alt7.Costs
