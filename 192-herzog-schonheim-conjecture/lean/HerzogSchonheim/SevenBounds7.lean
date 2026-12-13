module

public import HerzogSchonheim.SevenUse

/-! # Union bounds for the exceptional families, part 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem coversRow6x7x8x9x10 : Enough [6,7,8,9,10] 29 := by
  intro F hf
  have s6 : Size F 6 := hf 6 (by decide)
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s9 : Size F 9 := hf 9 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  refine fork s6 s9 (top s6 s9) 1 (by decide) (fun _e6x9 => ?_) (fun _u6x9 => ?_)
  · refine fork s6 s8 (top s6 s8) 1 (by decide) (fun _e6x8 => ?_) (fun _u6x8 => ?_)
    · refine fork s6 s10 (top s6 s10) 1 (by decide) (fun _e6x10 => ?_) (fun _u6x10 => ?_)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
          · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
            · refine finish (improve (n := 29) s7 (widen (raise s8 (raise s6 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (by decide)) (together (rebate _e6x8.flip.up _e8x9.up (forced s6 _e6x8 _e6x9 1 (by decide)).swap) (contact _e8x10.up)) (by decide)) [6,8,9,10] (by decide)) (by decide) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).sub [6,8,9,10] (by decide)) ?_) (by decide)
              intro _short
              refine four_ban ?_ ?_ ?_ ?_
              · exact ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).sub [6,8,9] (by decide)
              · exact (deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).sub [6,8,10] (by decide)
              · exact ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s10 (by decide)).sub [6,9,10] (by decide)
              · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
            · exact finish (raise s7 (widen (raise s8 (raise s6 (raise s9 (one s10) (contact _u9x10) (by decide)) (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (by decide)) (together (rebate _e6x8.flip.up _e8x9.up (forced s6 _e6x8 _e6x9 1 (by decide)).swap) (contact _e8x10.up)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s8 (raise s6 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (by decide)) (together (rebate _e6x8.flip.up _u8x9 (forced s6 _e6x8 _e6x9 1 (by decide)).swap) (contact _e8x10.up)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s8 (raise s6 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (by decide)) (together (rebate _e6x8.flip.up (top s8 s9) (forced s6 _e6x8 _e6x9 1 (by decide)).swap) (contact _u8x10)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s6 s10 _u6x10 0 (by decide) (fun _e6x10 => ?_) (fun _u6x10 => ?_)
          · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
            · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
              · refine finish (improve (n := 29) s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (rebate _e6x8.up _e6x9.up (forced s6 _e6x8 _e6x9 1 (by decide))) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (by decide) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).sub [6,8,9,10] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · exact ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).sub [6,8,9] (by decide)
                · exact (deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).sub [6,8,10] (by decide)
                · exact ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s10 (by decide)).sub [6,9,10] (by decide)
                · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
              · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _u9x10) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (rebate _e6x8.up _e6x9.up (forced s6 _e6x8 _e6x9 1 (by decide))) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact _u8x9) (contact _e8x10.up)) (by decide)) (together (rebate _e6x8.up _e6x9.up (forced s6 _e6x8 _e6x9 1 (by decide))) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (rebate _e6x8.up _e6x9.up (forced s6 _e6x8 _e6x9 1 (by decide))) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _u8x10)) (by decide)) (together (rebate _e6x8.up _e6x9.up (forced s6 _e6x8 _e6x9 1 (by decide))) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
    · refine fork s6 s10 (top s6 s10) 1 (by decide) (fun _e6x10 => ?_) (fun _u6x10 => ?_)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s6 s8 _u6x8 0 (by decide) (fun _e6x8 => ?_) (fun _u6x8 => ?_)
          · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
            · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
              · refine finish (improve (n := 29) s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (contact _e6x8.up)) (by decide)) [6,8,9,10] (by decide)) (by decide) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).sub [6,8,9,10] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · exact ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).sub [6,8,9] (by decide)
                · refine ((joint7x10x8x6 s10 s8 s6 (_e8x10.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide)) (_e6x8.flip.down 1 (by decide))).ban s10 s8 s6 (by decide) ?_).sub [6,8,10] (by decide)
                  intro _point
                  exact against (raise s8 (raise s6 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (by decide)) (together (rebate _e6x8.flip.up _e8x10.up _point.swap.last) (contact _e8x9.up)) (by decide)) _short (by decide)
                · exact ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s10 (by decide)).sub [6,9,10] (by decide)
                · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
              · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _u9x10) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (contact _e6x8.up)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact _u8x9) (contact _e8x10.up)) (by decide)) (together (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (contact _e6x8.up)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (contact _u6x8)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _u8x10)) (by decide)) (together (rebate _e6x9.up _e6x10.up (forced s6 _e6x9 _e6x10 1 (by decide))) (contact _u6x8)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s6 s8 _u6x8 0 (by decide) (fun _e6x8 => ?_) (fun _u6x8 => ?_)
          · refine fork s6 s10 _u6x10 0 (by decide) (fun _e6x10 => ?_) (fun _u6x10 => ?_)
            · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
              · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
                · refine finish (improve (n := 29) s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (by decide) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).sub [6,8,9,10] (by decide)) ?_) (by decide)
                  intro _short
                  refine four_ban ?_ ?_ ?_ ?_
                  · exact ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).sub [6,8,9] (by decide)
                  · refine ((joint7x10x8x6 s10 s8 s6 (_e8x10.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide)) (_e6x8.flip.down 1 (by decide))).ban s10 s8 s6 (by decide) ?_).sub [6,8,10] (by decide)
                    intro _point
                    exact against (raise s6 (raise s8 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (rebate _e6x8.up _e6x10.up _point.swap.last.swap) (contact _e6x9.up)) (by decide)) _short (by decide)
                  · exact ((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s10 (by decide)).sub [6,9,10] (by decide)
                  · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
                · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _u9x10) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
              · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact _u8x9) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (together (contact _u6x8) (contact _e6x9.up)) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _u8x10)) (by decide)) (together (together (contact _u6x8) (contact _e6x9.up)) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) ((((duo7x6x9 s6 s9 (_e6x9.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
  · refine fork s6 s8 (top s6 s8) 1 (by decide) (fun _e6x8 => ?_) (fun _u6x8 => ?_)
    · refine fork s6 s10 (top s6 s10) 1 (by decide) (fun _e6x10 => ?_) (fun _u6x10 => ?_)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s6 s9 _u6x9 0 (by decide) (fun _e6x9 => ?_) (fun _u6x9 => ?_)
          · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
            · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
              · refine finish (improve (n := 29) s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (by decide) (((deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).more s9 (by decide)).sub [6,8,9,10] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · refine ((joint7x8x6x9 s8 s6 s9 (_e6x8.flip.down 2 (by decide)) (_e8x9.down 1 (by decide)) (_e6x9.down 1 (by decide))).ban s8 s6 s9 (by decide) ?_).sub [6,8,9] (by decide)
                  intro _point
                  exact against (raise s6 (raise s8 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (rebate _e6x8.up _e6x9.up _point.swap) (contact _e6x10.up)) (by decide)) _short (by decide)
                · exact (deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).sub [6,8,10] (by decide)
                · refine ((joint7x10x6x9 s10 s6 s9 (_e6x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e6x9.down 1 (by decide))).ban s10 s6 s9 (by decide) ?_).sub [6,9,10] (by decide)
                  intro _point
                  exact against (raise s6 (raise s8 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (rebate _e6x9.up _e6x10.up _point.swap.last) (contact _e6x8.up)) (by decide)) _short (by decide)
                · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
              · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _u9x10) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (((deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).more s9 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact _u8x9) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (((deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).more s9 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _u6x9)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (((deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).more s9 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · refine fork s6 s9 _u6x9 0 (by decide) (fun _e6x9 => ?_) (fun _u6x9 => ?_)
          · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
            · refine fork s8 s10 _u8x10 0 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
              · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (((deny7x6x10x8 s6 s10 s8 (_e6x10.down 2 (by decide)) (_e6x8.down 2 (by decide)) (_e8x10.flip.down 1 (by decide))).more s9 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
              · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact _e8x9.up) (contact _u8x10)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact _u8x9) (contact _u8x10)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _u8x10)) (by decide)) (together (together (contact _e6x8.up) (contact _u6x9)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s6 s9 _u6x9 0 (by decide) (fun _e6x9 => ?_) (fun _u6x9 => ?_)
          · refine fork s6 s10 _u6x10 0 (by decide) (fun _e6x10 => ?_) (fun _u6x10 => ?_)
            · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (((deny7x8x10x6 s8 s10 s6 (_e8x10.down 2 (by decide)) (_e6x8.flip.down 2 (by decide)) (_e6x10.flip.down 1 (by decide))).more s9 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _u6x9)) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _u8x10)) (by decide)) (together (together (contact _e6x8.up) (contact _u6x9)) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
    · refine fork s6 s10 (top s6 s10) 1 (by decide) (fun _e6x10 => ?_) (fun _u6x10 => ?_)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s6 s8 _u6x8 0 (by decide) (fun _e6x8 => ?_) (fun _u6x8 => ?_)
          · refine fork s6 s9 _u6x9 0 (by decide) (fun _e6x9 => ?_) (fun _u6x9 => ?_)
            · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
              · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
                · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _e9x10.up) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (((deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).more s6 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
                · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact _u9x10) (by decide)) (together (contact _e8x9.up) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
              · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact _u8x9) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _e6x9.up)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (together (contact _e6x8.up) (contact _u6x9)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _e8x10.up)) (by decide)) (together (together (contact _u6x8) (contact _u6x9)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact _u8x10)) (by decide)) (together (together (contact _u6x8) (contact _u6x9)) (contact _e6x10.up)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)
      · exact finish (raise s7 (widen (raise s6 (raise s8 (raise s9 (one s10) (contact (top s9 s10)) (by decide)) (together (contact (top s8 s9)) (contact (top s8 s10))) (by decide)) (together (together (contact _u6x8) (contact _u6x9)) (contact _u6x10)) (by decide)) [6,8,9,10] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s6)) (contact (top s7 s9)))) (by decide)) (by decide)


end HerzogSchonheim.Exponents.Alt7.Costs
