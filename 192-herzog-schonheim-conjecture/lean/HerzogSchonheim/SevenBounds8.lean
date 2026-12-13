module

public import HerzogSchonheim.SevenUse

/-! # Union bounds for the exceptional families, part 8 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem coversRow7x8x9x10x12 : Enough [7,8,9,10,12] 33 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s9 : Size F 9 := hf 9 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  refine fork s8 s12 (top s8 s12) 2 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
  · refine fork s9 s12 (top s9 s12) 1 (by decide) (fun _e9x12 => ?_) (fun _u9x12 => ?_)
    · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
      · refine fork s10 s12 (top s10 s12) 1 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
        · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
          · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
            · refine finish (improve (n := 33) s7 (widen (raise s10 (raise s8 (raise s9 (one s12) (contact _e9x12.up) (by decide)) (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (by decide)) ((deny5x9x12x8 s9 s12 s8 (_e9x12.down 3 (by decide)) (zero F 9 8) (_e8x12.flip.down 4 (by decide))).cap s10 (by decide)) (by decide)) [8,9,10,12] (by decide)) (by decide) (((deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).more s12 (by decide)).sub [8,9,10,12] (by decide)) ?_) (by decide)
              intro _short
              refine four_ban ?_ ?_ ?_ ?_
              · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).sub [8,9,12] (by decide)
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
              · exact ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s10 (by decide)).sub [9,10,12] (by decide)
            · refine finish (improve (n := 33) s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _u9x10) (contact _e9x12.up)) (by decide)) (together (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _e8x10.up)) (by decide)) [8,9,10,12] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).sub [8,9,10,12] (by decide)) ?_) (by decide)
              intro _short
              refine four_ban ?_ ?_ ?_ ?_
              · refine ((linked7x8x10x9 s8 s10 s9 s12 (_e8x10.down 2 (by decide)) (_e8x9.down 1 (by decide)) (zero F 10 9) (_e8x12.down 4 (by decide)) (_e10x12.down 2 (by decide)) (_e9x12.down 3 (by decide))).ban s8 s10 s9 (by decide) ?_).sub [8,9,10] (by decide)
                intro _point
                exact against (raise s10 (raise s8 (raise s9 (one s12) (contact _e9x12.up) (by decide)) (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (by decide)) (together (rebate _e8x10.flip.up _u9x10.flip _point.swap) (contact _e10x12.up)) (by decide)) _short (by decide)
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).sub [8,9,12] (by decide)
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
              · exact ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s10 (by decide)).sub [9,10,12] (by decide)
          · exact finish (raise s7 (widen (raise s10 (raise s8 (raise s9 (one s12) (contact _e9x12.up) (by decide)) (rebate _u8x9 _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (by decide)) ((deny5x9x12x8 s9 s12 s8 (_e9x12.down 3 (by decide)) (zero F 9 8) (_e8x12.flip.down 4 (by decide))).cap s10 (by decide)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
          · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
            · refine finish (improve (n := 33) s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _u10x12) (by decide)) (together (contact _e9x10.up) (contact _e9x12.up)) (by decide)) (together (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _e8x10.up)) (by decide)) [8,9,10,12] (by decide)) (by decide) (((deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).more s12 (by decide)).sub [8,9,10,12] (by decide)) ?_) (by decide)
              intro _short
              refine four_ban ?_ ?_ ?_ ?_
              · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).sub [8,9,12] (by decide)
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
              · exact ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s10 (by decide)).sub [9,10,12] (by decide)
            · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _u10x12) (by decide)) (together (contact _u9x10) (contact _e9x12.up)) (by decide)) (together (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _e8x10.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _u10x12) (by decide)) (together (contact (top s9 s10)) (contact _e9x12.up)) (by decide)) (together (rebate _u8x9 _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _e8x10.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · refine fork s10 s12 (top s10 s12) 1 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
        · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
          · refine fork s8 s10 _u8x10 0 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
            · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
              · refine finish (improve (n := 33) s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _e9x10.up) (contact _e9x12.up)) (by decide)) (together (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _e8x10.up)) (by decide)) [8,9,10,12] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).sub [8,9,10,12] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · refine ((linked7x9x10x8 s9 s10 s8 s12 (_e9x10.down 1 (by decide)) (_e8x9.flip.down 1 (by decide)) (_e8x10.flip.down 1 (by decide)) (_e9x12.down 3 (by decide)) (_e10x12.down 2 (by decide)) (_e8x12.down 4 (by decide))).ban s9 s10 s8 (by decide) ?_).sub [8,9,10] (by decide)
                  intro _point
                  exact against (raise s10 (raise s8 (raise s9 (one s12) (contact _e9x12.up) (by decide)) (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (by decide)) (together (rebate _e8x10.flip.up _e9x10.flip.up _point.swap.last) (contact _e10x12.up)) (by decide)) _short (by decide)
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).sub [8,9,12] (by decide)
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
                · exact ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s10 (by decide)).sub [9,10,12] (by decide)
              · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _u9x10) (contact _e9x12.up)) (by decide)) (together (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _e8x10.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact (top s9 s10)) (contact _e9x12.up)) (by decide)) (together (rebate _e8x9.up _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _u8x10)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact (top s9 s10)) (contact _e9x12.up)) (by decide)) (together (rebate _u8x9 _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _u8x10)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _u10x12) (by decide)) (together (contact (top s9 s10)) (contact _e9x12.up)) (by decide)) (together (rebate (top s8 s9) _e8x12.up (forced s12 _e8x12.flip _e9x12.flip 1 (by decide)).swap.last) (contact _u8x10)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
    · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
      · refine fork s10 s12 (top s10 s12) 1 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
        · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
          · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
            · refine fork s9 s12 _u9x12 0 (by decide) (fun _e9x12 => ?_) (fun _u9x12 => ?_)
              · refine finish (improve (n := 33) s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _e9x10.up) (contact _e9x12.up)) (by decide)) (together (together (contact _e8x9.up) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) (by decide) (((deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).more s12 (by decide)).sub [8,9,10,12] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).sub [8,9,12] (by decide)
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
                · refine ((joint7x10x12x9 s10 s12 s9 (_e10x12.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e9x12.flip.down 1 (by decide))).ban s10 s12 s9 (by decide) ?_).sub [9,10,12] (by decide)
                  intro _point
                  exact against (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (rebate _e9x10.up _e9x12.up _point.last.swap) (by decide)) (together (together (contact _e8x9.up) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) _short (by decide)
              · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _e9x10.up) (contact _u9x12)) (by decide)) (together (together (contact _e8x9.up) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) (((deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).more s12 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _u9x10) (contact _u9x12)) (by decide)) (together (together (contact _e8x9.up) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact (top s9 s10)) (contact _u9x12)) (by decide)) (together (together (contact _u8x9) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _u10x12) (by decide)) (together (contact (top s9 s10)) (contact _u9x12)) (by decide)) (together (together (contact (top s8 s9)) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact (top s10 s12)) (by decide)) (together (contact (top s9 s10)) (contact _u9x12)) (by decide)) (together (together (contact (top s8 s9)) (contact _u8x10)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s9 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
  · refine fork s9 s12 (top s9 s12) 1 (by decide) (fun _e9x12 => ?_) (fun _u9x12 => ?_)
    · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
      · refine fork s8 s12 _u8x12 1 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
        · refine fork s10 s12 (top s10 s12) 1 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
          · refine fork s8 s9 (top s8 s9) 0 (by decide) (fun _e8x9 => ?_) (fun _u8x9 => ?_)
            · refine fork s9 s10 (top s9 s10) 0 (by decide) (fun _e9x10 => ?_) (fun _u9x10 => ?_)
              · refine finish (improve (n := 33) s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _e9x10.up) (contact _e9x12.up)) (by decide)) (together (together (contact _e8x9.up) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) (by decide) (((deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).more s12 (by decide)).sub [8,9,10,12] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · exact (deny7x10x8x9 s10 s8 s9 (_e8x10.flip.down 2 (by decide)) (_e9x10.flip.down 1 (by decide)) (_e8x9.down 1 (by decide))).sub [8,9,10] (by decide)
                · exact ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s8 (by decide)).sub [8,9,12] (by decide)
                · refine ((joint7x10x8x12 s10 s8 s12 (_e8x10.flip.down 2 (by decide)) (_e10x12.down 2 (by decide)) (_e8x12.down 2 (by decide))).ban s10 s8 s12 (by decide) ?_).sub [8,10,12] (by decide)
                  intro _point
                  exact against (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _e9x10.up) (contact _e9x12.up)) (by decide)) (together (rebate _e8x10.up _e8x12.up _point.swap) (contact _e8x9.up)) (by decide)) _short (by decide)
                · exact ((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s10 (by decide)).sub [9,10,12] (by decide)
              · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact _u9x10) (contact _e9x12.up)) (by decide)) (together (together (contact _e8x9.up) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _e10x12.up) (by decide)) (together (contact (top s9 s10)) (contact _e9x12.up)) (by decide)) (together (together (contact _u8x9) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact _u10x12) (by decide)) (together (contact (top s9 s10)) (contact _e9x12.up)) (by decide)) (together (together (contact (top s8 s9)) (contact _e8x10.up)) (contact _e8x12.up)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact (top s10 s12)) (by decide)) (together (contact (top s9 s10)) (contact _e9x12.up)) (by decide)) (together (together (contact (top s8 s9)) (contact _e8x10.up)) (contact _u8x12)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact (top s10 s12)) (by decide)) (together (contact (top s9 s10)) (contact _e9x12.up)) (by decide)) (together (together (contact (top s8 s9)) (contact _u8x10)) (contact _u8x12)) (by decide)) [8,9,10,12] (by decide)) ((((duo7x9x12 s9 s12 (_e9x12.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
    · exact finish (raise s7 (widen (raise s8 (raise s9 (raise s10 (one s12) (contact (top s10 s12)) (by decide)) (together (contact (top s9 s10)) (contact _u9x12)) (by decide)) (together (together (contact (top s8 s9)) (contact (top s8 s10))) (contact _u8x12)) (by decide)) [8,9,10,12] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s9)) (contact (top s7 s12)))) (by decide)) (by decide)


end HerzogSchonheim.Exponents.Alt7.Costs
