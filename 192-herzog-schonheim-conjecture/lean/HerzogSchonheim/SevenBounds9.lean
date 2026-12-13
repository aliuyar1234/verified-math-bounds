module

public import HerzogSchonheim.SevenUse

/-! # Union bounds for the exceptional families, part 9 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem coversRow7x8x10x12x18 : Enough [7,8,10,12,18] 39 := by
  intro F hf
  have s7 : Size F 7 := hf 7 (by decide)
  have s8 : Size F 8 := hf 8 (by decide)
  have s10 : Size F 10 := hf 10 (by decide)
  have s12 : Size F 12 := hf 12 (by decide)
  have s18 : Size F 18 := hf 18 (by decide)
  refine fork s12 s18 (top s12 s18) 3 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
  · refine fork s8 s12 (top s8 s12) 2 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
    · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
      · refine fork s8 s18 (top s8 s18) 1 (by decide) (fun _e8x18 => ?_) (fun _u8x18 => ?_)
        · refine fork s10 s12 (top s10 s12) 1 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
          · refine fork s10 s18 (top s10 s18) 1 (by decide) (fun _e10x18 => ?_) (fun _u10x18 => ?_)
            · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
              intro _short
              refine four_ban ?_ ?_ ?_ ?_
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
              · exact (deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).sub [8,10,18] (by decide)
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s18 (by decide)).sub [8,12,18] (by decide)
              · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
            · refine fork s10 s18 _u10x18 0 (by decide) (fun _e10x18 => ?_) (fun _u10x18 => ?_)
              · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
                · exact (deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).sub [8,10,18] (by decide)
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s18 (by decide)).sub [8,12,18] (by decide)
                · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
              · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _e10x12.up) (contact _u10x18)) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
                · refine ((linked7x8x10x18 s8 s10 s18 s12 (_e8x10.down 2 (by decide)) (_e8x18.down 2 (by decide)) (zero F 10 18) (_e8x12.down 2 (by decide)) (_e10x12.down 1 (by decide)) (_e12x18.flip.down 6 (by decide))).ban s8 s10 s18 (by decide) ?_).sub [8,10,18] (by decide)
                  intro _point
                  exact against (raise s10 (raise s8 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (by decide)) (together (rebate _e8x10.flip.up _u10x18 _point.swap) (contact _e10x12.up)) (by decide)) _short (by decide)
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s18 (by decide)).sub [8,12,18] (by decide)
                · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
          · refine fork s10 s18 (top s10 s18) 1 (by decide) (fun _e10x18 => ?_) (fun _u10x18 => ?_)
            · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
              intro _short
              refine four_ban ?_ ?_ ?_ ?_
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
              · exact (deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).sub [8,10,18] (by decide)
              · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s18 (by decide)).sub [8,12,18] (by decide)
              · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
            · refine fork s10 s12 _u10x12 0 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
              · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _e10x12.up) (contact _u10x18)) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
                · refine ((linked7x8x10x18 s8 s10 s18 s12 (_e8x10.down 2 (by decide)) (_e8x18.down 2 (by decide)) (zero F 10 18) (_e8x12.down 2 (by decide)) (_e10x12.down 1 (by decide)) (_e12x18.flip.down 6 (by decide))).ban s8 s10 s18 (by decide) ?_).sub [8,10,18] (by decide)
                  intro _point
                  exact against (raise s10 (raise s8 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (by decide)) (together (rebate _e8x10.flip.up _u10x18 _point.swap) (contact _e10x12.up)) (by decide)) _short (by decide)
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s18 (by decide)).sub [8,12,18] (by decide)
                · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
              · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _u10x12) (contact _u10x18)) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (rebate _e8x12.up _u8x18 (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (rebate _e8x12.up (top s8 s18) (forced s12 _e8x12.flip _e12x18 2 (by decide)).swap) (contact _u8x10)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
    · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
      · refine fork s8 s12 _u8x12 1 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
        · refine fork s8 s18 (top s8 s18) 1 (by decide) (fun _e8x18 => ?_) (fun _u8x18 => ?_)
          · refine fork s10 s12 (top s10 s12) 1 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
            · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (together (contact _e8x10.up) (contact _e8x12.up)) (contact _e8x18.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) ((((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
              intro _short
              refine four_ban ?_ ?_ ?_ ?_
              · refine ((joint7x10x8x12 s10 s8 s12 (_e8x10.flip.down 2 (by decide)) (_e10x12.down 2 (by decide)) (_e8x12.down 2 (by decide))).ban s10 s8 s12 (by decide) ?_).sub [8,10,12] (by decide)
                intro _point
                exact against (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (rebate _e8x10.up _e8x12.up _point.swap) (contact _e8x18.up)) (by decide)) _short (by decide)
              · refine ((linked7x8x10x18 s8 s10 s18 s12 (_e8x10.down 2 (by decide)) (_e8x18.down 2 (by decide)) (zero F 10 18) (_e8x12.down 2 (by decide)) (_e10x12.down 1 (by decide)) (_e12x18.flip.down 6 (by decide))).ban s8 s10 s18 (by decide) ?_).sub [8,10,18] (by decide)
                intro _point
                exact against (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (rebate _e8x10.up _e8x18.up _point) (contact _e8x12.up)) (by decide)) _short (by decide)
              · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).sub [8,12,18] (by decide)
              · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
            · refine fork s10 s18 (top s10 s18) 1 (by decide) (fun _e10x18 => ?_) (fun _u10x18 => ?_)
              · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (together (contact _e8x10.up) (contact _e8x12.up)) (contact _e8x18.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) (((deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).more s12 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · refine ((linked7x8x10x12 s8 s10 s12 s18 (_e8x10.down 2 (by decide)) (_e8x12.down 2 (by decide)) (zero F 10 12) (_e8x18.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e12x18.down 6 (by decide))).ban s8 s10 s12 (by decide) ?_).sub [8,10,12] (by decide)
                  intro _point
                  exact against (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (rebate _e8x10.up _e8x12.up _point) (contact _e8x18.up)) (by decide)) _short (by decide)
                · exact (deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).sub [8,10,18] (by decide)
                · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).sub [8,12,18] (by decide)
                · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
              · refine fork s10 s12 _u10x12 0 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
                · refine fork s10 s18 _u10x18 0 (by decide) (fun _e10x18 => ?_) (fun _u10x18 => ?_)
                  · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _e10x12.up) (contact _e10x18.up)) (by decide)) (together (together (contact _e8x10.up) (contact _e8x12.up)) (contact _e8x18.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) (((deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).more s12 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
                    intro _short
                    refine four_ban ?_ ?_ ?_ ?_
                    · refine ((linked7x8x10x12 s8 s10 s12 s18 (_e8x10.down 2 (by decide)) (_e8x12.down 2 (by decide)) (zero F 10 12) (_e8x18.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e12x18.down 6 (by decide))).ban s8 s10 s12 (by decide) ?_).sub [8,10,12] (by decide)
                      intro _point
                      exact against (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _e10x12.up) (contact _e10x18.up)) (by decide)) (together (rebate _e8x10.up _e8x12.up _point) (contact _e8x18.up)) (by decide)) _short (by decide)
                    · exact (deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).sub [8,10,18] (by decide)
                    · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).sub [8,12,18] (by decide)
                    · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
                  · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _e10x12.up) (contact _u10x18)) (by decide)) (together (together (contact _e8x10.up) (contact _e8x12.up)) (contact _e8x18.up)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
                · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _u10x12) (contact _u10x18)) (by decide)) (together (together (contact _e8x10.up) (contact _e8x12.up)) (contact _e8x18.up)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (together (contact _e8x10.up) (contact _e8x12.up)) (contact _u8x18)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (together (contact _e8x10.up) (contact _u8x12)) (contact (top s8 s18))) (by decide)) [8,10,12,18] (by decide)) ((((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) ((duo5x12x18 s18 s12 (_e12x18.flip.down 6 (by decide))).cap s10 (by decide)) (by decide)) (together (together (contact _u8x10) (contact _u8x12)) (contact (top s8 s18))) (by decide)) [8,10,12,18] (by decide)) ((((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
  · refine fork s8 s12 (top s8 s12) 2 (by decide) (fun _e8x12 => ?_) (fun _u8x12 => ?_)
    · refine fork s12 s18 _u12x18 2 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s8 s18 (top s8 s18) 1 (by decide) (fun _e8x18 => ?_) (fun _u8x18 => ?_)
          · refine fork s10 s12 (top s10 s12) 1 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
            · refine fork s10 s18 (top s10 s18) 1 (by decide) (fun _e10x18 => ?_) (fun _u10x18 => ?_)
              · refine finish (improve (n := 39) s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _e10x12.up) (contact _e10x18.up)) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 1 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
                intro _short
                refine four_ban ?_ ?_ ?_ ?_
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
                · exact (deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).sub [8,10,18] (by decide)
                · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s18 (by decide)).sub [8,12,18] (by decide)
                · exact ((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s10 (by decide)).sub [10,12,18] (by decide)
              · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _e10x12.up) (contact _u10x18)) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 1 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _u10x12) (contact (top s10 s18))) (by decide)) (together (rebate _e8x12.up _e8x18.up (forced s12 _e8x12.flip _e12x18 1 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact (top s10 s12)) (contact (top s10 s18))) (by decide)) (together (rebate _e8x12.up _u8x18 (forced s12 _e8x12.flip _e12x18 1 (by decide)).swap) (contact _e8x10.up)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact (top s10 s12)) (contact (top s10 s18))) (by decide)) (together (rebate _e8x12.up (top s8 s18) (forced s12 _e8x12.flip _e12x18 1 (by decide)).swap) (contact _u8x10)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · refine fork s8 s10 (top s8 s10) 1 (by decide) (fun _e8x10 => ?_) (fun _u8x10 => ?_)
        · refine fork s8 s18 (top s8 s18) 1 (by decide) (fun _e8x18 => ?_) (fun _u8x18 => ?_)
          · refine fork s10 s12 (top s10 s12) 1 (by decide) (fun _e10x12 => ?_) (fun _u10x12 => ?_)
            · refine fork s10 s18 (top s10 s18) 1 (by decide) (fun _e10x18 => ?_) (fun _u10x18 => ?_)
              · refine fork s12 s18 _u12x18 1 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
                · refine finish (improve (n := 39) s7 (widen (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact _e10x12.up) (contact _e10x18.up)) (by decide)) [8,10,12,18] (by decide)) (by decide) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).sub [8,10,12,18] (by decide)) ?_) (by decide)
                  intro _short
                  refine four_ban ?_ ?_ ?_ ?_
                  · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).sub [8,10,12] (by decide)
                  · exact (deny7x10x8x18 s10 s8 s18 (_e8x10.flip.down 2 (by decide)) (_e10x18.down 1 (by decide)) (_e8x18.down 1 (by decide))).sub [8,10,18] (by decide)
                  · exact ((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s18 (by decide)).sub [8,12,18] (by decide)
                  · exact (deny7x18x10x12 s18 s10 s12 (_e10x18.flip.down 2 (by decide)) (_e12x18.flip.down 2 (by decide)) (_e10x12.down 2 (by decide))).sub [10,12,18] (by decide)
                · exact finish (raise s7 (widen (raise s10 (raise s12 (one s18) (contact _u12x18) (by decide)) (together (contact _e10x12.up) (contact _e10x18.up)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
              · exact finish (raise s7 (widen (raise s10 (raise s12 (one s18) (contact _u12x18) (by decide)) (together (contact _e10x12.up) (contact _u10x18)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
            · exact finish (raise s7 (widen (raise s10 (raise s12 (one s18) (contact _u12x18) (by decide)) (together (contact _u10x12) (contact (top s10 s18))) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
          · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _u12x18) (by decide)) (together (contact (top s10 s12)) (contact (top s10 s18))) (by decide)) (together (together (contact _e8x10.up) (contact _e8x12.up)) (contact _u8x18)) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
        · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _u12x18) (by decide)) (together (contact (top s10 s12)) (contact (top s10 s18))) (by decide)) (together (together (contact _u8x10) (contact _e8x12.up)) (contact (top s8 s18))) (by decide)) [8,10,12,18] (by decide)) ((((duo7x8x12 s8 s12 (_e8x12.down 4 (by decide))).more s10 (by decide)).more s18 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
    · refine fork s12 s18 _u12x18 2 (by decide) (fun _e12x18 => ?_) (fun _u12x18 => ?_)
      · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _e12x18.up) (by decide)) (together (contact (top s10 s12)) (contact (top s10 s18))) (by decide)) (together (together (contact (top s8 s10)) (contact _u8x12)) (contact (top s8 s18))) (by decide)) [8,10,12,18] (by decide)) ((((duo7x12x18 s18 s12 (_e12x18.flip.down 3 (by decide))).more s8 (by decide)).more s10 (by decide)).cap s7 (by decide)) (by decide)) (by decide)
      · exact finish (raise s7 (widen (raise s8 (raise s10 (raise s12 (one s18) (contact _u12x18) (by decide)) (together (contact (top s10 s12)) (contact (top s10 s18))) (by decide)) (together (together (contact (top s8 s10)) (contact _u8x12)) (contact (top s8 s18))) (by decide)) [8,10,12,18] (by decide)) (together (together (contact (top s7 s8)) (contact (top s7 s10))) (together (contact (top s7 s12)) (contact (top s7 s18)))) (by decide)) (by decide)


end HerzogSchonheim.Exponents.Alt7.Costs
