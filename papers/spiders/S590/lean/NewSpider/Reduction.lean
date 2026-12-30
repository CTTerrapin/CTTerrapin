import NewSpider.Fast
import NewSpider.ShortRun
import NewSpider.ShortCheck
import NewSpider.HalfLong
import NewSpider.Grid

/-! # End-to-end reduction to three closed, finite range checks -/
namespace NewSpider
open Scores

theorem quick_sound : ZeroSearch.Sound (quick choose) := by
  intro par jump xs d m Y hd hs hj hm dx hw hl hx h
  rw [quick] at h
  split at h
  · rw [Bool.and_eq_true] at h
    exact sTest_sound (fallback := Grid.fallback) Grid.sound
      par jump xs d m Y hd hs hj hm dx hw hl hx h.2
  · exact testZero_sound par jump xs d m Y hd hs hj hm dx hw hl hx h

theorem quickFast_sound : ZeroSearch.Sound (quickFast choose) := by
  intro par jump xs d m Y hd hs hj hm dx hw hl hx h
  rw [quickFast] at h
  split at h
  · exact fastLong_sound par jump xs d m Y hd hs hj hm dx hw hl hx h
  · exact quick_sound par jump xs d m Y hd hs hj hm dx hw hl hx h

theorem reduction
    (hs : OneSearch.block 1 584 = true)
    (h0 : shortBlock 2 291 = true)
    (h1 : longBlock 293 293 = true) :
    Spider.EPositive 590 576 3 :=
  assembleFast quickFast_sound fastLong_sound h0 h1 hs

end NewSpider
