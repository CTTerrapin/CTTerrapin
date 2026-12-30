import NewSpider.Batches.S1
import NewSpider.Batches.S21
import NewSpider.Batches.S36
import NewSpider.Batches.S51
import NewSpider.Batches.S61
import NewSpider.Batches.S71
import NewSpider.Batches.S81
import NewSpider.Batches.S91
import NewSpider.Batches.S101
import NewSpider.Batches.S106
import NewSpider.Batches.S111
import NewSpider.Batches.S116
import NewSpider.Batches.S121
import NewSpider.Batches.S126
import NewSpider.Batches.S131
import NewSpider.Batches.S136
import NewSpider.Batches.S141
import NewSpider.Batches.S146
import NewSpider.Batches.S151
import NewSpider.Batches.S156
import NewSpider.Batches.S161
import NewSpider.Batches.S166
import NewSpider.Batches.S171
import NewSpider.Batches.S176
import NewSpider.Batches.S181
import NewSpider.Batches.S186
import NewSpider.Batches.S191
import NewSpider.Batches.S196
import NewSpider.Batches.S201
import NewSpider.Batches.S206
import NewSpider.Batches.S211
import NewSpider.Batches.S216
import NewSpider.Batches.S221
import NewSpider.Batches.S226
import NewSpider.Batches.S231
import NewSpider.Batches.S236
import NewSpider.Batches.S241
import NewSpider.Batches.S246
import NewSpider.Batches.S251
import NewSpider.Batches.S256
import NewSpider.Batches.S261
import NewSpider.Batches.S266
import NewSpider.Batches.S271
import NewSpider.Batches.S276
import NewSpider.Batches.S281
import NewSpider.Batches.S286
import NewSpider.Batches.S291
import NewSpider.Batches.S296
import NewSpider.Batches.S301
import NewSpider.Batches.S306
import NewSpider.Batches.S311
import NewSpider.Batches.S316
import NewSpider.Batches.S321
import NewSpider.Batches.S326
import NewSpider.Batches.S331
import NewSpider.Batches.S336
import NewSpider.Batches.S341
import NewSpider.Batches.S346
import NewSpider.Batches.S351
import NewSpider.Batches.S361
import NewSpider.Batches.S371
import NewSpider.Batches.S381
import NewSpider.Batches.S391
import NewSpider.Batches.S411

/-! # Concatenation of contiguous ranges

The range identity checks adjacency and length, independently of the
calculation used for each range.
-/
namespace NewSpider.OneSearch
private theorem joinSingleton {s m n : Nat} (h : block s m = true)
    (k : block (s+m) n = true) : block s (m+n) = true := by
  unfold block at *
  rw [← List.range'_append_1,List.all_append,h,k]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem allSingleton : block 1 584 = true :=
  (joinSingleton (s := 1) (m := 220) (n := 364)
  (joinSingleton (s := 1) (m := 140) (n := 80)
  (joinSingleton (s := 1) (m := 100) (n := 40)
  (joinSingleton (s := 1) (m := 60) (n := 40)
  (joinSingleton (s := 1) (m := 35) (n := 25)
  (joinSingleton (s := 1) (m := 20) (n := 15)
  batch1 batch21) (joinSingleton (s := 36) (m := 15) (n := 10)
  batch36 batch51)) (joinSingleton (s := 61) (m := 20) (n := 20)
  (joinSingleton (s := 61) (m := 10) (n := 10)
  batch61 batch71) (joinSingleton (s := 81) (m := 10) (n := 10)
  batch81 batch91))) (joinSingleton (s := 101) (m := 20) (n := 20)
  (joinSingleton (s := 101) (m := 10) (n := 10)
  (joinSingleton (s := 101) (m := 5) (n := 5)
  batch101 batch106) (joinSingleton (s := 111) (m := 5) (n := 5)
  batch111 batch116)) (joinSingleton (s := 121) (m := 10) (n := 10)
  (joinSingleton (s := 121) (m := 5) (n := 5)
  batch121 batch126) (joinSingleton (s := 131) (m := 5) (n := 5)
  batch131 batch136)))) (joinSingleton (s := 141) (m := 40) (n := 40)
  (joinSingleton (s := 141) (m := 20) (n := 20)
  (joinSingleton (s := 141) (m := 10) (n := 10)
  (joinSingleton (s := 141) (m := 5) (n := 5)
  batch141 batch146) (joinSingleton (s := 151) (m := 5) (n := 5)
  batch151 batch156)) (joinSingleton (s := 161) (m := 10) (n := 10)
  (joinSingleton (s := 161) (m := 5) (n := 5)
  batch161 batch166) (joinSingleton (s := 171) (m := 5) (n := 5)
  batch171 batch176))) (joinSingleton (s := 181) (m := 20) (n := 20)
  (joinSingleton (s := 181) (m := 10) (n := 10)
  (joinSingleton (s := 181) (m := 5) (n := 5)
  batch181 batch186) (joinSingleton (s := 191) (m := 5) (n := 5)
  batch191 batch196)) (joinSingleton (s := 201) (m := 10) (n := 10)
  (joinSingleton (s := 201) (m := 5) (n := 5)
  batch201 batch206) (joinSingleton (s := 211) (m := 5) (n := 5)
  batch211 batch216))))) (joinSingleton (s := 221) (m := 80) (n := 284)
  (joinSingleton (s := 221) (m := 40) (n := 40)
  (joinSingleton (s := 221) (m := 20) (n := 20)
  (joinSingleton (s := 221) (m := 10) (n := 10)
  (joinSingleton (s := 221) (m := 5) (n := 5)
  batch221 batch226) (joinSingleton (s := 231) (m := 5) (n := 5)
  batch231 batch236)) (joinSingleton (s := 241) (m := 10) (n := 10)
  (joinSingleton (s := 241) (m := 5) (n := 5)
  batch241 batch246) (joinSingleton (s := 251) (m := 5) (n := 5)
  batch251 batch256))) (joinSingleton (s := 261) (m := 20) (n := 20)
  (joinSingleton (s := 261) (m := 10) (n := 10)
  (joinSingleton (s := 261) (m := 5) (n := 5)
  batch261 batch266) (joinSingleton (s := 271) (m := 5) (n := 5)
  batch271 batch276)) (joinSingleton (s := 281) (m := 10) (n := 10)
  (joinSingleton (s := 281) (m := 5) (n := 5)
  batch281 batch286) (joinSingleton (s := 291) (m := 5) (n := 5)
  batch291 batch296)))) (joinSingleton (s := 301) (m := 40) (n := 244)
  (joinSingleton (s := 301) (m := 20) (n := 20)
  (joinSingleton (s := 301) (m := 10) (n := 10)
  (joinSingleton (s := 301) (m := 5) (n := 5)
  batch301 batch306) (joinSingleton (s := 311) (m := 5) (n := 5)
  batch311 batch316)) (joinSingleton (s := 321) (m := 10) (n := 10)
  (joinSingleton (s := 321) (m := 5) (n := 5)
  batch321 batch326) (joinSingleton (s := 331) (m := 5) (n := 5)
  batch331 batch336))) (joinSingleton (s := 341) (m := 30) (n := 214)
  (joinSingleton (s := 341) (m := 10) (n := 20)
  (joinSingleton (s := 341) (m := 5) (n := 5)
  batch341 batch346) (joinSingleton (s := 351) (m := 10) (n := 10)
  batch351 batch361)) (joinSingleton (s := 371) (m := 20) (n := 194)
  (joinSingleton (s := 371) (m := 10) (n := 10)
  batch371 batch381) (joinSingleton (s := 391) (m := 20) (n := 174)
  batch391 batch411))))))

end NewSpider.OneSearch
