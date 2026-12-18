import NewHardE1000c.Cert
namespace NewHardE1000c
open LrsSieve
set_option maxRecDepth 100000

theorem ck4 : LatG M4 (cert.levels.drop 240) 34 = M5 := by decide +kernel

theorem lev_240 : levelOKW cert (cert.levels.getD 240 dfl) = true := by decide +kernel
theorem lev_241 : levelOKW cert (cert.levels.getD 241 dfl) = true := by decide +kernel
theorem lev_242 : levelOKW cert (cert.levels.getD 242 dfl) = true := by decide +kernel
theorem lev_243 : levelOKW cert (cert.levels.getD 243 dfl) = true := by decide +kernel
theorem lev_244 : levelOKW cert (cert.levels.getD 244 dfl) = true := by decide +kernel
theorem lev_245 : levelOKW cert (cert.levels.getD 245 dfl) = true := by decide +kernel
theorem lev_246 : levelOKW cert (cert.levels.getD 246 dfl) = true := by decide +kernel
theorem lev_247 : levelOKW cert (cert.levels.getD 247 dfl) = true := by decide +kernel
theorem lev_248 : levelOKW cert (cert.levels.getD 248 dfl) = true := by decide +kernel
theorem lev_249 : levelOKW cert (cert.levels.getD 249 dfl) = true := by decide +kernel
theorem lev_250 : levelOKW cert (cert.levels.getD 250 dfl) = true := by decide +kernel
theorem lev_251 : levelOKW cert (cert.levels.getD 251 dfl) = true := by decide +kernel
theorem lev_252 : levelOKW cert (cert.levels.getD 252 dfl) = true := by decide +kernel
theorem lev_253 : levelOKW cert (cert.levels.getD 253 dfl) = true := by decide +kernel
theorem lev_254 : levelOKW cert (cert.levels.getD 254 dfl) = true := by decide +kernel
theorem lev_255 : levelOKW cert (cert.levels.getD 255 dfl) = true := by decide +kernel
theorem lev_256 : levelOKW cert (cert.levels.getD 256 dfl) = true := by decide +kernel
theorem lev_257 : levelOKW cert (cert.levels.getD 257 dfl) = true := by decide +kernel
theorem lev_258 : levelOKW cert (cert.levels.getD 258 dfl) = true := by decide +kernel
theorem lev_259 : levelOKW cert (cert.levels.getD 259 dfl) = true := by decide +kernel
theorem lev_260 : levelOKW cert (cert.levels.getD 260 dfl) = true := by decide +kernel
theorem lev_261 : levelOKW cert (cert.levels.getD 261 dfl) = true := by decide +kernel
theorem lev_262 : levelOKW cert (cert.levels.getD 262 dfl) = true := by decide +kernel
theorem lev_263 : levelOKW cert (cert.levels.getD 263 dfl) = true := by decide +kernel
theorem lev_264 : levelOKW cert (cert.levels.getD 264 dfl) = true := by decide +kernel
theorem lev_265 : levelOKW cert (cert.levels.getD 265 dfl) = true := by decide +kernel
theorem lev_266 : levelOKW cert (cert.levels.getD 266 dfl) = true := by decide +kernel
theorem lev_267 : levelOKW cert (cert.levels.getD 267 dfl) = true := by decide +kernel
theorem lev_268 : levelOKW cert (cert.levels.getD 268 dfl) = true := by decide +kernel
theorem lev_269 : levelOKW cert (cert.levels.getD 269 dfl) = true := by decide +kernel
theorem lev_270 : levelOKW cert (cert.levels.getD 270 dfl) = true := by decide +kernel
theorem lev_271 : levelOKW cert (cert.levels.getD 271 dfl) = true := by decide +kernel
theorem lev_272 : levelOKW cert (cert.levels.getD 272 dfl) = true := by decide +kernel
theorem lev_273 : levelOKW cert (cert.levels.getD 273 dfl) = true := by decide +kernel

theorem st_240 : stepOKG cert (cert.levels.getD 240 dfl) (LatG M4 (cert.levels.drop 240) 0) (cfin % LatG M4 (cert.levels.drop 240) 0) (cfin % LatG M4 (cert.levels.drop 240) 1) = true := by decide +kernel
theorem st_241 : stepOKG cert (cert.levels.getD 241 dfl) (LatG M4 (cert.levels.drop 240) 1) (cfin % LatG M4 (cert.levels.drop 240) 1) (cfin % LatG M4 (cert.levels.drop 240) 2) = true := by decide +kernel
theorem st_242 : stepOKG cert (cert.levels.getD 242 dfl) (LatG M4 (cert.levels.drop 240) 2) (cfin % LatG M4 (cert.levels.drop 240) 2) (cfin % LatG M4 (cert.levels.drop 240) 3) = true := by decide +kernel
theorem st_243 : stepOKG cert (cert.levels.getD 243 dfl) (LatG M4 (cert.levels.drop 240) 3) (cfin % LatG M4 (cert.levels.drop 240) 3) (cfin % LatG M4 (cert.levels.drop 240) 4) = true := by decide +kernel
theorem st_244 : stepOKG cert (cert.levels.getD 244 dfl) (LatG M4 (cert.levels.drop 240) 4) (cfin % LatG M4 (cert.levels.drop 240) 4) (cfin % LatG M4 (cert.levels.drop 240) 5) = true := by decide +kernel
theorem st_245 : stepOKG cert (cert.levels.getD 245 dfl) (LatG M4 (cert.levels.drop 240) 5) (cfin % LatG M4 (cert.levels.drop 240) 5) (cfin % LatG M4 (cert.levels.drop 240) 6) = true := by decide +kernel
theorem st_246 : stepOKG cert (cert.levels.getD 246 dfl) (LatG M4 (cert.levels.drop 240) 6) (cfin % LatG M4 (cert.levels.drop 240) 6) (cfin % LatG M4 (cert.levels.drop 240) 7) = true := by decide +kernel
theorem st_247 : stepOKG cert (cert.levels.getD 247 dfl) (LatG M4 (cert.levels.drop 240) 7) (cfin % LatG M4 (cert.levels.drop 240) 7) (cfin % LatG M4 (cert.levels.drop 240) 8) = true := by decide +kernel
theorem st_248 : stepOKG cert (cert.levels.getD 248 dfl) (LatG M4 (cert.levels.drop 240) 8) (cfin % LatG M4 (cert.levels.drop 240) 8) (cfin % LatG M4 (cert.levels.drop 240) 9) = true := by decide +kernel
theorem st_249 : stepOKG cert (cert.levels.getD 249 dfl) (LatG M4 (cert.levels.drop 240) 9) (cfin % LatG M4 (cert.levels.drop 240) 9) (cfin % LatG M4 (cert.levels.drop 240) 10) = true := by decide +kernel
theorem st_250 : stepOKG cert (cert.levels.getD 250 dfl) (LatG M4 (cert.levels.drop 240) 10) (cfin % LatG M4 (cert.levels.drop 240) 10) (cfin % LatG M4 (cert.levels.drop 240) 11) = true := by decide +kernel
theorem st_251 : stepOKG cert (cert.levels.getD 251 dfl) (LatG M4 (cert.levels.drop 240) 11) (cfin % LatG M4 (cert.levels.drop 240) 11) (cfin % LatG M4 (cert.levels.drop 240) 12) = true := by decide +kernel
theorem st_252 : stepOKG cert (cert.levels.getD 252 dfl) (LatG M4 (cert.levels.drop 240) 12) (cfin % LatG M4 (cert.levels.drop 240) 12) (cfin % LatG M4 (cert.levels.drop 240) 13) = true := by decide +kernel
theorem st_253 : stepOKG cert (cert.levels.getD 253 dfl) (LatG M4 (cert.levels.drop 240) 13) (cfin % LatG M4 (cert.levels.drop 240) 13) (cfin % LatG M4 (cert.levels.drop 240) 14) = true := by decide +kernel
theorem st_254 : stepOKG cert (cert.levels.getD 254 dfl) (LatG M4 (cert.levels.drop 240) 14) (cfin % LatG M4 (cert.levels.drop 240) 14) (cfin % LatG M4 (cert.levels.drop 240) 15) = true := by decide +kernel
theorem st_255 : stepOKG cert (cert.levels.getD 255 dfl) (LatG M4 (cert.levels.drop 240) 15) (cfin % LatG M4 (cert.levels.drop 240) 15) (cfin % LatG M4 (cert.levels.drop 240) 16) = true := by decide +kernel
theorem st_256 : stepOKG cert (cert.levels.getD 256 dfl) (LatG M4 (cert.levels.drop 240) 16) (cfin % LatG M4 (cert.levels.drop 240) 16) (cfin % LatG M4 (cert.levels.drop 240) 17) = true := by decide +kernel
theorem st_257 : stepOKG cert (cert.levels.getD 257 dfl) (LatG M4 (cert.levels.drop 240) 17) (cfin % LatG M4 (cert.levels.drop 240) 17) (cfin % LatG M4 (cert.levels.drop 240) 18) = true := by decide +kernel
theorem st_258 : stepOKG cert (cert.levels.getD 258 dfl) (LatG M4 (cert.levels.drop 240) 18) (cfin % LatG M4 (cert.levels.drop 240) 18) (cfin % LatG M4 (cert.levels.drop 240) 19) = true := by decide +kernel
theorem st_259 : stepOKG cert (cert.levels.getD 259 dfl) (LatG M4 (cert.levels.drop 240) 19) (cfin % LatG M4 (cert.levels.drop 240) 19) (cfin % LatG M4 (cert.levels.drop 240) 20) = true := by decide +kernel
theorem st_260 : stepOKG cert (cert.levels.getD 260 dfl) (LatG M4 (cert.levels.drop 240) 20) (cfin % LatG M4 (cert.levels.drop 240) 20) (cfin % LatG M4 (cert.levels.drop 240) 21) = true := by decide +kernel
theorem st_261 : stepOKG cert (cert.levels.getD 261 dfl) (LatG M4 (cert.levels.drop 240) 21) (cfin % LatG M4 (cert.levels.drop 240) 21) (cfin % LatG M4 (cert.levels.drop 240) 22) = true := by decide +kernel
theorem st_262 : stepOKG cert (cert.levels.getD 262 dfl) (LatG M4 (cert.levels.drop 240) 22) (cfin % LatG M4 (cert.levels.drop 240) 22) (cfin % LatG M4 (cert.levels.drop 240) 23) = true := by decide +kernel
theorem st_263 : stepOKG cert (cert.levels.getD 263 dfl) (LatG M4 (cert.levels.drop 240) 23) (cfin % LatG M4 (cert.levels.drop 240) 23) (cfin % LatG M4 (cert.levels.drop 240) 24) = true := by decide +kernel
theorem st_264 : stepOKG cert (cert.levels.getD 264 dfl) (LatG M4 (cert.levels.drop 240) 24) (cfin % LatG M4 (cert.levels.drop 240) 24) (cfin % LatG M4 (cert.levels.drop 240) 25) = true := by decide +kernel
theorem st_265 : stepOKG cert (cert.levels.getD 265 dfl) (LatG M4 (cert.levels.drop 240) 25) (cfin % LatG M4 (cert.levels.drop 240) 25) (cfin % LatG M4 (cert.levels.drop 240) 26) = true := by decide +kernel
theorem st_266 : stepOKG cert (cert.levels.getD 266 dfl) (LatG M4 (cert.levels.drop 240) 26) (cfin % LatG M4 (cert.levels.drop 240) 26) (cfin % LatG M4 (cert.levels.drop 240) 27) = true := by decide +kernel
theorem st_267 : stepOKG cert (cert.levels.getD 267 dfl) (LatG M4 (cert.levels.drop 240) 27) (cfin % LatG M4 (cert.levels.drop 240) 27) (cfin % LatG M4 (cert.levels.drop 240) 28) = true := by decide +kernel
theorem st_268 : stepOKG cert (cert.levels.getD 268 dfl) (LatG M4 (cert.levels.drop 240) 28) (cfin % LatG M4 (cert.levels.drop 240) 28) (cfin % LatG M4 (cert.levels.drop 240) 29) = true := by decide +kernel
theorem st_269 : stepOKG cert (cert.levels.getD 269 dfl) (LatG M4 (cert.levels.drop 240) 29) (cfin % LatG M4 (cert.levels.drop 240) 29) (cfin % LatG M4 (cert.levels.drop 240) 30) = true := by decide +kernel
theorem st_270 : stepOKG cert (cert.levels.getD 270 dfl) (LatG M4 (cert.levels.drop 240) 30) (cfin % LatG M4 (cert.levels.drop 240) 30) (cfin % LatG M4 (cert.levels.drop 240) 31) = true := by decide +kernel
theorem st_271 : stepOKG cert (cert.levels.getD 271 dfl) (LatG M4 (cert.levels.drop 240) 31) (cfin % LatG M4 (cert.levels.drop 240) 31) (cfin % LatG M4 (cert.levels.drop 240) 32) = true := by decide +kernel
theorem st_272 : stepOKG cert (cert.levels.getD 272 dfl) (LatG M4 (cert.levels.drop 240) 32) (cfin % LatG M4 (cert.levels.drop 240) 32) (cfin % LatG M4 (cert.levels.drop 240) 33) = true := by decide +kernel
theorem st_273 : stepOKG cert (cert.levels.getD 273 dfl) (LatG M4 (cert.levels.drop 240) 33) (cfin % LatG M4 (cert.levels.drop 240) 33) (cfin % LatG M4 (cert.levels.drop 240) 34) = true := by decide +kernel

theorem levChunk4 : ∀ k, 240 ≤ k → k < 274 → levelOKW cert (cert.levels.getD k dfl) = true := by
  intro k h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, k = 240 + i := ⟨k - 240, by omega⟩
  match i, (by omega : i < 34) with
  | 0, _ => exact lev_240
  | 1, _ => exact lev_241
  | 2, _ => exact lev_242
  | 3, _ => exact lev_243
  | 4, _ => exact lev_244
  | 5, _ => exact lev_245
  | 6, _ => exact lev_246
  | 7, _ => exact lev_247
  | 8, _ => exact lev_248
  | 9, _ => exact lev_249
  | 10, _ => exact lev_250
  | 11, _ => exact lev_251
  | 12, _ => exact lev_252
  | 13, _ => exact lev_253
  | 14, _ => exact lev_254
  | 15, _ => exact lev_255
  | 16, _ => exact lev_256
  | 17, _ => exact lev_257
  | 18, _ => exact lev_258
  | 19, _ => exact lev_259
  | 20, _ => exact lev_260
  | 21, _ => exact lev_261
  | 22, _ => exact lev_262
  | 23, _ => exact lev_263
  | 24, _ => exact lev_264
  | 25, _ => exact lev_265
  | 26, _ => exact lev_266
  | 27, _ => exact lev_267
  | 28, _ => exact lev_268
  | 29, _ => exact lev_269
  | 30, _ => exact lev_270
  | 31, _ => exact lev_271
  | 32, _ => exact lev_272
  | 33, _ => exact lev_273
  | _+34, h => omega

theorem stChunk4 : ∀ i, i < 34 → stepOKG cert (cert.levels.getD (240 + i) dfl) (LatG M4 (cert.levels.drop 240) i)
    (cfin % LatG M4 (cert.levels.drop 240) i) (cfin % LatG M4 (cert.levels.drop 240) (i+1)) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact st_240
  | 1, _ => exact st_241
  | 2, _ => exact st_242
  | 3, _ => exact st_243
  | 4, _ => exact st_244
  | 5, _ => exact st_245
  | 6, _ => exact st_246
  | 7, _ => exact st_247
  | 8, _ => exact st_248
  | 9, _ => exact st_249
  | 10, _ => exact st_250
  | 11, _ => exact st_251
  | 12, _ => exact st_252
  | 13, _ => exact st_253
  | 14, _ => exact st_254
  | 15, _ => exact st_255
  | 16, _ => exact st_256
  | 17, _ => exact st_257
  | 18, _ => exact st_258
  | 19, _ => exact st_259
  | 20, _ => exact st_260
  | 21, _ => exact st_261
  | 22, _ => exact st_262
  | 23, _ => exact st_263
  | 24, _ => exact st_264
  | 25, _ => exact st_265
  | 26, _ => exact st_266
  | 27, _ => exact st_267
  | 28, _ => exact st_268
  | 29, _ => exact st_269
  | 30, _ => exact st_270
  | 31, _ => exact st_271
  | 32, _ => exact st_272
  | 33, _ => exact st_273
  | _+34, h => omega

end NewHardE1000c
