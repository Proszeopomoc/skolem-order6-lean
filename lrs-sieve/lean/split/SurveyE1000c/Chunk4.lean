import SurveyE1000c.Cert
namespace SurveyE1000c
open LrsSieve
set_option maxRecDepth 100000

theorem ck4 : LatG M4 (cert.levels.drop 240) 9 = M5 := by decide +kernel

theorem lev_240 : levelOKW cert (cert.levels.getD 240 dfl) = true := by decide +kernel
theorem lev_241 : levelOKW cert (cert.levels.getD 241 dfl) = true := by decide +kernel
theorem lev_242 : levelOKW cert (cert.levels.getD 242 dfl) = true := by decide +kernel
theorem lev_243 : levelOKW cert (cert.levels.getD 243 dfl) = true := by decide +kernel
theorem lev_244 : levelOKW cert (cert.levels.getD 244 dfl) = true := by decide +kernel
theorem lev_245 : levelOKW cert (cert.levels.getD 245 dfl) = true := by decide +kernel
theorem lev_246 : levelOKW cert (cert.levels.getD 246 dfl) = true := by decide +kernel
theorem lev_247 : levelOKW cert (cert.levels.getD 247 dfl) = true := by decide +kernel
theorem lev_248 : levelOKW cert (cert.levels.getD 248 dfl) = true := by decide +kernel

theorem st_240 : stepOKG cert (cert.levels.getD 240 dfl) (LatG M4 (cert.levels.drop 240) 0) (cfin % LatG M4 (cert.levels.drop 240) 0) (cfin % LatG M4 (cert.levels.drop 240) 1) = true := by decide +kernel
theorem st_241 : stepOKG cert (cert.levels.getD 241 dfl) (LatG M4 (cert.levels.drop 240) 1) (cfin % LatG M4 (cert.levels.drop 240) 1) (cfin % LatG M4 (cert.levels.drop 240) 2) = true := by decide +kernel
theorem st_242 : stepOKG cert (cert.levels.getD 242 dfl) (LatG M4 (cert.levels.drop 240) 2) (cfin % LatG M4 (cert.levels.drop 240) 2) (cfin % LatG M4 (cert.levels.drop 240) 3) = true := by decide +kernel
theorem st_243 : stepOKG cert (cert.levels.getD 243 dfl) (LatG M4 (cert.levels.drop 240) 3) (cfin % LatG M4 (cert.levels.drop 240) 3) (cfin % LatG M4 (cert.levels.drop 240) 4) = true := by decide +kernel
theorem st_244 : stepOKG cert (cert.levels.getD 244 dfl) (LatG M4 (cert.levels.drop 240) 4) (cfin % LatG M4 (cert.levels.drop 240) 4) (cfin % LatG M4 (cert.levels.drop 240) 5) = true := by decide +kernel
theorem st_245 : stepOKG cert (cert.levels.getD 245 dfl) (LatG M4 (cert.levels.drop 240) 5) (cfin % LatG M4 (cert.levels.drop 240) 5) (cfin % LatG M4 (cert.levels.drop 240) 6) = true := by decide +kernel
theorem st_246 : stepOKG cert (cert.levels.getD 246 dfl) (LatG M4 (cert.levels.drop 240) 6) (cfin % LatG M4 (cert.levels.drop 240) 6) (cfin % LatG M4 (cert.levels.drop 240) 7) = true := by decide +kernel
theorem st_247 : stepOKG cert (cert.levels.getD 247 dfl) (LatG M4 (cert.levels.drop 240) 7) (cfin % LatG M4 (cert.levels.drop 240) 7) (cfin % LatG M4 (cert.levels.drop 240) 8) = true := by decide +kernel
theorem st_248 : stepOKG cert (cert.levels.getD 248 dfl) (LatG M4 (cert.levels.drop 240) 8) (cfin % LatG M4 (cert.levels.drop 240) 8) (cfin % LatG M4 (cert.levels.drop 240) 9) = true := by decide +kernel

theorem levChunk4 : ∀ k, 240 ≤ k → k < 249 → levelOKW cert (cert.levels.getD k dfl) = true := by
  intro k h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, k = 240 + i := ⟨k - 240, by omega⟩
  match i, (by omega : i < 9) with
  | 0, _ => exact lev_240
  | 1, _ => exact lev_241
  | 2, _ => exact lev_242
  | 3, _ => exact lev_243
  | 4, _ => exact lev_244
  | 5, _ => exact lev_245
  | 6, _ => exact lev_246
  | 7, _ => exact lev_247
  | 8, _ => exact lev_248
  | _+9, h => omega

theorem stChunk4 : ∀ i, i < 9 → stepOKG cert (cert.levels.getD (240 + i) dfl) (LatG M4 (cert.levels.drop 240) i)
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
  | _+9, h => omega

end SurveyE1000c
