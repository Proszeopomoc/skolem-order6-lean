import NewHardE1000c.Chunk0
import NewHardE1000c.Chunk1
import NewHardE1000c.Chunk2
import NewHardE1000c.Chunk3
import NewHardE1000c.Chunk4
namespace NewHardE1000c
open LrsSieve
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem hdr : headerG cert 1 = true := by decide +kernel

theorem hK : 274 ≤ cert.levels.length := by decide +kernel

theorem levAll : ∀ k, k < cert.levels.length → levelOKW cert (cert.levels.getD k dfl) = true := by
  have hl : cert.levels.length = 274 := by decide +kernel
  rw [hl]
  intro k hk
  if h0 : k < 60 then exact levChunk0 k (by omega) h0 else
  if h1 : k < 120 then exact levChunk1 k (by omega) h1 else
  if h2 : k < 180 then exact levChunk2 k (by omega) h2 else
  if h3 : k < 240 then exact levChunk3 k (by omega) h3 else
  exact levChunk4 k (by omega) (by omega)

theorem levs : ∀ lv ∈ cert.levels, levelOKW cert lv = true :=
  all_of_getD cert.levels dfl (levelOKW cert) levAll

theorem hM0 : LatG 1 cert.levels 0 = M0 := rfl
theorem hM1 : LatG 1 cert.levels 60 = M1 := ck_next cert.levels 0 60 M0 M1 hM0 ck0
theorem hM2 : LatG 1 cert.levels 120 = M2 := ck_next cert.levels 60 60 M1 M2 hM1 ck1
theorem hM3 : LatG 1 cert.levels 180 = M3 := ck_next cert.levels 120 60 M2 M3 hM2 ck2
theorem hM4 : LatG 1 cert.levels 240 = M4 := ck_next cert.levels 180 60 M3 M4 hM3 ck3
theorem hM5 : LatG 1 cert.levels 274 = M5 := ck_next cert.levels 240 34 M4 M5 hM4 ck4

theorem hst : ∀ k, k < 274 → stepOKG cert (cert.levels.getD k dfl) (LatG 1 cert.levels k) (cfin % LatG 1 cert.levels k) (cfin % LatG 1 cert.levels (k+1)) = true := by
  intro k hk
  if h0 : k < 60 then exact (steps_from_chunk cert cert.levels cfin 0 60 M0 hM0 stChunk0) k (by omega) h0 else
  if h1 : k < 120 then exact (steps_from_chunk cert cert.levels cfin 60 60 M1 hM1 stChunk1) k (by omega) h1 else
  if h2 : k < 180 then exact (steps_from_chunk cert cert.levels cfin 120 60 M2 hM2 stChunk2) k (by omega) h2 else
  if h3 : k < 240 then exact (steps_from_chunk cert cert.levels cfin 180 60 M3 hM3 stChunk3) k (by omega) h3 else
  exact (steps_from_chunk cert cert.levels cfin 240 34 M4 hM4 stChunk4) k (by omega) (by omega)

theorem hend : endOK cert (LatG 1 cert.levels 274) (cfin % LatG 1 cert.levels 274) = true := by
  rw [hM5]; decide +kernel

/-- The recurrence itself. -/
def u : Nat → Int
  | 0 => 76
  | 1 => 499
  | 2 => 4134
  | 3 => 37393
  | 4 => 228720
  | 5 => 1799543
  | n+6 => (10) * u (n+5) + (-19) * u (n+4) + (532) * u (n+3) + (-5267) * u (n+2) + (8970) * u (n+1) + (-4225) * u (n+0)

theorem u_rec : ∀ n, ap cert.P u n = 0 := by
  intro n
  have h : u (n+6) = (10) * u (n+5) + (-19) * u (n+4) + (532) * u (n+3) + (-5267) * u (n+2) + (8970) * u (n+1) + (-4225) * u (n+0) := rfl
  simp only [cert, ap, Nat.add_assoc, Nat.reduceAdd]
  simp only [Nat.add_zero] at h
  omega

theorem u_init : ∀ i, i < cert.init.length → u i = cert.init.getD i 0 := by decide

theorem main : ∀ n, n < 10^1000 → u n ≠ 0 := fun n h hz => by have := sound_closed1 cert hdr levs cfin 274 hK hst hend u u_rec u_init n h hz; simp [cert] at this

#print axioms main
end NewHardE1000c
