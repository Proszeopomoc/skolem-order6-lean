import NewHardE10000.Chunk0
import NewHardE10000.Chunk1
import NewHardE10000.Chunk2
import NewHardE10000.Chunk3
import NewHardE10000.Chunk4
import NewHardE10000.Chunk5
import NewHardE10000.Chunk6
import NewHardE10000.Chunk7
import NewHardE10000.Chunk8
import NewHardE10000.Chunk9
import NewHardE10000.Chunk10
import NewHardE10000.Chunk11
import NewHardE10000.Chunk12
import NewHardE10000.Chunk13
import NewHardE10000.Chunk14
import NewHardE10000.Chunk15
import NewHardE10000.Chunk16
import NewHardE10000.Chunk17
import NewHardE10000.Chunk18
import NewHardE10000.Chunk19
import NewHardE10000.Chunk20
import NewHardE10000.Chunk21
import NewHardE10000.Chunk22
import NewHardE10000.Chunk23
import NewHardE10000.Chunk24
import NewHardE10000.Chunk25
import NewHardE10000.Chunk26
import NewHardE10000.Chunk27
import NewHardE10000.Chunk28
import NewHardE10000.Chunk29
import NewHardE10000.Chunk30
import NewHardE10000.Chunk31
import NewHardE10000.Chunk32
import NewHardE10000.Chunk33
import NewHardE10000.Chunk34
import NewHardE10000.Chunk35
import NewHardE10000.Chunk36
import NewHardE10000.Chunk37
import NewHardE10000.Chunk38
import NewHardE10000.Chunk39
import NewHardE10000.Chunk40
import NewHardE10000.Chunk41
import NewHardE10000.Chunk42
namespace NewHardE10000
open LrsSieve
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem hdr : headerG cert 1 = true := by decide +kernel

theorem hK : 2564 ≤ cert.levels.length := by decide +kernel

theorem levAll : ∀ k, k < cert.levels.length → levelOKW cert (cert.levels.getD k dfl) = true := by
  have hl : cert.levels.length = 2564 := by decide +kernel
  rw [hl]
  intro k hk
  if h0 : k < 60 then exact levChunk0 k (by omega) h0 else
  if h1 : k < 120 then exact levChunk1 k (by omega) h1 else
  if h2 : k < 180 then exact levChunk2 k (by omega) h2 else
  if h3 : k < 240 then exact levChunk3 k (by omega) h3 else
  if h4 : k < 300 then exact levChunk4 k (by omega) h4 else
  if h5 : k < 360 then exact levChunk5 k (by omega) h5 else
  if h6 : k < 420 then exact levChunk6 k (by omega) h6 else
  if h7 : k < 480 then exact levChunk7 k (by omega) h7 else
  if h8 : k < 540 then exact levChunk8 k (by omega) h8 else
  if h9 : k < 600 then exact levChunk9 k (by omega) h9 else
  if h10 : k < 660 then exact levChunk10 k (by omega) h10 else
  if h11 : k < 720 then exact levChunk11 k (by omega) h11 else
  if h12 : k < 780 then exact levChunk12 k (by omega) h12 else
  if h13 : k < 840 then exact levChunk13 k (by omega) h13 else
  if h14 : k < 900 then exact levChunk14 k (by omega) h14 else
  if h15 : k < 960 then exact levChunk15 k (by omega) h15 else
  if h16 : k < 1020 then exact levChunk16 k (by omega) h16 else
  if h17 : k < 1080 then exact levChunk17 k (by omega) h17 else
  if h18 : k < 1140 then exact levChunk18 k (by omega) h18 else
  if h19 : k < 1200 then exact levChunk19 k (by omega) h19 else
  if h20 : k < 1260 then exact levChunk20 k (by omega) h20 else
  if h21 : k < 1320 then exact levChunk21 k (by omega) h21 else
  if h22 : k < 1380 then exact levChunk22 k (by omega) h22 else
  if h23 : k < 1440 then exact levChunk23 k (by omega) h23 else
  if h24 : k < 1500 then exact levChunk24 k (by omega) h24 else
  if h25 : k < 1560 then exact levChunk25 k (by omega) h25 else
  if h26 : k < 1620 then exact levChunk26 k (by omega) h26 else
  if h27 : k < 1680 then exact levChunk27 k (by omega) h27 else
  if h28 : k < 1740 then exact levChunk28 k (by omega) h28 else
  if h29 : k < 1800 then exact levChunk29 k (by omega) h29 else
  if h30 : k < 1860 then exact levChunk30 k (by omega) h30 else
  if h31 : k < 1920 then exact levChunk31 k (by omega) h31 else
  if h32 : k < 1980 then exact levChunk32 k (by omega) h32 else
  if h33 : k < 2040 then exact levChunk33 k (by omega) h33 else
  if h34 : k < 2100 then exact levChunk34 k (by omega) h34 else
  if h35 : k < 2160 then exact levChunk35 k (by omega) h35 else
  if h36 : k < 2220 then exact levChunk36 k (by omega) h36 else
  if h37 : k < 2280 then exact levChunk37 k (by omega) h37 else
  if h38 : k < 2340 then exact levChunk38 k (by omega) h38 else
  if h39 : k < 2400 then exact levChunk39 k (by omega) h39 else
  if h40 : k < 2460 then exact levChunk40 k (by omega) h40 else
  if h41 : k < 2520 then exact levChunk41 k (by omega) h41 else
  exact levChunk42 k (by omega) (by omega)

theorem levs : ∀ lv ∈ cert.levels, levelOKW cert lv = true :=
  all_of_getD cert.levels dfl (levelOKW cert) levAll

theorem hM0 : LatG 1 cert.levels 0 = M0 := rfl
theorem hM1 : LatG 1 cert.levels 60 = M1 := ck_next cert.levels 0 60 M0 M1 hM0 ck0
theorem hM2 : LatG 1 cert.levels 120 = M2 := ck_next cert.levels 60 60 M1 M2 hM1 ck1
theorem hM3 : LatG 1 cert.levels 180 = M3 := ck_next cert.levels 120 60 M2 M3 hM2 ck2
theorem hM4 : LatG 1 cert.levels 240 = M4 := ck_next cert.levels 180 60 M3 M4 hM3 ck3
theorem hM5 : LatG 1 cert.levels 300 = M5 := ck_next cert.levels 240 60 M4 M5 hM4 ck4
theorem hM6 : LatG 1 cert.levels 360 = M6 := ck_next cert.levels 300 60 M5 M6 hM5 ck5
theorem hM7 : LatG 1 cert.levels 420 = M7 := ck_next cert.levels 360 60 M6 M7 hM6 ck6
theorem hM8 : LatG 1 cert.levels 480 = M8 := ck_next cert.levels 420 60 M7 M8 hM7 ck7
theorem hM9 : LatG 1 cert.levels 540 = M9 := ck_next cert.levels 480 60 M8 M9 hM8 ck8
theorem hM10 : LatG 1 cert.levels 600 = M10 := ck_next cert.levels 540 60 M9 M10 hM9 ck9
theorem hM11 : LatG 1 cert.levels 660 = M11 := ck_next cert.levels 600 60 M10 M11 hM10 ck10
theorem hM12 : LatG 1 cert.levels 720 = M12 := ck_next cert.levels 660 60 M11 M12 hM11 ck11
theorem hM13 : LatG 1 cert.levels 780 = M13 := ck_next cert.levels 720 60 M12 M13 hM12 ck12
theorem hM14 : LatG 1 cert.levels 840 = M14 := ck_next cert.levels 780 60 M13 M14 hM13 ck13
theorem hM15 : LatG 1 cert.levels 900 = M15 := ck_next cert.levels 840 60 M14 M15 hM14 ck14
theorem hM16 : LatG 1 cert.levels 960 = M16 := ck_next cert.levels 900 60 M15 M16 hM15 ck15
theorem hM17 : LatG 1 cert.levels 1020 = M17 := ck_next cert.levels 960 60 M16 M17 hM16 ck16
theorem hM18 : LatG 1 cert.levels 1080 = M18 := ck_next cert.levels 1020 60 M17 M18 hM17 ck17
theorem hM19 : LatG 1 cert.levels 1140 = M19 := ck_next cert.levels 1080 60 M18 M19 hM18 ck18
theorem hM20 : LatG 1 cert.levels 1200 = M20 := ck_next cert.levels 1140 60 M19 M20 hM19 ck19
theorem hM21 : LatG 1 cert.levels 1260 = M21 := ck_next cert.levels 1200 60 M20 M21 hM20 ck20
theorem hM22 : LatG 1 cert.levels 1320 = M22 := ck_next cert.levels 1260 60 M21 M22 hM21 ck21
theorem hM23 : LatG 1 cert.levels 1380 = M23 := ck_next cert.levels 1320 60 M22 M23 hM22 ck22
theorem hM24 : LatG 1 cert.levels 1440 = M24 := ck_next cert.levels 1380 60 M23 M24 hM23 ck23
theorem hM25 : LatG 1 cert.levels 1500 = M25 := ck_next cert.levels 1440 60 M24 M25 hM24 ck24
theorem hM26 : LatG 1 cert.levels 1560 = M26 := ck_next cert.levels 1500 60 M25 M26 hM25 ck25
theorem hM27 : LatG 1 cert.levels 1620 = M27 := ck_next cert.levels 1560 60 M26 M27 hM26 ck26
theorem hM28 : LatG 1 cert.levels 1680 = M28 := ck_next cert.levels 1620 60 M27 M28 hM27 ck27
theorem hM29 : LatG 1 cert.levels 1740 = M29 := ck_next cert.levels 1680 60 M28 M29 hM28 ck28
theorem hM30 : LatG 1 cert.levels 1800 = M30 := ck_next cert.levels 1740 60 M29 M30 hM29 ck29
theorem hM31 : LatG 1 cert.levels 1860 = M31 := ck_next cert.levels 1800 60 M30 M31 hM30 ck30
theorem hM32 : LatG 1 cert.levels 1920 = M32 := ck_next cert.levels 1860 60 M31 M32 hM31 ck31
theorem hM33 : LatG 1 cert.levels 1980 = M33 := ck_next cert.levels 1920 60 M32 M33 hM32 ck32
theorem hM34 : LatG 1 cert.levels 2040 = M34 := ck_next cert.levels 1980 60 M33 M34 hM33 ck33
theorem hM35 : LatG 1 cert.levels 2100 = M35 := ck_next cert.levels 2040 60 M34 M35 hM34 ck34
theorem hM36 : LatG 1 cert.levels 2160 = M36 := ck_next cert.levels 2100 60 M35 M36 hM35 ck35
theorem hM37 : LatG 1 cert.levels 2220 = M37 := ck_next cert.levels 2160 60 M36 M37 hM36 ck36
theorem hM38 : LatG 1 cert.levels 2280 = M38 := ck_next cert.levels 2220 60 M37 M38 hM37 ck37
theorem hM39 : LatG 1 cert.levels 2340 = M39 := ck_next cert.levels 2280 60 M38 M39 hM38 ck38
theorem hM40 : LatG 1 cert.levels 2400 = M40 := ck_next cert.levels 2340 60 M39 M40 hM39 ck39
theorem hM41 : LatG 1 cert.levels 2460 = M41 := ck_next cert.levels 2400 60 M40 M41 hM40 ck40
theorem hM42 : LatG 1 cert.levels 2520 = M42 := ck_next cert.levels 2460 60 M41 M42 hM41 ck41
theorem hM43 : LatG 1 cert.levels 2564 = M43 := ck_next cert.levels 2520 44 M42 M43 hM42 ck42

theorem hst : ∀ k, k < 2564 → stepOKG cert (cert.levels.getD k dfl) (LatG 1 cert.levels k) (cfin % LatG 1 cert.levels k) (cfin % LatG 1 cert.levels (k+1)) = true := by
  intro k hk
  if h0 : k < 60 then exact (steps_from_chunk cert cert.levels cfin 0 60 M0 hM0 stChunk0) k (by omega) h0 else
  if h1 : k < 120 then exact (steps_from_chunk cert cert.levels cfin 60 60 M1 hM1 stChunk1) k (by omega) h1 else
  if h2 : k < 180 then exact (steps_from_chunk cert cert.levels cfin 120 60 M2 hM2 stChunk2) k (by omega) h2 else
  if h3 : k < 240 then exact (steps_from_chunk cert cert.levels cfin 180 60 M3 hM3 stChunk3) k (by omega) h3 else
  if h4 : k < 300 then exact (steps_from_chunk cert cert.levels cfin 240 60 M4 hM4 stChunk4) k (by omega) h4 else
  if h5 : k < 360 then exact (steps_from_chunk cert cert.levels cfin 300 60 M5 hM5 stChunk5) k (by omega) h5 else
  if h6 : k < 420 then exact (steps_from_chunk cert cert.levels cfin 360 60 M6 hM6 stChunk6) k (by omega) h6 else
  if h7 : k < 480 then exact (steps_from_chunk cert cert.levels cfin 420 60 M7 hM7 stChunk7) k (by omega) h7 else
  if h8 : k < 540 then exact (steps_from_chunk cert cert.levels cfin 480 60 M8 hM8 stChunk8) k (by omega) h8 else
  if h9 : k < 600 then exact (steps_from_chunk cert cert.levels cfin 540 60 M9 hM9 stChunk9) k (by omega) h9 else
  if h10 : k < 660 then exact (steps_from_chunk cert cert.levels cfin 600 60 M10 hM10 stChunk10) k (by omega) h10 else
  if h11 : k < 720 then exact (steps_from_chunk cert cert.levels cfin 660 60 M11 hM11 stChunk11) k (by omega) h11 else
  if h12 : k < 780 then exact (steps_from_chunk cert cert.levels cfin 720 60 M12 hM12 stChunk12) k (by omega) h12 else
  if h13 : k < 840 then exact (steps_from_chunk cert cert.levels cfin 780 60 M13 hM13 stChunk13) k (by omega) h13 else
  if h14 : k < 900 then exact (steps_from_chunk cert cert.levels cfin 840 60 M14 hM14 stChunk14) k (by omega) h14 else
  if h15 : k < 960 then exact (steps_from_chunk cert cert.levels cfin 900 60 M15 hM15 stChunk15) k (by omega) h15 else
  if h16 : k < 1020 then exact (steps_from_chunk cert cert.levels cfin 960 60 M16 hM16 stChunk16) k (by omega) h16 else
  if h17 : k < 1080 then exact (steps_from_chunk cert cert.levels cfin 1020 60 M17 hM17 stChunk17) k (by omega) h17 else
  if h18 : k < 1140 then exact (steps_from_chunk cert cert.levels cfin 1080 60 M18 hM18 stChunk18) k (by omega) h18 else
  if h19 : k < 1200 then exact (steps_from_chunk cert cert.levels cfin 1140 60 M19 hM19 stChunk19) k (by omega) h19 else
  if h20 : k < 1260 then exact (steps_from_chunk cert cert.levels cfin 1200 60 M20 hM20 stChunk20) k (by omega) h20 else
  if h21 : k < 1320 then exact (steps_from_chunk cert cert.levels cfin 1260 60 M21 hM21 stChunk21) k (by omega) h21 else
  if h22 : k < 1380 then exact (steps_from_chunk cert cert.levels cfin 1320 60 M22 hM22 stChunk22) k (by omega) h22 else
  if h23 : k < 1440 then exact (steps_from_chunk cert cert.levels cfin 1380 60 M23 hM23 stChunk23) k (by omega) h23 else
  if h24 : k < 1500 then exact (steps_from_chunk cert cert.levels cfin 1440 60 M24 hM24 stChunk24) k (by omega) h24 else
  if h25 : k < 1560 then exact (steps_from_chunk cert cert.levels cfin 1500 60 M25 hM25 stChunk25) k (by omega) h25 else
  if h26 : k < 1620 then exact (steps_from_chunk cert cert.levels cfin 1560 60 M26 hM26 stChunk26) k (by omega) h26 else
  if h27 : k < 1680 then exact (steps_from_chunk cert cert.levels cfin 1620 60 M27 hM27 stChunk27) k (by omega) h27 else
  if h28 : k < 1740 then exact (steps_from_chunk cert cert.levels cfin 1680 60 M28 hM28 stChunk28) k (by omega) h28 else
  if h29 : k < 1800 then exact (steps_from_chunk cert cert.levels cfin 1740 60 M29 hM29 stChunk29) k (by omega) h29 else
  if h30 : k < 1860 then exact (steps_from_chunk cert cert.levels cfin 1800 60 M30 hM30 stChunk30) k (by omega) h30 else
  if h31 : k < 1920 then exact (steps_from_chunk cert cert.levels cfin 1860 60 M31 hM31 stChunk31) k (by omega) h31 else
  if h32 : k < 1980 then exact (steps_from_chunk cert cert.levels cfin 1920 60 M32 hM32 stChunk32) k (by omega) h32 else
  if h33 : k < 2040 then exact (steps_from_chunk cert cert.levels cfin 1980 60 M33 hM33 stChunk33) k (by omega) h33 else
  if h34 : k < 2100 then exact (steps_from_chunk cert cert.levels cfin 2040 60 M34 hM34 stChunk34) k (by omega) h34 else
  if h35 : k < 2160 then exact (steps_from_chunk cert cert.levels cfin 2100 60 M35 hM35 stChunk35) k (by omega) h35 else
  if h36 : k < 2220 then exact (steps_from_chunk cert cert.levels cfin 2160 60 M36 hM36 stChunk36) k (by omega) h36 else
  if h37 : k < 2280 then exact (steps_from_chunk cert cert.levels cfin 2220 60 M37 hM37 stChunk37) k (by omega) h37 else
  if h38 : k < 2340 then exact (steps_from_chunk cert cert.levels cfin 2280 60 M38 hM38 stChunk38) k (by omega) h38 else
  if h39 : k < 2400 then exact (steps_from_chunk cert cert.levels cfin 2340 60 M39 hM39 stChunk39) k (by omega) h39 else
  if h40 : k < 2460 then exact (steps_from_chunk cert cert.levels cfin 2400 60 M40 hM40 stChunk40) k (by omega) h40 else
  if h41 : k < 2520 then exact (steps_from_chunk cert cert.levels cfin 2460 60 M41 hM41 stChunk41) k (by omega) h41 else
  exact (steps_from_chunk cert cert.levels cfin 2520 44 M42 hM42 stChunk42) k (by omega) (by omega)

theorem hend : endOK cert (LatG 1 cert.levels 2564) (cfin % LatG 1 cert.levels 2564) = true := by
  rw [hM43]; decide +kernel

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

theorem main : ∀ n, n < 10^10000 → u n ≠ 0 := fun n h hz => by have := sound_closed1 cert hdr levs cfin 2564 hK hst hend u u_rec u_init n h hz; simp [cert] at this

#print axioms main
end NewHardE10000
