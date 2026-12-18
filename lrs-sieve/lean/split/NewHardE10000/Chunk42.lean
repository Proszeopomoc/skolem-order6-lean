import NewHardE10000.Cert
namespace NewHardE10000
open LrsSieve
set_option maxRecDepth 100000

theorem ck42 : LatG M42 (cert.levels.drop 2520) 44 = M43 := by decide +kernel

theorem lev_2520 : levelOKW cert (cert.levels.getD 2520 dfl) = true := by decide +kernel
theorem lev_2521 : levelOKW cert (cert.levels.getD 2521 dfl) = true := by decide +kernel
theorem lev_2522 : levelOKW cert (cert.levels.getD 2522 dfl) = true := by decide +kernel
theorem lev_2523 : levelOKW cert (cert.levels.getD 2523 dfl) = true := by decide +kernel
theorem lev_2524 : levelOKW cert (cert.levels.getD 2524 dfl) = true := by decide +kernel
theorem lev_2525 : levelOKW cert (cert.levels.getD 2525 dfl) = true := by decide +kernel
theorem lev_2526 : levelOKW cert (cert.levels.getD 2526 dfl) = true := by decide +kernel
theorem lev_2527 : levelOKW cert (cert.levels.getD 2527 dfl) = true := by decide +kernel
theorem lev_2528 : levelOKW cert (cert.levels.getD 2528 dfl) = true := by decide +kernel
theorem lev_2529 : levelOKW cert (cert.levels.getD 2529 dfl) = true := by decide +kernel
theorem lev_2530 : levelOKW cert (cert.levels.getD 2530 dfl) = true := by decide +kernel
theorem lev_2531 : levelOKW cert (cert.levels.getD 2531 dfl) = true := by decide +kernel
theorem lev_2532 : levelOKW cert (cert.levels.getD 2532 dfl) = true := by decide +kernel
theorem lev_2533 : levelOKW cert (cert.levels.getD 2533 dfl) = true := by decide +kernel
theorem lev_2534 : levelOKW cert (cert.levels.getD 2534 dfl) = true := by decide +kernel
theorem lev_2535 : levelOKW cert (cert.levels.getD 2535 dfl) = true := by decide +kernel
theorem lev_2536 : levelOKW cert (cert.levels.getD 2536 dfl) = true := by decide +kernel
theorem lev_2537 : levelOKW cert (cert.levels.getD 2537 dfl) = true := by decide +kernel
theorem lev_2538 : levelOKW cert (cert.levels.getD 2538 dfl) = true := by decide +kernel
theorem lev_2539 : levelOKW cert (cert.levels.getD 2539 dfl) = true := by decide +kernel
theorem lev_2540 : levelOKW cert (cert.levels.getD 2540 dfl) = true := by decide +kernel
theorem lev_2541 : levelOKW cert (cert.levels.getD 2541 dfl) = true := by decide +kernel
theorem lev_2542 : levelOKW cert (cert.levels.getD 2542 dfl) = true := by decide +kernel
theorem lev_2543 : levelOKW cert (cert.levels.getD 2543 dfl) = true := by decide +kernel
theorem lev_2544 : levelOKW cert (cert.levels.getD 2544 dfl) = true := by decide +kernel
theorem lev_2545 : levelOKW cert (cert.levels.getD 2545 dfl) = true := by decide +kernel
theorem lev_2546 : levelOKW cert (cert.levels.getD 2546 dfl) = true := by decide +kernel
theorem lev_2547 : levelOKW cert (cert.levels.getD 2547 dfl) = true := by decide +kernel
theorem lev_2548 : levelOKW cert (cert.levels.getD 2548 dfl) = true := by decide +kernel
theorem lev_2549 : levelOKW cert (cert.levels.getD 2549 dfl) = true := by decide +kernel
theorem lev_2550 : levelOKW cert (cert.levels.getD 2550 dfl) = true := by decide +kernel
theorem lev_2551 : levelOKW cert (cert.levels.getD 2551 dfl) = true := by decide +kernel
theorem lev_2552 : levelOKW cert (cert.levels.getD 2552 dfl) = true := by decide +kernel
theorem lev_2553 : levelOKW cert (cert.levels.getD 2553 dfl) = true := by decide +kernel
theorem lev_2554 : levelOKW cert (cert.levels.getD 2554 dfl) = true := by decide +kernel
theorem lev_2555 : levelOKW cert (cert.levels.getD 2555 dfl) = true := by decide +kernel
theorem lev_2556 : levelOKW cert (cert.levels.getD 2556 dfl) = true := by decide +kernel
theorem lev_2557 : levelOKW cert (cert.levels.getD 2557 dfl) = true := by decide +kernel
theorem lev_2558 : levelOKW cert (cert.levels.getD 2558 dfl) = true := by decide +kernel
theorem lev_2559 : levelOKW cert (cert.levels.getD 2559 dfl) = true := by decide +kernel
theorem lev_2560 : levelOKW cert (cert.levels.getD 2560 dfl) = true := by decide +kernel
theorem lev_2561 : levelOKW cert (cert.levels.getD 2561 dfl) = true := by decide +kernel
theorem lev_2562 : levelOKW cert (cert.levels.getD 2562 dfl) = true := by decide +kernel
theorem lev_2563 : levelOKW cert (cert.levels.getD 2563 dfl) = true := by decide +kernel

theorem st_2520 : stepOKG cert (cert.levels.getD 2520 dfl) (LatG M42 (cert.levels.drop 2520) 0) (cfin % LatG M42 (cert.levels.drop 2520) 0) (cfin % LatG M42 (cert.levels.drop 2520) 1) = true := by decide +kernel
theorem st_2521 : stepOKG cert (cert.levels.getD 2521 dfl) (LatG M42 (cert.levels.drop 2520) 1) (cfin % LatG M42 (cert.levels.drop 2520) 1) (cfin % LatG M42 (cert.levels.drop 2520) 2) = true := by decide +kernel
theorem st_2522 : stepOKG cert (cert.levels.getD 2522 dfl) (LatG M42 (cert.levels.drop 2520) 2) (cfin % LatG M42 (cert.levels.drop 2520) 2) (cfin % LatG M42 (cert.levels.drop 2520) 3) = true := by decide +kernel
theorem st_2523 : stepOKG cert (cert.levels.getD 2523 dfl) (LatG M42 (cert.levels.drop 2520) 3) (cfin % LatG M42 (cert.levels.drop 2520) 3) (cfin % LatG M42 (cert.levels.drop 2520) 4) = true := by decide +kernel
theorem st_2524 : stepOKG cert (cert.levels.getD 2524 dfl) (LatG M42 (cert.levels.drop 2520) 4) (cfin % LatG M42 (cert.levels.drop 2520) 4) (cfin % LatG M42 (cert.levels.drop 2520) 5) = true := by decide +kernel
theorem st_2525 : stepOKG cert (cert.levels.getD 2525 dfl) (LatG M42 (cert.levels.drop 2520) 5) (cfin % LatG M42 (cert.levels.drop 2520) 5) (cfin % LatG M42 (cert.levels.drop 2520) 6) = true := by decide +kernel
theorem st_2526 : stepOKG cert (cert.levels.getD 2526 dfl) (LatG M42 (cert.levels.drop 2520) 6) (cfin % LatG M42 (cert.levels.drop 2520) 6) (cfin % LatG M42 (cert.levels.drop 2520) 7) = true := by decide +kernel
theorem st_2527 : stepOKG cert (cert.levels.getD 2527 dfl) (LatG M42 (cert.levels.drop 2520) 7) (cfin % LatG M42 (cert.levels.drop 2520) 7) (cfin % LatG M42 (cert.levels.drop 2520) 8) = true := by decide +kernel
theorem st_2528 : stepOKG cert (cert.levels.getD 2528 dfl) (LatG M42 (cert.levels.drop 2520) 8) (cfin % LatG M42 (cert.levels.drop 2520) 8) (cfin % LatG M42 (cert.levels.drop 2520) 9) = true := by decide +kernel
theorem st_2529 : stepOKG cert (cert.levels.getD 2529 dfl) (LatG M42 (cert.levels.drop 2520) 9) (cfin % LatG M42 (cert.levels.drop 2520) 9) (cfin % LatG M42 (cert.levels.drop 2520) 10) = true := by decide +kernel
theorem st_2530 : stepOKG cert (cert.levels.getD 2530 dfl) (LatG M42 (cert.levels.drop 2520) 10) (cfin % LatG M42 (cert.levels.drop 2520) 10) (cfin % LatG M42 (cert.levels.drop 2520) 11) = true := by decide +kernel
theorem st_2531 : stepOKG cert (cert.levels.getD 2531 dfl) (LatG M42 (cert.levels.drop 2520) 11) (cfin % LatG M42 (cert.levels.drop 2520) 11) (cfin % LatG M42 (cert.levels.drop 2520) 12) = true := by decide +kernel
theorem st_2532 : stepOKG cert (cert.levels.getD 2532 dfl) (LatG M42 (cert.levels.drop 2520) 12) (cfin % LatG M42 (cert.levels.drop 2520) 12) (cfin % LatG M42 (cert.levels.drop 2520) 13) = true := by decide +kernel
theorem st_2533 : stepOKG cert (cert.levels.getD 2533 dfl) (LatG M42 (cert.levels.drop 2520) 13) (cfin % LatG M42 (cert.levels.drop 2520) 13) (cfin % LatG M42 (cert.levels.drop 2520) 14) = true := by decide +kernel
theorem st_2534 : stepOKG cert (cert.levels.getD 2534 dfl) (LatG M42 (cert.levels.drop 2520) 14) (cfin % LatG M42 (cert.levels.drop 2520) 14) (cfin % LatG M42 (cert.levels.drop 2520) 15) = true := by decide +kernel
theorem st_2535 : stepOKG cert (cert.levels.getD 2535 dfl) (LatG M42 (cert.levels.drop 2520) 15) (cfin % LatG M42 (cert.levels.drop 2520) 15) (cfin % LatG M42 (cert.levels.drop 2520) 16) = true := by decide +kernel
theorem st_2536 : stepOKG cert (cert.levels.getD 2536 dfl) (LatG M42 (cert.levels.drop 2520) 16) (cfin % LatG M42 (cert.levels.drop 2520) 16) (cfin % LatG M42 (cert.levels.drop 2520) 17) = true := by decide +kernel
theorem st_2537 : stepOKG cert (cert.levels.getD 2537 dfl) (LatG M42 (cert.levels.drop 2520) 17) (cfin % LatG M42 (cert.levels.drop 2520) 17) (cfin % LatG M42 (cert.levels.drop 2520) 18) = true := by decide +kernel
theorem st_2538 : stepOKG cert (cert.levels.getD 2538 dfl) (LatG M42 (cert.levels.drop 2520) 18) (cfin % LatG M42 (cert.levels.drop 2520) 18) (cfin % LatG M42 (cert.levels.drop 2520) 19) = true := by decide +kernel
theorem st_2539 : stepOKG cert (cert.levels.getD 2539 dfl) (LatG M42 (cert.levels.drop 2520) 19) (cfin % LatG M42 (cert.levels.drop 2520) 19) (cfin % LatG M42 (cert.levels.drop 2520) 20) = true := by decide +kernel
theorem st_2540 : stepOKG cert (cert.levels.getD 2540 dfl) (LatG M42 (cert.levels.drop 2520) 20) (cfin % LatG M42 (cert.levels.drop 2520) 20) (cfin % LatG M42 (cert.levels.drop 2520) 21) = true := by decide +kernel
theorem st_2541 : stepOKG cert (cert.levels.getD 2541 dfl) (LatG M42 (cert.levels.drop 2520) 21) (cfin % LatG M42 (cert.levels.drop 2520) 21) (cfin % LatG M42 (cert.levels.drop 2520) 22) = true := by decide +kernel
theorem st_2542 : stepOKG cert (cert.levels.getD 2542 dfl) (LatG M42 (cert.levels.drop 2520) 22) (cfin % LatG M42 (cert.levels.drop 2520) 22) (cfin % LatG M42 (cert.levels.drop 2520) 23) = true := by decide +kernel
theorem st_2543 : stepOKG cert (cert.levels.getD 2543 dfl) (LatG M42 (cert.levels.drop 2520) 23) (cfin % LatG M42 (cert.levels.drop 2520) 23) (cfin % LatG M42 (cert.levels.drop 2520) 24) = true := by decide +kernel
theorem st_2544 : stepOKG cert (cert.levels.getD 2544 dfl) (LatG M42 (cert.levels.drop 2520) 24) (cfin % LatG M42 (cert.levels.drop 2520) 24) (cfin % LatG M42 (cert.levels.drop 2520) 25) = true := by decide +kernel
theorem st_2545 : stepOKG cert (cert.levels.getD 2545 dfl) (LatG M42 (cert.levels.drop 2520) 25) (cfin % LatG M42 (cert.levels.drop 2520) 25) (cfin % LatG M42 (cert.levels.drop 2520) 26) = true := by decide +kernel
theorem st_2546 : stepOKG cert (cert.levels.getD 2546 dfl) (LatG M42 (cert.levels.drop 2520) 26) (cfin % LatG M42 (cert.levels.drop 2520) 26) (cfin % LatG M42 (cert.levels.drop 2520) 27) = true := by decide +kernel
theorem st_2547 : stepOKG cert (cert.levels.getD 2547 dfl) (LatG M42 (cert.levels.drop 2520) 27) (cfin % LatG M42 (cert.levels.drop 2520) 27) (cfin % LatG M42 (cert.levels.drop 2520) 28) = true := by decide +kernel
theorem st_2548 : stepOKG cert (cert.levels.getD 2548 dfl) (LatG M42 (cert.levels.drop 2520) 28) (cfin % LatG M42 (cert.levels.drop 2520) 28) (cfin % LatG M42 (cert.levels.drop 2520) 29) = true := by decide +kernel
theorem st_2549 : stepOKG cert (cert.levels.getD 2549 dfl) (LatG M42 (cert.levels.drop 2520) 29) (cfin % LatG M42 (cert.levels.drop 2520) 29) (cfin % LatG M42 (cert.levels.drop 2520) 30) = true := by decide +kernel
theorem st_2550 : stepOKG cert (cert.levels.getD 2550 dfl) (LatG M42 (cert.levels.drop 2520) 30) (cfin % LatG M42 (cert.levels.drop 2520) 30) (cfin % LatG M42 (cert.levels.drop 2520) 31) = true := by decide +kernel
theorem st_2551 : stepOKG cert (cert.levels.getD 2551 dfl) (LatG M42 (cert.levels.drop 2520) 31) (cfin % LatG M42 (cert.levels.drop 2520) 31) (cfin % LatG M42 (cert.levels.drop 2520) 32) = true := by decide +kernel
theorem st_2552 : stepOKG cert (cert.levels.getD 2552 dfl) (LatG M42 (cert.levels.drop 2520) 32) (cfin % LatG M42 (cert.levels.drop 2520) 32) (cfin % LatG M42 (cert.levels.drop 2520) 33) = true := by decide +kernel
theorem st_2553 : stepOKG cert (cert.levels.getD 2553 dfl) (LatG M42 (cert.levels.drop 2520) 33) (cfin % LatG M42 (cert.levels.drop 2520) 33) (cfin % LatG M42 (cert.levels.drop 2520) 34) = true := by decide +kernel
theorem st_2554 : stepOKG cert (cert.levels.getD 2554 dfl) (LatG M42 (cert.levels.drop 2520) 34) (cfin % LatG M42 (cert.levels.drop 2520) 34) (cfin % LatG M42 (cert.levels.drop 2520) 35) = true := by decide +kernel
theorem st_2555 : stepOKG cert (cert.levels.getD 2555 dfl) (LatG M42 (cert.levels.drop 2520) 35) (cfin % LatG M42 (cert.levels.drop 2520) 35) (cfin % LatG M42 (cert.levels.drop 2520) 36) = true := by decide +kernel
theorem st_2556 : stepOKG cert (cert.levels.getD 2556 dfl) (LatG M42 (cert.levels.drop 2520) 36) (cfin % LatG M42 (cert.levels.drop 2520) 36) (cfin % LatG M42 (cert.levels.drop 2520) 37) = true := by decide +kernel
theorem st_2557 : stepOKG cert (cert.levels.getD 2557 dfl) (LatG M42 (cert.levels.drop 2520) 37) (cfin % LatG M42 (cert.levels.drop 2520) 37) (cfin % LatG M42 (cert.levels.drop 2520) 38) = true := by decide +kernel
theorem st_2558 : stepOKG cert (cert.levels.getD 2558 dfl) (LatG M42 (cert.levels.drop 2520) 38) (cfin % LatG M42 (cert.levels.drop 2520) 38) (cfin % LatG M42 (cert.levels.drop 2520) 39) = true := by decide +kernel
theorem st_2559 : stepOKG cert (cert.levels.getD 2559 dfl) (LatG M42 (cert.levels.drop 2520) 39) (cfin % LatG M42 (cert.levels.drop 2520) 39) (cfin % LatG M42 (cert.levels.drop 2520) 40) = true := by decide +kernel
theorem st_2560 : stepOKG cert (cert.levels.getD 2560 dfl) (LatG M42 (cert.levels.drop 2520) 40) (cfin % LatG M42 (cert.levels.drop 2520) 40) (cfin % LatG M42 (cert.levels.drop 2520) 41) = true := by decide +kernel
theorem st_2561 : stepOKG cert (cert.levels.getD 2561 dfl) (LatG M42 (cert.levels.drop 2520) 41) (cfin % LatG M42 (cert.levels.drop 2520) 41) (cfin % LatG M42 (cert.levels.drop 2520) 42) = true := by decide +kernel
theorem st_2562 : stepOKG cert (cert.levels.getD 2562 dfl) (LatG M42 (cert.levels.drop 2520) 42) (cfin % LatG M42 (cert.levels.drop 2520) 42) (cfin % LatG M42 (cert.levels.drop 2520) 43) = true := by decide +kernel
theorem st_2563 : stepOKG cert (cert.levels.getD 2563 dfl) (LatG M42 (cert.levels.drop 2520) 43) (cfin % LatG M42 (cert.levels.drop 2520) 43) (cfin % LatG M42 (cert.levels.drop 2520) 44) = true := by decide +kernel

theorem levChunk42 : ∀ k, 2520 ≤ k → k < 2564 → levelOKW cert (cert.levels.getD k dfl) = true := by
  intro k h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, k = 2520 + i := ⟨k - 2520, by omega⟩
  match i, (by omega : i < 44) with
  | 0, _ => exact lev_2520
  | 1, _ => exact lev_2521
  | 2, _ => exact lev_2522
  | 3, _ => exact lev_2523
  | 4, _ => exact lev_2524
  | 5, _ => exact lev_2525
  | 6, _ => exact lev_2526
  | 7, _ => exact lev_2527
  | 8, _ => exact lev_2528
  | 9, _ => exact lev_2529
  | 10, _ => exact lev_2530
  | 11, _ => exact lev_2531
  | 12, _ => exact lev_2532
  | 13, _ => exact lev_2533
  | 14, _ => exact lev_2534
  | 15, _ => exact lev_2535
  | 16, _ => exact lev_2536
  | 17, _ => exact lev_2537
  | 18, _ => exact lev_2538
  | 19, _ => exact lev_2539
  | 20, _ => exact lev_2540
  | 21, _ => exact lev_2541
  | 22, _ => exact lev_2542
  | 23, _ => exact lev_2543
  | 24, _ => exact lev_2544
  | 25, _ => exact lev_2545
  | 26, _ => exact lev_2546
  | 27, _ => exact lev_2547
  | 28, _ => exact lev_2548
  | 29, _ => exact lev_2549
  | 30, _ => exact lev_2550
  | 31, _ => exact lev_2551
  | 32, _ => exact lev_2552
  | 33, _ => exact lev_2553
  | 34, _ => exact lev_2554
  | 35, _ => exact lev_2555
  | 36, _ => exact lev_2556
  | 37, _ => exact lev_2557
  | 38, _ => exact lev_2558
  | 39, _ => exact lev_2559
  | 40, _ => exact lev_2560
  | 41, _ => exact lev_2561
  | 42, _ => exact lev_2562
  | 43, _ => exact lev_2563
  | _+44, h => omega

theorem stChunk42 : ∀ i, i < 44 → stepOKG cert (cert.levels.getD (2520 + i) dfl) (LatG M42 (cert.levels.drop 2520) i)
    (cfin % LatG M42 (cert.levels.drop 2520) i) (cfin % LatG M42 (cert.levels.drop 2520) (i+1)) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact st_2520
  | 1, _ => exact st_2521
  | 2, _ => exact st_2522
  | 3, _ => exact st_2523
  | 4, _ => exact st_2524
  | 5, _ => exact st_2525
  | 6, _ => exact st_2526
  | 7, _ => exact st_2527
  | 8, _ => exact st_2528
  | 9, _ => exact st_2529
  | 10, _ => exact st_2530
  | 11, _ => exact st_2531
  | 12, _ => exact st_2532
  | 13, _ => exact st_2533
  | 14, _ => exact st_2534
  | 15, _ => exact st_2535
  | 16, _ => exact st_2536
  | 17, _ => exact st_2537
  | 18, _ => exact st_2538
  | 19, _ => exact st_2539
  | 20, _ => exact st_2540
  | 21, _ => exact st_2541
  | 22, _ => exact st_2542
  | 23, _ => exact st_2543
  | 24, _ => exact st_2544
  | 25, _ => exact st_2545
  | 26, _ => exact st_2546
  | 27, _ => exact st_2547
  | 28, _ => exact st_2548
  | 29, _ => exact st_2549
  | 30, _ => exact st_2550
  | 31, _ => exact st_2551
  | 32, _ => exact st_2552
  | 33, _ => exact st_2553
  | 34, _ => exact st_2554
  | 35, _ => exact st_2555
  | 36, _ => exact st_2556
  | 37, _ => exact st_2557
  | 38, _ => exact st_2558
  | 39, _ => exact st_2559
  | 40, _ => exact st_2560
  | 41, _ => exact st_2561
  | 42, _ => exact st_2562
  | 43, _ => exact st_2563
  | _+44, h => omega

end NewHardE10000
