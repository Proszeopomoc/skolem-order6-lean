/-! Modular barrier for the SKOLEM-tool "New Hard" order-6 sequence:
for every prime p < 1000 some term is divisible by p, so no congruence
modulo a prime below 1000 can show that the sequence has no zero.
Lean 4, no Mathlib. -/
namespace NewHardBarrier

abbrev S := Int × Int × Int × Int × Int × Int

def step (s : S) : S :=
  (s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2,
   10*s.2.2.2.2.2 - 19*s.2.2.2.2.1 + 532*s.2.2.2.1 - 5267*s.2.2.1 + 8970*s.2.1 - 4225*s.1)

def st : Nat → S
  | 0 => (76, 499, 4134, 37393, 228720, 1799543)
  | n+1 => step (st n)

def u (n : Nat) : Int := (st n).1

theorem u_rec (n : Nat) : u (n+6) = 10*u (n+5) - 19*u (n+4) + 532*u (n+3)
    - 5267*u (n+2) + 8970*u (n+1) - 4225*u n := rfl

theorem u_init : u 0 = 76 ∧ u 1 = 499 ∧ u 2 = 4134 ∧ u 3 = 37393 ∧ u 4 = 228720 ∧ u 5 = 1799543 := by decide

def isPrimeB (p : Nat) : Bool := 2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

def wit (p : Nat) : Nat :=
  match p with
  | 2 => 0
  | 3 => 2
  | 5 => 4
  | 7 => 6
  | 11 => 26
  | 13 => 2
  | 17 => 8
  | 19 => 0
  | 23 => 5
  | 29 => 44
  | 31 => 98
  | 37 => 12
  | 41 => 19
  | 43 => 49
  | 47 => 126
  | 53 => 2
  | 59 => 92
  | 61 => 3
  | 67 => 59
  | 71 => 14
  | 73 => 46
  | 79 => 67
  | 83 => 88
  | 89 => 234
  | 97 => 43
  | 101 => 60
  | 103 => 18
  | 107 => 45
  | 109 => 250
  | 113 => 133
  | 127 => 22
  | 131 => 226
  | 137 => 71
  | 139 => 134
  | 149 => 169
  | 151 => 24
  | 157 => 120
  | 163 => 317
  | 167 => 388
  | 173 => 65
  | 179 => 74
  | 181 => 226
  | 191 => 125
  | 193 => 464
  | 197 => 36
  | 199 => 99
  | 211 => 144
  | 223 => 98
  | 227 => 52
  | 229 => 100
  | 233 => 503
  | 239 => 37
  | 241 => 43
  | 251 => 287
  | 257 => 262
  | 263 => 144
  | 269 => 400
  | 271 => 576
  | 277 => 657
  | 281 => 405
  | 283 => 570
  | 293 => 143
  | 307 => 68
  | 311 => 518
  | 313 => 461
  | 317 => 672
  | 331 => 608
  | 337 => 59
  | 347 => 397
  | 349 => 191
  | 353 => 185
  | 359 => 31
  | 367 => 495
  | 373 => 475
  | 379 => 335
  | 383 => 158
  | 389 => 228
  | 397 => 1032
  | 401 => 555
  | 409 => 39
  | 419 => 124
  | 421 => 568
  | 431 => 106
  | 433 => 310
  | 439 => 404
  | 443 => 855
  | 449 => 159
  | 457 => 618
  | 461 => 440
  | 463 => 646
  | 467 => 500
  | 479 => 273
  | 487 => 260
  | 491 => 693
  | 499 => 1
  | 503 => 38
  | 509 => 684
  | 521 => 308
  | 523 => 160
  | 541 => 41
  | 547 => 79
  | 557 => 781
  | 563 => 1559
  | 569 => 604
  | 571 => 88
  | 577 => 141
  | 587 => 87
  | 593 => 204
  | 599 => 100
  | 601 => 162
  | 607 => 888
  | 613 => 3
  | 617 => 51
  | 619 => 165
  | 631 => 64
  | 641 => 701
  | 643 => 421
  | 647 => 1532
  | 653 => 477
  | 659 => 721
  | 661 => 200
  | 673 => 55
  | 677 => 332
  | 683 => 91
  | 691 => 1893
  | 701 => 378
  | 709 => 604
  | 719 => 18
  | 727 => 87
  | 733 => 233
  | 739 => 126
  | 743 => 211
  | 751 => 1648
  | 757 => 3398
  | 761 => 731
  | 769 => 2199
  | 773 => 1207
  | 787 => 777
  | 797 => 650
  | 809 => 216
  | 811 => 298
  | 821 => 2026
  | 823 => 1832
  | 827 => 556
  | 829 => 643
  | 839 => 564
  | 853 => 970
  | 857 => 1488
  | 859 => 13
  | 863 => 753
  | 877 => 753
  | 881 => 1722
  | 883 => 327
  | 887 => 260
  | 907 => 148
  | 911 => 552
  | 919 => 287
  | 929 => 463
  | 937 => 235
  | 941 => 429
  | 947 => 1283
  | 953 => 4
  | 967 => 376
  | 971 => 1583
  | 977 => 227
  | 983 => 320
  | 991 => 484
  | 997 => 383
  | _ => 0

def check : Bool := (List.range 1000).all (fun p => !isPrimeB p || u (wit p) % (p:Int) == 0)

set_option maxRecDepth 200000 in
theorem check_ok : check = true := by decide +kernel

theorem every_prime_divides_u (p : Nat) (hp : p < 1000) (hpr : isPrimeB p = true) :
    ∃ n, (p:Int) ∣ u n := by
  have h := check_ok
  simp only [check, List.all_eq_true, List.mem_range] at h
  have hp' := h p hp
  simp [hpr] at hp'
  exact ⟨wit p, Int.dvd_of_emod_eq_zero hp'⟩

theorem recurrence_equal (v : Nat → Int)
    (hi : v 0 = 76 ∧ v 1 = 499 ∧ v 2 = 4134 ∧ v 3 = 37393 ∧ v 4 = 228720 ∧ v 5 = 1799543)
    (hr : ∀ n, v (n+6) = 10*v (n+5) - 19*v (n+4) + 532*v (n+3)
      - 5267*v (n+2) + 8970*v (n+1) - 4225*v n) (n : Nat) : v n = u n := by
  by_cases h : n < 6
  · have hh : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hi
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [u_init]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n-6, by omega⟩
    rw [hr, u_rec, recurrence_equal v hi hr m, recurrence_equal v hi hr (m+1),
      recurrence_equal v hi hr (m+2), recurrence_equal v hi hr (m+3),
      recurrence_equal v hi hr (m+4), recurrence_equal v hi hr (m+5)]
termination_by n
decreasing_by all_goals omega

/-- Barrier: for the New Hard recurrence and every prime p < 1000 there is
an index n with p ∣ u(n). Hence no congruence modulo such a prime excludes
a zero. -/
theorem barrier (v : Nat → Int)
    (hi : v 0 = 76 ∧ v 1 = 499 ∧ v 2 = 4134 ∧ v 3 = 37393 ∧ v 4 = 228720 ∧ v 5 = 1799543)
    (hr : ∀ n, v (n+6) = 10*v (n+5) - 19*v (n+4) + 532*v (n+3)
      - 5267*v (n+2) + 8970*v (n+1) - 4225*v n)
    (p : Nat) (hp : p < 1000) (hpr : isPrimeB p = true) : ∃ n, (p:Int) ∣ v n := by
  obtain ⟨n, hn⟩ := every_prime_divides_u p hp hpr
  exact ⟨n, by rw [recurrence_equal v hi hr n]; exact hn⟩

theorem count_primes : ((List.range 1000).filter isPrimeB).length = 168 := by decide +kernel

end NewHardBarrier
#print axioms NewHardBarrier.barrier
#print axioms NewHardBarrier.count_primes
