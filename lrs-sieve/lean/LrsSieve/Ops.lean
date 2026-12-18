/-!
# Polynomials as shift operators on integer sequences

A polynomial is a list of integer coefficients, lowest degree first.
`ap A s n = Σ_i A[i] * s (n+i)` applies the polynomial `A(E)` of the shift
operator `E` to the sequence `s`.  Everything here is elementary list
induction; no Mathlib.

Author: Claude (Anthropic), 2026-12-18, for Michał Machura's lrs-sieve.
-/
namespace LrsSieve

def ap : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: A, s, n => c * s n + ap A s (n+1)

def padd : List Int → List Int → List Int
  | [], B => B
  | a :: A, [] => a :: A
  | a :: A, b :: B => (a+b) :: padd A B

def smul (c : Int) (A : List Int) : List Int := A.map (c * ·)

def zeros : Nat → List Int
  | 0 => []
  | k+1 => 0 :: zeros k

/-- Product, by recursion on the first factor. -/
def pmul : List Int → List Int → List Int
  | [], _ => []
  | c :: A, B => padd (smul c B) (0 :: pmul A B)

theorem ap_shift (A : List Int) (s : Nat → Int) (f : Nat) :
    ∀ n, ap A (fun m => s (m+f)) n = ap A s (n+f) := by
  induction A with
  | nil => intro n; rfl
  | cons c A ih =>
    intro n
    simp only [ap]
    rw [ih (n+1), show n+1+f = n+f+1 by omega]

theorem ap_add (A : List Int) (s t : Nat → Int) :
    ∀ n, ap A (fun m => s m + t m) n = ap A s n + ap A t n := by
  induction A with
  | nil => intro n; simp [ap]
  | cons c A ih =>
    intro n; simp only [ap]; rw [ih]; grind

theorem ap_sub (A : List Int) (s t : Nat → Int) :
    ∀ n, ap A (fun m => s m - t m) n = ap A s n - ap A t n := by
  induction A with
  | nil => intro n; simp [ap]
  | cons c A ih =>
    intro n; simp only [ap]; rw [ih]; grind

theorem ap_scale (A : List Int) (k : Int) (s : Nat → Int) :
    ∀ n, ap A (fun m => k * s m) n = k * ap A s n := by
  induction A with
  | nil => intro n; simp [ap]
  | cons c A ih =>
    intro n; simp only [ap]; rw [ih]; grind

theorem ap_padd (A B : List Int) (s : Nat → Int) :
    ∀ n, ap (padd A B) s n = ap A s n + ap B s n := by
  induction A generalizing B with
  | nil => intro n; simp [padd, ap]
  | cons a A ih =>
    intro n
    cases B with
    | nil => simp [padd, ap]
    | cons b B => simp only [padd, ap]; rw [ih]; grind

theorem ap_smul (c : Int) (A : List Int) (s : Nat → Int) :
    ∀ n, ap (smul c A) s n = c * ap A s n := by
  induction A with
  | nil => intro n; simp [smul, ap]
  | cons a A ih =>
    intro n
    have := ih (n+1)
    simp only [smul, List.map, ap] at *
    rw [this]; grind

theorem ap_zeros_append (k : Nat) (B : List Int) (s : Nat → Int) :
    ∀ n, ap (zeros k ++ B) s n = ap B s (n+k) := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    simp only [zeros, List.cons_append, ap]
    rw [ih (n+1), show n+1+k = n+(k+1) by omega]; simp

theorem ap_append (A B : List Int) (s : Nat → Int) :
    ∀ n, ap (A ++ B) s n = ap A s n + ap B s (n + A.length) := by
  induction A with
  | nil => intro n; simp [ap]
  | cons a A ih =>
    intro n
    simp only [List.cons_append, ap, List.length_cons]
    rw [ih (n+1), show n+1+A.length = n+(A.length+1) by omega]; grind

/-- `ap (A*B) = A(E) ∘ B(E)`. -/
theorem ap_pmul (A B : List Int) (s : Nat → Int) :
    ∀ n, ap (pmul A B) s n = ap A (ap B s) n := by
  induction A with
  | nil => intro n; rfl
  | cons c A ih =>
    intro n
    simp only [pmul, ap_padd, ap_smul, ap]
    rw [ih (n+1)]; grind

/-- Shift operators commute. -/
theorem ap_comm (A B : List Int) (s : Nat → Int) :
    ∀ n, ap A (ap B s) n = ap B (ap A s) n := by
  induction A with
  | nil =>
    intro n
    show (0:Int) = ap B (fun _ => 0) n
    have := ap_scale B 0 s n
    simp only [Int.zero_mul] at this
    exact this.symm
  | cons c A ih =>
    intro n
    simp only [ap]
    rw [ih (n+1)]
    have h1 : ap B (fun m => c * s m + ap A s (m+1)) n
        = c * ap B s n + ap B (fun m => ap A s (m+1)) n := by
      rw [ap_add B (fun m => c * s m) (fun m => ap A s (m+1)), ap_scale]
    rw [h1, ap_shift B (ap A s) 1 n]

/-- Only the window `[n, n + A.length)` of the sequence matters. -/
theorem ap_congr (A : List Int) (s t : Nat → Int) :
    ∀ n, (∀ i, n ≤ i → i < n + A.length → s i = t i) → ap A s n = ap A t n := by
  induction A with
  | nil => intro n _; rfl
  | cons c A ih =>
    intro n h
    simp only [ap, List.length_cons] at *
    rw [h n (by omega) (by omega), ih (n+1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem ap_dvd (A : List Int) (q : Int) (s : Nat → Int) :
    ∀ n, (∀ m, q ∣ s m) → q ∣ ap A s n := by
  induction A with
  | nil => intro n _; exact Int.dvd_zero q
  | cons c A ih =>
    intro n h
    simp only [ap]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (h n)) (ih (n+1) h)

end LrsSieve
