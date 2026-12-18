/-!
# Beat reduction for two equal-amplitude waves (Lean 4 core, no Mathlib)

A Gaussian integer is a pair of integers.  For P = c·zⁿ and Q = d·wⁿ with
N(c) = N(d) and N(z) = N(w) the two "waves" 2·Re P and 2·Re Q have equal amplitude.
The beat identity

  4 (Re P + Re Q)² · N(P)³ = N(N(P) + P·Q) · N(N(P) + P·conj Q)

is the exact integer form of  cos X + cos Y = 2 cos((X+Y)/2) cos((X-Y)/2).
From it, a zero of  t + 2 Re P + 2 Re Q  forces one of the two "beat norms"
B₁ = N(N(P)+PQ), B₂ = N(N(P)+P·conj Q) to be small.  A lower bound for B₁ and B₂
(supplied by Baker's method, as a hypothesis) then excludes zeros.
-/
namespace Beat

structure G where
  re : Int
  im : Int
deriving DecidableEq, Repr

def G.mul (a b : G) : G := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def G.conj (a : G) : G := ⟨a.re, -a.im⟩
def G.nrm (a : G) : Int := a.re * a.re + a.im * a.im

def gpow (z : G) : Nat → G
  | 0 => ⟨1, 0⟩
  | n + 1 => G.mul (gpow z n) z

theorem msn (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    simpa [Int.neg_mul_neg] using this

theorem G.ext' {a b : G} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

theorem nrm_mul (a b : G) : (G.mul a b).nrm = a.nrm * b.nrm := by
  simp only [G.mul, G.nrm]; grind

theorem nrm_nonneg (a : G) : 0 ≤ a.nrm := by
  simp only [G.nrm]
  have h1 : 0 ≤ a.re * a.re := msn a.re
  have h2 : 0 ≤ a.im * a.im := msn a.im
  omega

theorem nrm_gpow (z : G) (n : Nat) : (gpow z n).nrm = z.nrm ^ n := by
  induction n with
  | zero => simp [gpow, G.nrm]
  | succ n ih => simp only [gpow, nrm_mul, ih, Int.pow_succ]

theorem mul_assoc' (a b c : G) : G.mul (G.mul a b) c = G.mul a (G.mul b c) := by
  apply G.ext' <;> simp only [G.mul] <;> grind

theorem mul_comm' (a b : G) : G.mul a b = G.mul b a := by
  apply G.ext' <;> simp only [G.mul] <;> grind

theorem gpow_add (z : G) (m n : Nat) : gpow z (m + n) = G.mul (gpow z m) (gpow z n) := by
  induction n with
  | zero => apply G.ext' <;> simp [gpow, G.mul]
  | succ n ih => rw [← Nat.add_assoc, gpow, ih, gpow, mul_assoc']

/-- The two beat norms. -/
def B1 (P Q : G) : Int := G.nrm ⟨P.nrm + (G.mul P Q).re, (G.mul P Q).im⟩
def B2 (P Q : G) : Int := G.nrm ⟨P.nrm + (G.mul P Q.conj).re, (G.mul P Q.conj).im⟩

/-- **Beat identity** (exact form of cos X + cos Y = 2 cos((X+Y)/2) cos((X−Y)/2)). -/
theorem beat_identity (P Q : G) (h : P.nrm = Q.nrm) :
    4 * (P.re + Q.re) * (P.re + Q.re) * (P.nrm * P.nrm * P.nrm) = B1 P Q * B2 P Q := by
  simp only [B1, B2, G.nrm, G.mul, G.conj] at *
  grind

/-- A zero of `t + 2 Re P + 2 Re Q` pins the product of the beat norms. -/
theorem zero_product (t : Int) (P Q : G) (h : P.nrm = Q.nrm)
    (hz : t + 2 * P.re + 2 * Q.re = 0) :
    B1 P Q * B2 P Q = t * t * (P.nrm * P.nrm * P.nrm) := by
  rw [← beat_identity P Q h]
  have : 2 * (P.re + Q.re) = -t := by omega
  have e : 4 * (P.re + Q.re) * (P.re + Q.re) = t * t := by
    calc 4 * (P.re + Q.re) * (P.re + Q.re) = (2 * (P.re + Q.re)) * (2 * (P.re + Q.re)) := by grind
      _ = t * t := by rw [this]; grind
  rw [e]

theorem B1_nonneg (P Q : G) : 0 ≤ B1 P Q := nrm_nonneg _
theorem B2_nonneg (P Q : G) : 0 ≤ B2 P Q := nrm_nonneg _

/-- **Conditional exclusion.**  If both beat norms are at least N(P)²/L (Baker's lower
bound, written without division) and L²·t² < N(P) (growth), there is no zero. -/
theorem no_zero (t : Int) (P Q : G) (L : Int) (h : P.nrm = Q.nrm)
    (hL : 0 ≤ L)
    (hB1 : P.nrm * P.nrm ≤ L * B1 P Q) (hB2 : P.nrm * P.nrm ≤ L * B2 P Q)
    (hg : L * L * (t * t) < P.nrm) :
    t + 2 * P.re + 2 * Q.re ≠ 0 := by
  intro hz
  have hp := zero_product t P Q h hz
  have n0 : 0 ≤ P.nrm := nrm_nonneg P
  have s0 : 0 ≤ P.nrm * P.nrm := Int.mul_nonneg n0 n0
  -- (N²)² ≤ (L B1)(L B2) = L² · t² · N³
  have hm : P.nrm * P.nrm * (P.nrm * P.nrm) ≤ (L * B1 P Q) * (L * B2 P Q) :=
    Int.mul_le_mul hB1 hB2 s0 (Int.mul_nonneg hL (B1_nonneg P Q))
  have e : (L * B1 P Q) * (L * B2 P Q) = (L * L * (t * t)) * (P.nrm * P.nrm * P.nrm) := by
    have : (L * B1 P Q) * (L * B2 P Q) = (L * L) * (B1 P Q * B2 P Q) := by grind
    rw [this, hp]; grind
  rw [e] at hm
  -- N > 0, so divide by N³:  N ≤ L² t²
  have npos : 0 < P.nrm := by
    have : 0 ≤ L * L * (t * t) := Int.mul_nonneg (Int.mul_nonneg hL hL) (msn t)
    omega
  have c3 : 0 < P.nrm * P.nrm * P.nrm := Int.mul_pos (Int.mul_pos npos npos) npos
  have hm' : P.nrm * (P.nrm * P.nrm * P.nrm) ≤ (L * L * (t * t)) * (P.nrm * P.nrm * P.nrm) := by
    have : P.nrm * P.nrm * (P.nrm * P.nrm) = P.nrm * (P.nrm * P.nrm * P.nrm) := by grind
    rw [← this]; exact hm
  have := Int.le_of_mul_le_mul_right hm' c3
  omega

/-- The wave form used for a sequence: t(n) + 2 Re(c zⁿ) + 2 Re(d wⁿ). -/
def wave (t : Nat → Int) (c z d w : G) (n : Nat) : Int :=
  t n + 2 * (G.mul c (gpow z n)).re + 2 * (G.mul d (gpow w n)).re

/-- **Sequence version.**  Equal amplitudes and equal radii; L(n) is any function giving
Baker's lower bound for the beat norms and beating the target from `n₀` on.
Then the wave form has no zero at any n ≥ n₀. -/
theorem wave_no_zero (t : Nat → Int) (c z d w : G) (L : Nat → Int) (n₀ : Nat)
    (hc : c.nrm = d.nrm) (hzw : z.nrm = w.nrm)
    (hL : ∀ n, 0 ≤ L n)
    (hB1 : ∀ n, n₀ ≤ n → (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm
        ≤ L n * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)))
    (hB2 : ∀ n, n₀ ≤ n → (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm
        ≤ L n * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))
    (hg : ∀ n, n₀ ≤ n → L n * L n * (t n * t n) < c.nrm * z.nrm ^ n) :
    ∀ n, n₀ ≤ n → wave t c z d w n ≠ 0 := by
  intro n hn
  have hP : (G.mul c (gpow z n)).nrm = c.nrm * z.nrm ^ n := by rw [nrm_mul, nrm_gpow]
  have hQ : (G.mul d (gpow w n)).nrm = d.nrm * w.nrm ^ n := by rw [nrm_mul, nrm_gpow]
  apply no_zero (t n) _ _ (L n)
  · rw [hP, hQ, hc, hzw]
  · exact hL n
  · exact hB1 n hn
  · exact hB2 n hn
  · rw [hP]; exact hg n hn

/-- **Exclusion, sharp form.**  If each beat norm squared exceeds t²·N(P)³, there is no zero.
(This is |1 + κγⁿ| > (t²/N(P))^{1/4}, the form that Baker's method plus reduction proves.) -/
theorem no_zero_sharp (t : Int) (P Q : G) (h : P.nrm = Q.nrm)
    (h1 : t * t * (P.nrm * P.nrm * P.nrm) < B1 P Q * B1 P Q)
    (h2 : t * t * (P.nrm * P.nrm * P.nrm) < B2 P Q * B2 P Q) :
    t + 2 * P.re + 2 * Q.re ≠ 0 := by
  intro hz
  have hp := zero_product t P Q h hz
  have b1 := B1_nonneg P Q
  have b2 := B2_nonneg P Q
  have x0 : 0 ≤ t * t * (P.nrm * P.nrm * P.nrm) := by
    rw [← hp]; exact Int.mul_nonneg b1 b2
  -- X < B1², X < B2², X ≥ 0  ⟹  X² < (B1 B2)² = X²
  have m : t * t * (P.nrm * P.nrm * P.nrm) * (t * t * (P.nrm * P.nrm * P.nrm))
      < (B1 P Q * B1 P Q) * (B2 P Q * B2 P Q) :=
    by
      have hb : 0 < B2 P Q * B2 P Q := by omega
      have s1 : t * t * (P.nrm * P.nrm * P.nrm) * (t * t * (P.nrm * P.nrm * P.nrm))
          ≤ t * t * (P.nrm * P.nrm * P.nrm) * (B2 P Q * B2 P Q) :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h2) x0
      have s2 : t * t * (P.nrm * P.nrm * P.nrm) * (B2 P Q * B2 P Q) < (B1 P Q * B1 P Q) * (B2 P Q * B2 P Q) :=
        Int.mul_lt_mul_of_pos_right h1 hb
      omega
  have e : (B1 P Q * B1 P Q) * (B2 P Q * B2 P Q) = (B1 P Q * B2 P Q) * (B1 P Q * B2 P Q) := by grind
  rw [e, hp] at m
  exact Int.lt_irrefl _ m

/-- Sequence version of the sharp form. -/
theorem wave_no_zero_sharp (t : Nat → Int) (c z d w : G) (n₀ : Nat)
    (hc : c.nrm = d.nrm) (hzw : z.nrm = w.nrm)
    (h1 : ∀ n, n₀ ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)))
    (h2 : ∀ n, n₀ ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n))) :
    ∀ n, n₀ ≤ n → wave t c z d w n ≠ 0 := by
  intro n hn
  apply no_zero_sharp (t n) _ _ _ (h1 n hn) (h2 n hn)
  rw [nrm_mul, nrm_gpow, nrm_mul, nrm_gpow, hc, hzw]

end Beat

#print axioms Beat.beat_identity
#print axioms Beat.wave_no_zero
#print axioms Beat.wave_no_zero_sharp
