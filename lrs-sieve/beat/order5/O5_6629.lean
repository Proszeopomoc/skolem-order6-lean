import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_6629:
u(n) = (-67)·u(n-1) + (-1760)·u(n-2) + (-20480)·u(n-3) + (-62959)·u(n-4) + (426387)·u(n-5), initial values [11, -123, -153, 42873, -1258149];
closed form u(n) = (-1) * (3)^n + 2Re((3+-3i)·(-19+4i)^n) + 2Re((3+-3i)·(-16+11i)^n).
Zeros: []. Reduced bound N1 = 43. -/
namespace O5_6629
open Beat

def u : Nat → Int
  | 0 => 11
  | 1 => -123
  | 2 => -153
  | 3 => 42873
  | 4 => -1258149
  | n+5 => (-67) * u (n+4) + (-1760) * u (n+3) + (-20480) * u (n+2) + (-62959) * u (n+1) + (426387) * u (n+0)

def c : G := ⟨3, -3⟩
def z : G := ⟨-19, 4⟩
def d : G := ⟨3, -3⟩
def w : G := ⟨-16, 11⟩
def t (n : Nat) : Int := (-1) * (3)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-67) * W (n+4) + (-1760) * W (n+3) + (-20480) * W (n+2) + (-62959) * W (n+1) + (426387) * W (n+0) := by
  simp only [W, wave, t, Int.pow_add, Beat.gpow_add z n 1, Beat.gpow_add w n 1, Beat.gpow_add z n 2, Beat.gpow_add w n 2, Beat.gpow_add z n 3, Beat.gpow_add w n 3, Beat.gpow_add z n 4, Beat.gpow_add w n 4, Beat.gpow_add z n 5, Beat.gpow_add w n 5]
  simp only [gpow, G.mul, c, d, z, w]
  grind

theorem eq : ∀ n, u n = W n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n+5 => by
      rw [W_rec]; simp only [u]; rw [eq (n+4), eq (n+3), eq (n+2), eq (n+1), eq (n+0)]

/-- Finite part, checked by the kernel. -/
theorem finite : ∀ n, n < 43 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 43 on. -/
theorem full
    (h1 : (∀ n, 43 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 43 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 43
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 43 (by decide) (by decide) h1 h2 n (by omega))

end O5_6629
#print axioms O5_6629.full
