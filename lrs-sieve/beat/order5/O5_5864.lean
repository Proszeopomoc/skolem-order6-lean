import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_5864:
u(n) = (-64)·u(n-1) + (-1662)·u(n-2) + (-20502)·u(n-3) + (-85045)·u(n-4) + (266450)·u(n-5), initial values [14, -104, -328, 31984, -504052];
closed form u(n) = (2) * (2)^n + 2Re((3+-3i)·(-19+2i)^n) + 2Re((3+-3i)·(-14+13i)^n).
Zeros: []. Reduced bound N1 = 35. -/
namespace O5_5864
open Beat

def u : Nat → Int
  | 0 => 14
  | 1 => -104
  | 2 => -328
  | 3 => 31984
  | 4 => -504052
  | n+5 => (-64) * u (n+4) + (-1662) * u (n+3) + (-20502) * u (n+2) + (-85045) * u (n+1) + (266450) * u (n+0)

def c : G := ⟨3, -3⟩
def z : G := ⟨-19, 2⟩
def d : G := ⟨3, -3⟩
def w : G := ⟨-14, 13⟩
def t (n : Nat) : Int := (2) * (2)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-64) * W (n+4) + (-1662) * W (n+3) + (-20502) * W (n+2) + (-85045) * W (n+1) + (266450) * W (n+0) := by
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
theorem finite : ∀ n, n < 35 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 35 on. -/
theorem full
    (h1 : (∀ n, 35 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 35 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 35
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 35 (by decide) (by decide) h1 h2 n (by omega))

end O5_5864
#print axioms O5_5864.full
