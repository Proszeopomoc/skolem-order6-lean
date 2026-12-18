import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_4947:
u(n) = (-69)·u(n-1) + (-1804)·u(n-2) + (-20876)·u(n-3) + (-82875)·u(n-4) + (105625)·u(n-5), initial values [-25, 419, -6913, 106259, -1505113];
closed form u(n) = (-1) * (1)^n + 2Re((-6+0i)·(-18+1i)^n) + 2Re((-6+0i)·(-17+6i)^n).
Zeros: []. Reduced bound N1 = 28. -/
namespace O5_4947
open Beat

def u : Nat → Int
  | 0 => -25
  | 1 => 419
  | 2 => -6913
  | 3 => 106259
  | 4 => -1505113
  | n+5 => (-69) * u (n+4) + (-1804) * u (n+3) + (-20876) * u (n+2) + (-82875) * u (n+1) + (105625) * u (n+0)

def c : G := ⟨-6, 0⟩
def z : G := ⟨-18, 1⟩
def d : G := ⟨-6, 0⟩
def w : G := ⟨-17, 6⟩
def t (n : Nat) : Int := (-1) * (1)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-69) * W (n+4) + (-1804) * W (n+3) + (-20876) * W (n+2) + (-82875) * W (n+1) + (105625) * W (n+0) := by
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
theorem finite : ∀ n, n < 28 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 28 on. -/
theorem full
    (h1 : (∀ n, 28 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 28 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 28
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 28 (by decide) (by decide) h1 h2 n (by omega))

end O5_4947
#print axioms O5_4947.full
