import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_969:
u(n) = (-30)·u(n-1) + (-358)·u(n-2) + (-1876)·u(n-3) + (-1785)·u(n-4) + (14450)·u(n-5), initial values [-27, 186, -1092, 2472, 27000];
closed form u(n) = (-3) * (2)^n + 2Re((-6+0i)·(-9+2i)^n) + 2Re((-6+0i)·(-7+6i)^n).
Zeros: []. Reduced bound N1 = 48. -/
namespace O5_969
open Beat

def u : Nat → Int
  | 0 => -27
  | 1 => 186
  | 2 => -1092
  | 3 => 2472
  | 4 => 27000
  | n+5 => (-30) * u (n+4) + (-358) * u (n+3) + (-1876) * u (n+2) + (-1785) * u (n+1) + (14450) * u (n+0)

def c : G := ⟨-6, 0⟩
def z : G := ⟨-9, 2⟩
def d : G := ⟨-6, 0⟩
def w : G := ⟨-7, 6⟩
def t (n : Nat) : Int := (-3) * (2)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-30) * W (n+4) + (-358) * W (n+3) + (-1876) * W (n+2) + (-1785) * W (n+1) + (14450) * W (n+0) := by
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
theorem finite : ∀ n, n < 48 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 48 on. -/
theorem full
    (h1 : (∀ n, 48 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 48 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 48
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 48 (by decide) (by decide) h1 h2 n (by omega))

end O5_969
#print axioms O5_969.full
