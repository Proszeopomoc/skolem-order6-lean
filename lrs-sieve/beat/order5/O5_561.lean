import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_561:
u(n) = (-27)·u(n-1) + (-264)·u(n-2) + (-888)·u(n-3) + (1625)·u(n-4) + (12675)·u(n-5), initial values [-27, 171, -1179, 5859, -20235];
closed form u(n) = (-3) * (3)^n + 2Re((-6+0i)·(-8+1i)^n) + 2Re((-6+0i)·(-7+4i)^n).
Zeros: []. Reduced bound N1 = 81. -/
namespace O5_561
open Beat

def u : Nat → Int
  | 0 => -27
  | 1 => 171
  | 2 => -1179
  | 3 => 5859
  | 4 => -20235
  | n+5 => (-27) * u (n+4) + (-264) * u (n+3) + (-888) * u (n+2) + (1625) * u (n+1) + (12675) * u (n+0)

def c : G := ⟨-6, 0⟩
def z : G := ⟨-8, 1⟩
def d : G := ⟨-6, 0⟩
def w : G := ⟨-7, 4⟩
def t (n : Nat) : Int := (-3) * (3)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-27) * W (n+4) + (-264) * W (n+3) + (-888) * W (n+2) + (1625) * W (n+1) + (12675) * W (n+0) := by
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
theorem finite : ∀ n, n < 81 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 81 on. -/
theorem full
    (h1 : (∀ n, 81 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 81 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 81
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 81 (by decide) (by decide) h1 h2 n (by omega))

end O5_561
#print axioms O5_561.full
