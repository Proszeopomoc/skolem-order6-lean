import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_5355:
u(n) = (-67)·u(n-1) + (-1664)·u(n-2) + (-17128)·u(n-3) + (-37375)·u(n-4) + (316875)·u(n-5), initial values [-25, 417, -6921, 106233, -1505193];
closed form u(n) = (-1) * (3)^n + 2Re((-6+0i)·(-18+1i)^n) + 2Re((-6+0i)·(-17+6i)^n).
Zeros: []. Reduced bound N1 = 44. -/
namespace O5_5355
open Beat

def u : Nat → Int
  | 0 => -25
  | 1 => 417
  | 2 => -6921
  | 3 => 106233
  | 4 => -1505193
  | n+5 => (-67) * u (n+4) + (-1664) * u (n+3) + (-17128) * u (n+2) + (-37375) * u (n+1) + (316875) * u (n+0)

def c : G := ⟨-6, 0⟩
def z : G := ⟨-18, 1⟩
def d : G := ⟨-6, 0⟩
def w : G := ⟨-17, 6⟩
def t (n : Nat) : Int := (-1) * (3)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-67) * W (n+4) + (-1664) * W (n+3) + (-17128) * W (n+2) + (-37375) * W (n+1) + (316875) * W (n+0) := by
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
theorem finite : ∀ n, n < 44 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 44 on. -/
theorem full
    (h1 : (∀ n, 44 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 44 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 44
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 44 (by decide) (by decide) h1 h2 n (by omega))

end O5_5355
#print axioms O5_5355.full
