import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_3519:
u(n) = (-47)·u(n-1) + (-908)·u(n-2) + (-7876)·u(n-3) + (-15691)·u(n-4) + (146523)·u(n-5), initial values [-25, 297, -2313, -3327, 459735];
closed form u(n) = (-1) * (3)^n + 2Re((-6+0i)·(-14+5i)^n) + 2Re((-6+0i)·(-11+10i)^n).
Zeros: []. Reduced bound N1 = 49. -/
namespace O5_3519
open Beat

def u : Nat → Int
  | 0 => -25
  | 1 => 297
  | 2 => -2313
  | 3 => -3327
  | 4 => 459735
  | n+5 => (-47) * u (n+4) + (-908) * u (n+3) + (-7876) * u (n+2) + (-15691) * u (n+1) + (146523) * u (n+0)

def c : G := ⟨-6, 0⟩
def z : G := ⟨-14, 5⟩
def d : G := ⟨-6, 0⟩
def w : G := ⟨-11, 10⟩
def t (n : Nat) : Int := (-1) * (3)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-47) * W (n+4) + (-908) * W (n+3) + (-7876) * W (n+2) + (-15691) * W (n+1) + (146523) * W (n+0) := by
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
theorem finite : ∀ n, n < 49 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 49 on. -/
theorem full
    (h1 : (∀ n, 49 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 49 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 49
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 49 (by decide) (by decide) h1 h2 n (by omega))

end O5_3519
#print axioms O5_3519.full
