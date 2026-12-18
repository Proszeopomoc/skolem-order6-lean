import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_4749:
u(n) = (-63)·u(n-1) + (-1500)·u(n-2) + (-15036)·u(n-3) + (-32635)·u(n-4) + (279075)·u(n-5), initial values [-13, 195, -2889, 35019, -292317];
closed form u(n) = (-1) * (3)^n + 2Re((-3+0i)·(-17+4i)^n) + 2Re((-3+0i)·(-16+7i)^n).
Zeros: []. Reduced bound N1 = 41. -/
namespace O5_4749
open Beat

def u : Nat → Int
  | 0 => -13
  | 1 => 195
  | 2 => -2889
  | 3 => 35019
  | 4 => -292317
  | n+5 => (-63) * u (n+4) + (-1500) * u (n+3) + (-15036) * u (n+2) + (-32635) * u (n+1) + (279075) * u (n+0)

def c : G := ⟨-3, 0⟩
def z : G := ⟨-17, 4⟩
def d : G := ⟨-3, 0⟩
def w : G := ⟨-16, 7⟩
def t (n : Nat) : Int := (-1) * (3)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-63) * W (n+4) + (-1500) * W (n+3) + (-15036) * W (n+2) + (-32635) * W (n+1) + (279075) * W (n+0) := by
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
theorem finite : ∀ n, n < 41 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 41 on. -/
theorem full
    (h1 : (∀ n, 41 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 41 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 41
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 41 (by decide) (by decide) h1 h2 n (by omega))

end O5_4749
#print axioms O5_4749.full
