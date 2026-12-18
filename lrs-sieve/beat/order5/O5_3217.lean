import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_3217:
u(n) = (-49)·u(n-1) + (-1008)·u(n-2) + (-9992)·u(n-3) + (-37791)·u(n-4) + (48841)·u(n-5), initial values [-19, 197, -1539, -2203, 306541];
closed form u(n) = (-3) * (1)^n + 2Re((-4+0i)·(-14+5i)^n) + 2Re((-4+0i)·(-11+10i)^n).
Zeros: []. Reduced bound N1 = 30. -/
namespace O5_3217
open Beat

def u : Nat → Int
  | 0 => -19
  | 1 => 197
  | 2 => -1539
  | 3 => -2203
  | 4 => 306541
  | n+5 => (-49) * u (n+4) + (-1008) * u (n+3) + (-9992) * u (n+2) + (-37791) * u (n+1) + (48841) * u (n+0)

def c : G := ⟨-4, 0⟩
def z : G := ⟨-14, 5⟩
def d : G := ⟨-4, 0⟩
def w : G := ⟨-11, 10⟩
def t (n : Nat) : Int := (-3) * (1)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-49) * W (n+4) + (-1008) * W (n+3) + (-9992) * W (n+2) + (-37791) * W (n+1) + (48841) * W (n+0) := by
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
theorem finite : ∀ n, n < 30 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 30 on. -/
theorem full
    (h1 : (∀ n, 30 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 30 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 30
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 30 (by decide) (by decide) h1 h2 n (by omega))

end O5_3217
#print axioms O5_3217.full
