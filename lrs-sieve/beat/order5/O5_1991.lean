import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_1991:
u(n) = (-47)·u(n-1) + (-894)·u(n-2) + (-7938)·u(n-3) + (-25345)·u(n-4) + (34225)·u(n-5), initial values [-23, 237, -2103, 7917, 151337];
closed form u(n) = (-3) * (1)^n + 2Re((-5+0i)·(-13+4i)^n) + 2Re((-5+0i)·(-11+8i)^n).
Zeros: []. Reduced bound N1 = 29. -/
namespace O5_1991
open Beat

def u : Nat → Int
  | 0 => -23
  | 1 => 237
  | 2 => -2103
  | 3 => 7917
  | 4 => 151337
  | n+5 => (-47) * u (n+4) + (-894) * u (n+3) + (-7938) * u (n+2) + (-25345) * u (n+1) + (34225) * u (n+0)

def c : G := ⟨-5, 0⟩
def z : G := ⟨-13, 4⟩
def d : G := ⟨-5, 0⟩
def w : G := ⟨-11, 8⟩
def t (n : Nat) : Int := (-3) * (1)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-47) * W (n+4) + (-894) * W (n+3) + (-7938) * W (n+2) + (-25345) * W (n+1) + (34225) * W (n+0) := by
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
theorem finite : ∀ n, n < 29 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 29 on. -/
theorem full
    (h1 : (∀ n, 29 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 29 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 29
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 29 (by decide) (by decide) h1 h2 n (by omega))

end O5_1991
#print axioms O5_1991.full
