import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_1401:
u(n) = (-41)·u(n-1) + (-680)·u(n-2) + (-5368)·u(n-3) + (-14935)·u(n-4) + (21025)·u(n-5), initial values [-3, -27, 1005, -21531, 322557];
closed form u(n) = (-3) * (1)^n + 2Re((4+0i)·(-12+1i)^n) + 2Re((-4+0i)·(-9+8i)^n).
Zeros: []. Reduced bound N1 = 28. -/
namespace O5_1401
open Beat

def u : Nat → Int
  | 0 => -3
  | 1 => -27
  | 2 => 1005
  | 3 => -21531
  | 4 => 322557
  | n+5 => (-41) * u (n+4) + (-680) * u (n+3) + (-5368) * u (n+2) + (-14935) * u (n+1) + (21025) * u (n+0)

def c : G := ⟨4, 0⟩
def z : G := ⟨-12, 1⟩
def d : G := ⟨-4, 0⟩
def w : G := ⟨-9, 8⟩
def t (n : Nat) : Int := (-3) * (1)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-41) * W (n+4) + (-680) * W (n+3) + (-5368) * W (n+2) + (-14935) * W (n+1) + (21025) * W (n+0) := by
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

end O5_1401
#print axioms O5_1401.full
