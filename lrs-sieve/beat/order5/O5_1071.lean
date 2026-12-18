import LrsSieve.BeatCore
/-! Equal-amplitude sequence O5_1071:
u(n) = (-29)·u(n-1) + (-326)·u(n-2) + (-1454)·u(n-3) + (935)·u(n-4) + (21675)·u(n-5), initial values [-25, 189, -1089, 2469, 26967];
closed form u(n) = (-1) * (3)^n + 2Re((-6+0i)·(-9+2i)^n) + 2Re((-6+0i)·(-7+6i)^n).
Zeros: []. Reduced bound N1 = 64. -/
namespace O5_1071
open Beat

def u : Nat → Int
  | 0 => -25
  | 1 => 189
  | 2 => -1089
  | 3 => 2469
  | 4 => 26967
  | n+5 => (-29) * u (n+4) + (-326) * u (n+3) + (-1454) * u (n+2) + (935) * u (n+1) + (21675) * u (n+0)

def c : G := ⟨-6, 0⟩
def z : G := ⟨-9, 2⟩
def d : G := ⟨-6, 0⟩
def w : G := ⟨-7, 6⟩
def t (n : Nat) : Int := (-1) * (3)^n
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+5) = (-29) * W (n+4) + (-326) * W (n+3) + (-1454) * W (n+2) + (935) * W (n+1) + (21675) * W (n+0) := by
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
theorem finite : ∀ n, n < 64 → W n = 0 → n ∈ ([] : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = 64 on. -/
theorem full
    (h1 : (∀ n, 64 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n))))
    (h2 : (∀ n, 64 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)))) :
    ∀ n, u n = 0 → n ∈ ([] : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < 64
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w 64 (by decide) (by decide) h1 h2 n (by omega))

end O5_1071
#print axioms O5_1071.full
