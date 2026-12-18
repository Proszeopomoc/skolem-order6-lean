"""Append to a sieve certificate the bridge u = wave form and the full theorem
(no zero at any n), conditional on Baker's lower bound and the growth inequality beyond 10^30."""
def G(a): return f"⟨{a[0]}, {a[1]}⟩"
def bridge(name, coeffs, init, c, z, d, w, t_lean):
    r = len(coeffs)
    rhs = lambda f: ' + '.join(f'({k}) * {f} (n+{r-1-i})' for i, k in enumerate(coeffs))
    rw = ', '.join(f'Beat.gpow_add z n {j}, Beat.gpow_add w n {j}' for j in range(1, r+1))
    inits = '\n'.join(f'  | {i} => by decide' for i in range(r))
    eqs = ', '.join(f'eq (n+{j})' for j in range(r-1, -1, -1))
    return f"""
namespace {name}.Full
open Beat
def c : Beat.G := {G(c)}
def z : Beat.G := {G(z)}
def d : Beat.G := {G(d)}
def w : Beat.G := {G(w)}
def t (n : Nat) : Int := {t_lean}
def W (n : Nat) : Int := Beat.wave t c z d w n

theorem W_rec (n : Nat) : W (n+{r}) = {rhs('W')} := by
  simp only [W, Beat.wave, t, {rw}]
  simp only [Beat.gpow, Beat.G.mul, c, d, z, w]
  grind

theorem eq : ∀ n, {name}.u n = W n
{inits}
  | n+{r} => by
      rw [W_rec]; simp only [{name}.u]; rw [{eqs}]

/-- No zero at all: the sieve covers n < 10^30, and from 10^30 on the two beat-norm
inequalities (Matveev's theorem, see NOTE.md) exclude zeros. -/
theorem full
    (h1 : ∀ n, 10^30 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B1 (G.mul c (gpow z n)) (G.mul d (gpow w n)))
    (h2 : ∀ n, 10^30 ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)
        < B2 (G.mul c (gpow z n)) (G.mul d (gpow w n)) * B2 (G.mul c (gpow z n)) (G.mul d (gpow w n))) :
    ∀ n, {name}.u n ≠ 0 := by
  intro n
  by_cases h : n < 10^30
  · exact {name}.main n h
  · rw [eq]
    exact wave_no_zero_sharp t c z d w (10^30) (by decide) (by decide) h1 h2 n (by omega)

end {name}.Full
#print axioms {name}.Full.full
"""
