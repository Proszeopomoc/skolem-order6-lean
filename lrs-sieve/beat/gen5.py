"""Lean files for equal-amplitude sequences (order 5 here; order 6 via bridge on the sieve certificates).
Each file proves, with Lean 4 core only:
  * the recurrence-defined u equals the wave form  t(n) + 2Re(c z^n) + 2Re(d w^n);
  * the finite part: every zero below N1 is in the listed set (decide +kernel);
  * the full theorem: given, for n >= N1, the two beat-norm inequalities (supplied by
    Matveev's theorem and the Baker-Davenport reduction, computed in reduce.py), every zero
    of u is in the listed set.
"""
def G(a): return f"⟨{a[0]}, {a[1]}⟩"

def lean_file(name, coeffs, init, c, z, d, w, t_lean, N1, zeros, t_simp="Int.pow_add"):
    r = len(coeffs)
    defs = '\n'.join(f'  | {i} => {v}' for i, v in enumerate(init))
    rec = ' + '.join(f'({k}) * u (n+{r-1-i})' for i, k in enumerate(coeffs))
    recW = ' + '.join(f'({k}) * W (n+{r-1-i})' for i, k in enumerate(coeffs))
    rw = ', '.join(f'Beat.gpow_add z n {j}, Beat.gpow_add w n {j}' for j in range(1, r+1))
    inits = '\n'.join(f'  | {i} => by decide' for i in range(r))
    eqs = ', '.join(f'eq (n+{j})' for j in range(r-1, -1, -1))
    zl = '[' + ', '.join(map(str, zeros)) + ']'
    hyp = lambda B: (f"(∀ n, {N1} ≤ n → t n * t n * ((G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm * (G.mul c (gpow z n)).nrm)\n"
                     f"        < {B} (G.mul c (gpow z n)) (G.mul d (gpow w n)) * {B} (G.mul c (gpow z n)) (G.mul d (gpow w n)))")
    return f"""import LrsSieve.BeatCore
/-! Equal-amplitude sequence {name}:
u(n) = {' + '.join(f'({k})·u(n-{i+1})' for i, k in enumerate(coeffs))}, initial values {init};
closed form u(n) = {t_lean} + 2Re(({c[0]}+{c[1]}i)·({z[0]}+{z[1]}i)^n) + 2Re(({d[0]}+{d[1]}i)·({w[0]}+{w[1]}i)^n).
Zeros: {zl}. Reduced bound N1 = {N1}. -/
namespace {name}
open Beat

def u : Nat → Int
{defs}
  | n+{r} => {rec}

def c : G := {G(c)}
def z : G := {G(z)}
def d : G := {G(d)}
def w : G := {G(w)}
def t (n : Nat) : Int := {t_lean}
def W (n : Nat) : Int := wave t c z d w n

theorem W_rec (n : Nat) : W (n+{r}) = {recW} := by
  simp only [W, wave, t, {t_simp}, {rw}]
  simp only [gpow, G.mul, c, d, z, w]
  grind

theorem eq : ∀ n, u n = W n
{inits}
  | n+{r} => by
      rw [W_rec]; simp only [u]; rw [{eqs}]

/-- Finite part, checked by the kernel. -/
theorem finite : ∀ n, n < {N1} → W n = 0 → n ∈ ({zl} : List Nat) := by decide +kernel

/-- Every zero of u is listed, given the two beat-norm inequalities from n = {N1} on. -/
theorem full
    (h1 : {hyp('B1')})
    (h2 : {hyp('B2')}) :
    ∀ n, u n = 0 → n ∈ ({zl} : List Nat) := by
  intro n hz
  rw [eq] at hz
  by_cases h : n < {N1}
  · exact finite n h hz
  · exact absurd hz (wave_no_zero_sharp t c z d w {N1} (by decide) (by decide) h1 h2 n (by omega))

end {name}
#print axioms {name}.full
"""
