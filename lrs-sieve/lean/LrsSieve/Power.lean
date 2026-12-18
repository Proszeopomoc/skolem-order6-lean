import LrsSieve.Ops
/-!
# Computing `X^e mod (Q, q)` with a proof of what it means

`Q = Q0 ++ [1]` is monic.  `Rec Q0 s` says `Q(E) s = 0`.
`Rep Q0 q R e` says: for every sequence `s` of the recurrence `Q` and every
`n`, `q ∣ s (n+e) - (R(E) s)(n)`, i.e. `X^e ≡ R` modulo `(Q, q)` as
operators.  `xpow` computes such an `R` by square-and-multiply with
structural recursion on a fuel argument, so the kernel can evaluate it.

Author: Claude (Anthropic), 2026-12-18.
-/
namespace LrsSieve

def Rec (Q0 : List Int) (s : Nat → Int) : Prop := ∀ n, ap (Q0 ++ [1]) s n = 0

def Rep (Q0 : List Int) (q : Int) (R : List Int) (e : Nat) : Prop :=
  ∀ s, Rec Q0 s → ∀ n, q ∣ s (n+e) - ap R s n

/-- One reduction step: remove the top coefficient using `Q`. -/
def redOnce (Q0 A : List Int) : List Int :=
  match A.reverse with
  | [] => A
  | c :: rest =>
    if rest.length < Q0.length then A
    else padd rest.reverse (smul (-c) (zeros (rest.length - Q0.length) ++ Q0))

def red (Q0 : List Int) : Nat → List Int → List Int
  | 0, A => A
  | f+1, A => red Q0 f (redOnce Q0 A)

def modl (q : Int) (A : List Int) : List Int := A.map (· % q)

def mm (Q0 : List Int) (q : Int) (A B : List Int) : List Int :=
  let P := pmul A B
  modl q (red Q0 P.length P)

def xpow (Q0 : List Int) (q : Int) : Nat → Nat → List Int
  | 0, _ => [1]
  | f+1, e =>
    if e = 0 then [1]
    else
      let h := xpow Q0 q f (e/2)
      let y := mm Q0 q h h
      if e % 2 = 0 then y else mm Q0 q y [0, 1]

theorem rec_top (Q0 : List Int) (s : Nat → Int) (hs : Rec Q0 s) (m : Nat) :
    s (m + Q0.length) = - ap Q0 s m := by
  have h := hs m
  rw [ap_append] at h
  simp only [ap] at h
  omega

theorem redOnce_ap (Q0 A : List Int) (s : Nat → Int) (hs : Rec Q0 s) (n : Nat) :
    ap (redOnce Q0 A) s n = ap A s n := by
  unfold redOnce
  split
  · rfl
  · rename_i c rest hA
    have eA : A = rest.reverse ++ [c] := by
      rw [← List.reverse_reverse A, hA, List.reverse_cons]
    split
    · rfl
    · rename_i hlen
      rw [ap_padd, ap_smul, ap_zeros_append, eA, ap_append]
      simp only [ap, List.length_reverse]
      have := rec_top Q0 s hs (n + (rest.length - Q0.length))
      rw [show n + (rest.length - Q0.length) + Q0.length = n + rest.length by omega] at this
      rw [this]; grind

theorem red_ap (Q0 : List Int) (s : Nat → Int) (hs : Rec Q0 s) (n : Nat) :
    ∀ f A, ap (red Q0 f A) s n = ap A s n := by
  intro f
  induction f with
  | zero => intro A; rfl
  | succ f ih => intro A; simp only [red]; rw [ih, redOnce_ap Q0 A s hs]

theorem modl_dvd (q : Int) (A : List Int) (s : Nat → Int) :
    ∀ n, q ∣ ap A s n - ap (modl q A) s n := by
  induction A with
  | nil => intro n; simp [modl, ap]
  | cons c A ih =>
    intro n
    have h := ih (n+1)
    simp only [modl, List.map, ap] at *
    have e : c * s n + ap A s (n+1) - (c % q * s n + ap (List.map (· % q) A) s (n+1))
        = q * ((c / q) * s n) + (ap A s (n+1) - ap (List.map (· % q) A) s (n+1)) := by
      rw [Int.emod_def]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_mul_right _ _) h

theorem mm_rep (Q0 : List Int) (q : Int) (A B : List Int) (e f : Nat)
    (hA : Rep Q0 q A e) (hB : Rep Q0 q B f) : Rep Q0 q (mm Q0 q A B) (e+f) := by
  intro s hs n
  have h1 := hA s hs (n+f)
  have h2 : q ∣ ap A s (n+f) - ap A (ap B s) n := by
    rw [← ap_shift A s f n, ← ap_sub]
    exact ap_dvd A q _ n (fun m => hB s hs m)
  have h3 := modl_dvd q (red Q0 (pmul A B).length (pmul A B)) s n
  rw [red_ap Q0 s hs n, ap_pmul] at h3
  have e : s (n + (e+f)) - ap (mm Q0 q A B) s n
      = (s (n+f+e) - ap A s (n+f)) + (ap A s (n+f) - ap A (ap B s) n)
        + (ap A (ap B s) n - ap (modl q (red Q0 (pmul A B).length (pmul A B))) s n) := by
    simp only [mm]
    rw [show n + (e+f) = n+f+e by omega]; grind
  rw [e]
  exact Int.dvd_add (Int.dvd_add h1 h2) h3

theorem rep_one (Q0 : List Int) (q : Int) : Rep Q0 q [1] 0 := by
  intro s _ n; simp [ap]

theorem rep_x (Q0 : List Int) (q : Int) : Rep Q0 q [0, 1] 1 := by
  intro s _ n; simp [ap]

theorem xpow_rep (Q0 : List Int) (q : Int) (f : Nat) :
    ∀ e, e < 2^f → Rep Q0 q (xpow Q0 q f e) e := by
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simp at he; omega
    subst this; exact rep_one Q0 q
  | succ f ih =>
    intro e he
    simp only [xpow]
    by_cases hz : e = 0
    · subst hz; simp; exact rep_one Q0 q
    · simp only [hz, ite_false]
      have hh := ih (e/2) (by rw [Nat.pow_succ] at he; omega)
      have hy := mm_rep Q0 q _ _ _ _ hh hh
      by_cases hev : e % 2 = 0
      · simp only [hev, ite_true]
        rw [show e/2 + e/2 = e by omega] at hy; exact hy
      · simp only [hev, ite_false]
        have := mm_rep Q0 q _ _ _ _ hy (rep_x Q0 q)
        rw [show e/2 + e/2 + 1 = e by omega] at this; exact this

/-- `R = [1, 0, …, 0]`. -/
def isOne : List Int → Bool
  | [] => false
  | c :: rest => c == 1 && rest.all (· == 0)

theorem ap_zero_list (A : List Int) (h : A.all (· == 0) = true) (s : Nat → Int) :
    ∀ n, ap A s n = 0 := by
  induction A with
  | nil => intro n; rfl
  | cons c A ih =>
    intro n
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [ap, h.1, ih h.2]; simp

theorem isOne_ap (R : List Int) (h : isOne R = true) (s : Nat → Int) (n : Nat) :
    ap R s n = s n := by
  cases R with
  | nil => simp [isOne] at h
  | cons c rest =>
    simp only [isOne, Bool.and_eq_true, beq_iff_eq] at h
    simp only [ap, h.1, ap_zero_list rest h.2]; simp

/-- Periodicity modulo `q` from `X^L ≡ 1`. -/
theorem period (Q0 : List Int) (q : Int) (R : List Int) (L : Nat)
    (hR : Rep Q0 q R L) (h1 : isOne R = true) (s : Nat → Int) (hs : Rec Q0 s) :
    ∀ j n, q ∣ s (n + j*L) - s n := by
  intro j
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    have a := hR s hs (n + j*L)
    rw [isOne_ap R h1] at a
    have e : s (n + (j+1)*L) - s n = (s (n + j*L + L) - s (n + j*L)) + (s (n + j*L) - s n) := by
      rw [show n + (j+1)*L = n + j*L + L by rw [Nat.succ_mul]; omega]; grind
    rw [e]; exact Int.dvd_add a (ih n)

end LrsSieve
