import LrsSieve.Power
/-!
# The certificate checker and its soundness theorem

A certificate describes an integer recurrence `P(E) u = 0` with initial
values `init`, where `P = Q·(x-1)^2`, and claims that every zero `n < N` of
every sequence `u` with those initial values lies in the list `zeros`.

The checker `check` is a `Bool` function; `sound` proves once and for all
that `check c = true` implies the claim.  For a concrete certificate the
kernel only has to evaluate `check c` (`decide +kernel`); no
`native_decide`, no extra axioms.

Mathematics (p-adic digit sieve).  Put `w n = m·u n - (a·n + b)`; the check
on the first two values of `Q(E) w` shows `Q(E) w = 0`.  A level
`(L, q, ainv)` comes with a kernel-computed proof that `X^L ≡ 1 (mod Q, q)`,
so `w (n) ≡ w (n mod L) (mod q)`.  If `u n = 0` and `n ≡ c (mod L)`, then
`a·n ≡ -(b + w c) (mod q)`, i.e. `n ≡ ainv·(-(b + w c)) (mod q)`.  Together
this fixes `n mod lcm(L, q)`, which is the next level's modulus.  Each
residue class mod `L_0` carries its chain of candidates; a class either
dies (the two congruences are incompatible) or reaches `L ≥ N` with a
candidate that is `≥ N` or listed in `zeros`.

Author: Claude (Anthropic), 2026-12-18, for Michał Machura.
-/
namespace LrsSieve

structure Level where
  L : Nat
  q : Nat
  ainv : Int

structure Cert where
  P : List Int
  init : List Int
  Q0 : List Int
  a : Int
  b : Int
  m : Int
  fuel : Nat
  N : Nat
  levels : List Level
  classes : List (List Nat × Bool)
  zeros : List Nat

def D2 : List Int := [1, -2, 1]

/-- `w` on the initial window, computed from `init`. -/
def wl (c : Cert) (i : Nat) : Int := c.m * c.init.getD i 0 - (c.a * i + c.b)

def Wval (c : Cert) (q : Nat) (x : Nat) : Int := ap (xpow c.Q0 q c.fuel x) (wl c) 0

def dval (c : Cert) (lv : Level) (x : Nat) : Int :=
  (lv.ainv * (-(c.b + Wval c lv.q x))) % (lv.q : Int)

def levelOK (c : Cert) (lv : Level) : Bool :=
  decide (0 < lv.q) && decide (0 < lv.L) && decide (lv.L < 2 ^ c.fuel) &&
  isOne (xpow c.Q0 lv.q c.fuel lv.L) &&
  ((c.a * lv.ainv) % (lv.q : Int) == 1 % (lv.q : Int))

theorem levelOK_spec (c : Cert) (lv : Level) (h : levelOK c lv = true) :
    0 < lv.q ∧ 0 < lv.L ∧ lv.L < 2 ^ c.fuel ∧ isOne (xpow c.Q0 lv.q c.fuel lv.L) = true ∧
    (c.a * lv.ainv) % (lv.q : Int) = 1 % (lv.q : Int) := by
  simp only [levelOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def stepPre (c : Cert) (lv : Level) (Lcur c0 : Nat) : Bool :=
  lv.L == Lcur && decide (c0 < 2 ^ c.fuel) &&
  decide ((xpow c.Q0 lv.q c.fuel c0).length ≤ c.init.length)

def walk (c : Cert) : Nat → Nat → List Level → List Nat → Bool → Bool
  | Lcur, c0, lv :: rest, e :: chain, dead =>
    stepPre c lv Lcur c0 && e % lv.L == c0 &&
    (((e : Int) - dval c lv c0) % (lv.q : Int) == 0) &&
    decide (e < Nat.lcm lv.L lv.q) &&
    walk c (Nat.lcm lv.L lv.q) e rest chain dead
  | Lcur, c0, lv :: _, [], true =>
    stepPre c lv Lcur c0 &&
    (((c0 : Int) - dval c lv c0) % (Nat.gcd lv.L lv.q : Int) != 0)
  | Lcur, c0, _, [], false =>
    decide (c.N ≤ Lcur) && (decide (c.N ≤ c0) || c.zeros.contains c0)
  | _, _, [], _ :: _, _ => false
  | _, _, [], [], true => false

def checkClasses (c : Cert) (L0 : Nat) : Nat → List (List Nat × Bool) → Bool
  | _, [] => true
  | r, (ch, d) :: rest => walk c L0 r c.levels ch d && checkClasses c L0 (r+1) rest

def L0 (c : Cert) : Nat := (c.levels.headD ⟨1, 1, 0⟩).L

/-- Everything except the levels and the classes. -/
def header (c : Cert) : Bool :=
  (c.P == pmul (c.Q0 ++ [1]) D2) &&
  decide (c.Q0.length + 2 ≤ c.init.length) &&
  (ap (c.Q0 ++ [1]) (wl c) 0 == 0) && (ap (c.Q0 ++ [1]) (wl c) 1 == 0) &&
  !c.levels.isEmpty && (c.classes.length == L0 c)

def check (c : Cert) : Bool :=
  header c && c.levels.all (levelOK c) && checkClasses c (L0 c) 0 c.classes

/-! ## Soundness -/

theorem d2_zero (t : Nat → Int) (h : ∀ n, ap D2 t n = 0) (h0 : t 0 = 0) (h1 : t 1 = 0) :
    ∀ n, t n = 0 ∧ t (n+1) = 0 := by
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := h n
    simp only [D2, ap] at this
    have e1 := ih.1; have e2 := ih.2
    rw [show n+1+1 = n+2 by omega] at this
    rw [show n+1+1 = n+2 by omega]
    omega

theorem ap_d2_lin (a b : Int) : ∀ n, ap D2 (fun k => a * (k : Int) + b) n = 0 := by
  intro n; simp only [D2, ap]; push_cast; grind

section
variable (c : Cert) (u : Nat → Int)

/-- The oscillating part. -/
def wseq : Nat → Int := fun n => c.m * u n - (c.a * n + c.b)

theorem w_eq_wl (hi : ∀ i, i < c.init.length → u i = c.init.getD i 0) :
    ∀ i, i < c.init.length → wseq c u i = wl c i := by
  intro i h; simp only [wseq, wl, hi i h]

theorem w_rec (hP : c.P = pmul (c.Q0 ++ [1]) D2) (hu : ∀ n, ap c.P u n = 0)
    (hi : ∀ i, i < c.init.length → u i = c.init.getD i 0)
    (hlen : c.Q0.length + 2 ≤ c.init.length)
    (h0 : ap (c.Q0 ++ [1]) (wl c) 0 = 0) (h1 : ap (c.Q0 ++ [1]) (wl c) 1 = 0) :
    Rec c.Q0 (wseq c u) := by
  let Q := c.Q0 ++ [1]
  let t := ap Q (wseq c u)
  have hD : ∀ k, ap D2 (wseq c u) k = c.m * ap D2 u k := by
    intro k
    show ap D2 (fun n => c.m * u n - (c.a * (n : Int) + c.b)) k = _
    rw [ap_sub D2 (fun n => c.m * u n) (fun n => c.a * (n : Int) + c.b), ap_scale, ap_d2_lin]
    simp
  have ht : ∀ n, ap D2 t n = 0 := by
    intro n
    simp only [t]
    rw [ap_comm D2 Q, show ap D2 (wseq c u) = fun k => c.m * ap D2 u k from funext hD,
      ap_scale, ← ap_pmul, ← hP, hu]
    simp
  have hQl : Q.length = c.Q0.length + 1 := by simp [Q]
  have ht0 : t 0 = 0 := by
    simp only [t]
    rw [ap_congr Q (wseq c u) (wl c) 0 (fun i _ h2 => w_eq_wl c u hi i (by omega))]
    exact h0
  have ht1 : t 1 = 0 := by
    simp only [t]
    rw [ap_congr Q (wseq c u) (wl c) 1 (fun i _ h2 => w_eq_wl c u hi i (by omega))]
    exact h1
  intro n
  exact (d2_zero t ht ht0 ht1 n).1
end

theorem natmod_of_intdvd (n e q : Nat) (h : (q : Int) ∣ (n : Int) - e) : n % q = e % q := by
  have h' := Int.emod_emod_of_dvd
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

theorem intdvd_of_natmod (n e q : Nat) (h : n % q = e % q) : (q : Int) ∣ (n : Int) - e := by
  apply Int.dvd_of_emod_eq_zero
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

theorem merge (n e L q : Nat) (hL : n % L = e % L) (hq : n % q = e % q) :
    n % Nat.lcm L q = e % Nat.lcm L q := by
  apply natmod_of_intdvd
  have a := intdvd_of_natmod n e L hL
  have b := intdvd_of_natmod n e q hq
  have a' : L ∣ ((n : Int) - e).natAbs := Int.natAbs_dvd_natAbs.mpr a
  have b' : q ∣ ((n : Int) - e).natAbs := Int.natAbs_dvd_natAbs.mpr b
  exact Int.natAbs_dvd_natAbs.mp (Nat.lcm_dvd a' b')

/-- The digit step: a zero in class `c0 mod L` is `dval` modulo `q`. -/
theorem digit (c : Cert) (u : Nat → Int) (hw : Rec c.Q0 (wseq c u))
    (hwl : ∀ i, i < c.init.length → wseq c u i = wl c i)
    (lv : Level) (hl : levelOK c lv = true) (c0 n : Nat) (hn : n % lv.L = c0)
    (hc0 : c0 < 2 ^ c.fuel) (hlen : (xpow c.Q0 lv.q c.fuel c0).length ≤ c.init.length)
    (hz : u n = 0) : (lv.q : Int) ∣ (n : Int) - dval c lv c0 := by
  obtain ⟨hq, _, hL, hone, hinv⟩ := levelOK_spec c lv hl
  have per := period c.Q0 (lv.q : Int) _ lv.L (xpow_rep c.Q0 (lv.q : Int) c.fuel lv.L hL) hone (wseq c u) hw (n / lv.L) c0
  rw [show c0 + n / lv.L * lv.L = n by rw [← hn]; rw [Nat.mul_comm]; exact Nat.mod_add_div n lv.L] at per
  have rc := xpow_rep c.Q0 (lv.q : Int) c.fuel c0 hc0 (wseq c u) hw 0
  rw [Nat.zero_add, ap_congr _ (wseq c u) (wl c) 0 (fun i _ h2 => hwl i (by omega))] at rc
  -- q ∣ w n - W
  have hW : (lv.q : Int) ∣ wseq c u n - Wval c lv.q c0 := by
    have e : wseq c u n - Wval c lv.q c0
        = (wseq c u n - wseq c u c0) + (wseq c u c0 - ap (xpow c.Q0 (lv.q : Int) c.fuel c0) (wl c) 0) := by
      simp only [Wval]; grind
    rw [e]; exact Int.dvd_add per rc
  have hwn : wseq c u n = -(c.a * n + c.b) := by simp [wseq, hz]
  rw [hwn] at hW
  have hi : (lv.q : Int) ∣ c.a * lv.ainv - 1 := by
    apply Int.dvd_of_emod_eq_zero
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hinv
  obtain ⟨k1, hk1⟩ := hW
  obtain ⟨k2, hk2⟩ := hi
  refine ⟨-(n * k2) - lv.ainv * k1 + (lv.ainv * (-(c.b + Wval c lv.q c0))) / (lv.q : Int), ?_⟩
  simp only [dval]
  rw [Int.emod_def]
  have : (n : Int) = n * (c.a * lv.ainv) - n * (c.a * lv.ainv - 1) := by grind
  grind

theorem walk_sound (c : Cert) (u : Nat → Int) (hw : Rec c.Q0 (wseq c u))
    (hwl : ∀ i, i < c.init.length → wseq c u i = wl c i) :
    ∀ ls : List Level, (∀ lv ∈ ls, levelOK c lv = true) →
    ∀ ch dead Lcur c0, walk c Lcur c0 ls ch dead = true →
    ∀ n, n % Lcur = c0 → n < c.N → u n = 0 → n ∈ c.zeros := by
  intro ls
  induction ls with
  | nil =>
    intro _ ch dead Lcur c0 hwk n hn hN hz
    cases ch with
    | cons e ch => simp [walk] at hwk
    | nil =>
      cases dead with
      | true => simp [walk] at hwk
      | false =>
        simp only [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          List.contains_iff_mem] at hwk
        obtain ⟨hNL, hc⟩ := hwk
        rw [Nat.mod_eq_of_lt (by omega)] at hn
        subst hn
        rcases hc with h | h
        · omega
        · exact h
  | cons lv rest ih =>
    intro hls ch dead Lcur c0 hwk n hn hN hz
    have hlv := hls lv (List.mem_cons_self ..)
    cases ch with
    | cons e ch =>
      simp only [walk, stepPre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwk
      obtain ⟨⟨⟨⟨⟨⟨hL, hc0⟩, hlen⟩, he⟩, hd⟩, hlt⟩, hrest⟩ := hwk
      subst hL
      have hq := digit c u hw hwl lv hlv c0 n hn hc0 hlen hz
      have hq2 : (lv.q : Int) ∣ (n : Int) - e := by
        have : ((e : Int) - dval c lv c0) % (lv.q : Int) = 0 := hd
        have h3 := Int.dvd_of_emod_eq_zero this
        have : (n : Int) - e = ((n : Int) - dval c lv c0) - ((e : Int) - dval c lv c0) := by grind
        rw [this]; exact Int.dvd_sub hq h3
      have hm := merge n e lv.L lv.q (by rw [hn, he]) (natmod_of_intdvd n e lv.q hq2)
      rw [Nat.mod_eq_of_lt hlt] at hm
      exact ih (fun l h => hls l (List.mem_cons_of_mem _ h)) ch dead _ e hrest n hm hN hz
    | nil =>
      cases dead with
      | false =>
        simp only [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          List.contains_iff_mem] at hwk
        obtain ⟨hNL, hc⟩ := hwk
        rw [Nat.mod_eq_of_lt (by omega)] at hn
        subst hn
        rcases hc with h | h
        · omega
        · exact h
      | true =>
        simp only [walk, stepPre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hwk
        obtain ⟨⟨⟨hL, hc0⟩, hlen⟩, hg⟩ := hwk
        subst hL
        exfalso
        apply hg
        have hq := digit c u hw hwl lv hlv c0 n hn hc0 hlen hz
        let g := Nat.gcd lv.L lv.q
        have g1 : (g : Int) ∣ (n : Int) - c0 := by
          have : (lv.L : Int) ∣ (n : Int) - c0 :=
            intdvd_of_natmod n c0 lv.L (by
              rw [hn]; exact (Nat.mod_eq_of_lt (by
                have := Nat.mod_lt n (levelOK_spec c lv hlv).2.1
                omega)).symm)
          exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) this
        have g2 : (g : Int) ∣ (n : Int) - dval c lv c0 :=
          Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) hq
        apply Int.emod_eq_zero_of_dvd
        have : (c0 : Int) - dval c lv c0 = ((n : Int) - dval c lv c0) - ((n : Int) - c0) := by grind
        rw [this]; exact Int.dvd_sub g2 g1

theorem classes_sound (c : Cert) (L0 : Nat) :
    ∀ (cls : List (List Nat × Bool)) r, checkClasses c L0 r cls = true →
    ∀ i, i < cls.length → walk c L0 (r+i) c.levels (cls.getD i ([], false)).1
      (cls.getD i ([], false)).2 = true := by
  intro cls
  induction cls with
  | nil => intro r _ i h; simp at h
  | cons x rest ih =>
    intro r h i hi
    obtain ⟨ch, d⟩ := x
    simp only [checkClasses, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (r+1) h.2 i (by simp at hi; omega)
      rw [show r + (i+1) = r+1+i by omega]
      simpa using this

/-- **Soundness**, from the three parts of the check (so that a certificate
can discharge them in separate declarations). -/
theorem sound_of (c : Cert) (hh : header c = true)
    (hlev : ∀ lv ∈ c.levels, levelOK c lv = true)
    (hcl : ∀ i, i < c.classes.length →
      walk c (L0 c) i c.levels (c.classes.getD i ([], false)).1
        (c.classes.getD i ([], false)).2 = true)
    (u : Nat → Int)
    (hu : ∀ n, ap c.P u n = 0) (hi : ∀ i, i < c.init.length → u i = c.init.getD i 0) :
    ∀ n, n < c.N → u n = 0 → n ∈ c.zeros := by
  intro n hN hz
  simp only [header, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hh
  obtain ⟨⟨⟨⟨⟨hP, hlen⟩, h0⟩, h1⟩, hne⟩, hlen2⟩ := hh
  have hw := w_rec c u hP hu hi hlen h0 h1
  have hwl := w_eq_wl c u hi
  cases hls : c.levels with
  | nil => exact absurd hls hne
  | cons lv rest =>
    have hL0 : L0 c = lv.L := by simp [L0, hls]
    have hlv : levelOK c lv = true := hlev lv (by rw [hls]; exact List.mem_cons_self ..)
    have hpos : 0 < lv.L := (levelOK_spec c lv hlv).2.1
    have hr : n % lv.L < c.classes.length := by rw [hlen2, hL0]; exact Nat.mod_lt _ hpos
    have hwk := hcl (n % lv.L) hr
    rw [hL0] at hwk
    exact walk_sound c u hw hwl c.levels hlev _ _ lv.L (n % lv.L) hwk n rfl hN hz

/-- **Soundness.** If the checker accepts, every zero below `N` of every
sequence satisfying the recurrence with the given initial values is listed. -/
theorem sound (c : Cert) (hc : check c = true) (u : Nat → Int)
    (hu : ∀ n, ap c.P u n = 0) (hi : ∀ i, i < c.init.length → u i = c.init.getD i 0) :
    ∀ n, n < c.N → u n = 0 → n ∈ c.zeros := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hh, hlev⟩, hcc⟩ := hc
  refine sound_of c hh hlev (fun i hi => ?_) u hu hi
  have := classes_sound c (L0 c) c.classes 0 hcc i hi
  rwa [Nat.zero_add] at this

theorem all_of_getD {α : Type} (l : List α) (d : α) (P : α → Bool)
    (h : ∀ k, k < l.length → P (l.getD k d) = true) : ∀ x ∈ l, P x = true := by
  intro x hx
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hx
  have := h k hk
  have e : l.getD k d = l[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
  rwa [e, he] at this

/-! ## Splitting a class check into one step per declaration

For large bounds the kernel keeps every intermediate result of one
declaration in memory, so a whole chain in one `decide` can run out of
memory.  `walk_of_steps` lets a certificate check each step separately. -/

def stepOK (c : Cert) (lv : Level) (Lcur c0 e : Nat) : Bool :=
  stepPre c lv Lcur c0 && e % lv.L == c0 &&
  (((e : Int) - dval c lv c0) % (lv.q : Int) == 0) &&
  decide (e < Nat.lcm lv.L lv.q)

def dfl : Level := ⟨1, 1, 0⟩

/-- Modulus before step `k`. -/
def Lat (Lcur : Nat) (ls : List Level) : Nat → Nat
  | 0 => Lcur
  | k+1 => Nat.lcm (ls.getD k dfl).L (ls.getD k dfl).q

/-- Candidate before step `k`. -/
def cat (c0 : Nat) (ch : List Nat) : Nat → Nat
  | 0 => c0
  | k+1 => ch.getD k 0

theorem walk_cons (c : Cert) (Lcur c0 : Nat) (lv : Level) (rest : List Level) (e : Nat)
    (ch : List Nat) (dead : Bool) :
    walk c Lcur c0 (lv :: rest) (e :: ch) dead
      = (stepOK c lv Lcur c0 e && walk c (Nat.lcm lv.L lv.q) e rest ch dead) := by
  simp only [walk, stepOK, Bool.and_assoc]

theorem walk_of_steps (c : Cert) (dead : Bool) :
    ∀ (ch : List Nat) (ls : List Level) (Lcur c0 : Nat),
    ch.length ≤ ls.length →
    (∀ k, k < ch.length → stepOK c (ls.getD k dfl) (Lat Lcur ls k) (cat c0 ch k) (ch.getD k 0) = true) →
    walk c (Lat Lcur ls ch.length) (cat c0 ch ch.length) (ls.drop ch.length) [] dead = true →
    walk c Lcur c0 ls ch dead = true := by
  intro ch
  induction ch with
  | nil => intro ls Lcur c0 _ _ h; simpa [Lat, cat] using h
  | cons e ch ih =>
    intro ls Lcur c0 hlen hst hend
    cases ls with
    | nil => simp at hlen
    | cons lv rest =>
      rw [walk_cons]
      simp only [Bool.and_eq_true]
      refine ⟨by simpa [Lat, cat] using hst 0 (by simp), ?_⟩
      apply ih rest (Nat.lcm lv.L lv.q) e (by simp at hlen; omega)
      · intro k hk
        have := hst (k+1) (by simp; omega)
        cases k with
        | zero => simpa [Lat, cat] using this
        | succ k => simpa [Lat, cat] using this
      · simp only [List.length_cons] at hend
        cases hch : ch.length with
        | zero =>
          have h0 : ch = [] := List.eq_nil_of_length_eq_zero hch
          subst h0
          simpa [Lat, cat] using hend
        | succ k =>
          rw [hch] at hend
          simpa [Lat, cat] using hend

end LrsSieve
