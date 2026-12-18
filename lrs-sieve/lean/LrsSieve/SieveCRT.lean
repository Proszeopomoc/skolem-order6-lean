import LrsSieve.Sieve
/-!
# Multi-prime certificates

The checker of `Sieve.lean` asks, at each level, for `X^L ≡ 1 (mod Q, q)`
with `L` equal to the whole current modulus.  Here a step may use any
modulus `q` (a prime or prime power) and any `L` dividing the current
modulus, and periodicity is required only of the sequence `w` itself:
`w (n+L) ≡ w n (mod q)`, checked on `d = deg Q` consecutive values.  This is
the local-zero pinning of skolem-2520 PR #12 (one prime after another,
combined by the Chinese remainder theorem), made checkable by the kernel.

Author: Claude (Anthropic), 2026-12-18, for Michał Machura.
-/
namespace LrsSieve

/-- A step's own check: `w` is `L`-periodic modulo `q`, and `a` is invertible. -/
def levelOKW (c : Cert) (lv : Level) : Bool :=
  decide (0 < lv.q) && decide (0 < lv.L) && decide (lv.L + c.Q0.length < 2 ^ c.fuel) &&
  (List.range c.Q0.length).all (fun i =>
    decide ((xpow c.Q0 lv.q c.fuel (lv.L + i)).length ≤ c.init.length) &&
    ((Wval c lv.q (lv.L + i) - wl c i) % (lv.q : Int) == 0)) &&
  ((c.a * lv.ainv) % (lv.q : Int) == 1 % (lv.q : Int))

def stepOKG (c : Cert) (lv : Level) (Lcur c0 e : Nat) : Bool :=
  (Lcur % lv.L == 0) &&
  decide ((xpow c.Q0 lv.q c.fuel (c0 % lv.L)).length ≤ c.init.length) &&
  (e % Lcur == c0) &&
  (((e : Int) - dval c lv (c0 % lv.L)) % (lv.q : Int) == 0) &&
  decide (e < Nat.lcm Lcur lv.q)

def deadOKG (c : Cert) (lv : Level) (Lcur c0 : Nat) : Bool :=
  (Lcur % lv.L == 0) &&
  decide ((xpow c.Q0 lv.q c.fuel (c0 % lv.L)).length ≤ c.init.length) &&
  (((c0 : Int) - dval c lv (c0 % lv.L)) % (Nat.gcd Lcur lv.q : Int) != 0)

def endOK (c : Cert) (Lcur c0 : Nat) : Bool :=
  decide (c.N ≤ Lcur) && (decide (c.N ≤ c0) || c.zeros.contains c0)

def walkG (c : Cert) : Nat → Nat → List Level → List Nat → Bool → Bool
  | Lcur, c0, lv :: rest, e :: chain, dead =>
    stepOKG c lv Lcur c0 e && walkG c (Nat.lcm Lcur lv.q) e rest chain dead
  | Lcur, c0, lv :: _, [], true => deadOKG c lv Lcur c0
  | Lcur, c0, _, [], false => endOK c Lcur c0
  | _, _, [], _ :: _, _ => false
  | _, _, [], [], true => false

def headerG (c : Cert) (M0 : Nat) : Bool :=
  (c.P == pmul (c.Q0 ++ [1]) D2) &&
  decide (c.Q0.length + 2 ≤ c.init.length) &&
  (ap (c.Q0 ++ [1]) (wl c) 0 == 0) && (ap (c.Q0 ++ [1]) (wl c) 1 == 0) &&
  decide (0 < M0) && (c.classes.length == M0)

/-! ## Soundness -/

theorem ap_dvd_window (q : Int) (t : Nat → Int) :
    ∀ (A : List Int) m, (∀ j, j < A.length → q ∣ t (m + j)) → q ∣ ap A t m := by
  intro A
  induction A with
  | nil => intro m _; exact Int.dvd_zero q
  | cons x A ih =>
    intro m h
    simp only [ap]
    refine Int.dvd_add (Int.dvd_mul_of_dvd_right (by simpa using h 0 (by simp))) ?_
    exact ih (m+1) (fun j hj => by
      have := h (j+1) (by simp; omega); rwa [show m + (j+1) = m + 1 + j by omega] at this)

/-- A solution of a monic recurrence whose first `d` values are divisible by
`q` is divisible by `q` everywhere. -/
theorem rec_dvd_all (Q0 : List Int) (q : Int) (t : Nat → Int) (ht : Rec Q0 t)
    (h0 : ∀ i, i < Q0.length → q ∣ t i) : ∀ n, q ∣ t n := by
  have win : ∀ n, ∀ i, i < Q0.length → q ∣ t (n + i) := by
    intro n
    induction n with
    | zero => intro i hi; simpa using h0 i hi
    | succ n ih =>
      intro i hi
      by_cases hl : i + 1 < Q0.length
      · have := ih (i+1) hl; rwa [show n + (i+1) = n + 1 + i by omega] at this
      · have top := rec_top Q0 t ht n
        rw [show n + 1 + i = n + Q0.length by omega, top]
        exact Int.dvd_neg.mpr (ap_dvd_window q t Q0 n ih)
  intro n
  by_cases hd : Q0.length = 0
  · have := rec_top Q0 t ht n
    rw [hd, Nat.add_zero, List.eq_nil_of_length_eq_zero hd] at this
    simp [ap] at this
    rw [this]; exact Int.dvd_zero q
  · simpa using win n 0 (by omega)

theorem rec_shift_sub (Q0 : List Int) (s : Nat → Int) (hs : Rec Q0 s) (L : Nat) :
    Rec Q0 (fun n => s (n + L) - s n) := by
  intro n
  rw [ap_sub, ap_shift, hs, hs]; simp

theorem levelOKW_spec (c : Cert) (lv : Level) (h : levelOKW c lv = true) :
    0 < lv.q ∧ 0 < lv.L ∧ lv.L + c.Q0.length < 2 ^ c.fuel ∧
    (∀ i, i < c.Q0.length →
      (xpow c.Q0 lv.q c.fuel (lv.L + i)).length ≤ c.init.length ∧
      (Wval c lv.q (lv.L + i) - wl c i) % (lv.q : Int) = 0) ∧
    (c.a * lv.ainv) % (lv.q : Int) = 1 % (lv.q : Int) := by
  simp only [levelOKW, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hq, hL⟩, hf⟩, hall⟩, hinv⟩ := h
  exact ⟨hq, hL, hf, fun i hi => hall i hi, hinv⟩

/-- `w` is `L`-periodic modulo `q`. -/
theorem w_period (c : Cert) (u : Nat → Int) (hw : Rec c.Q0 (wseq c u))
    (hwl : ∀ i, i < c.init.length → wseq c u i = wl c i)
    (hlen : c.Q0.length + 2 ≤ c.init.length)
    (lv : Level) (hl : levelOKW c lv = true) :
    ∀ j n, (lv.q : Int) ∣ wseq c u (n + j * lv.L) - wseq c u n := by
  obtain ⟨_, _, hf, hall, _⟩ := levelOKW_spec c lv hl
  have base : ∀ n, (lv.q : Int) ∣ wseq c u (n + lv.L) - wseq c u n := by
    apply rec_dvd_all c.Q0 (lv.q : Int) _ (rec_shift_sub c.Q0 _ hw lv.L)
    intro i hi
    obtain ⟨hlx, hmod⟩ := hall i hi
    have rc := xpow_rep c.Q0 (lv.q : Int) c.fuel (lv.L + i) (by omega) (wseq c u) hw 0
    rw [Nat.zero_add, ap_congr _ (wseq c u) (wl c) 0 (fun j _ h2 => hwl j (by omega))] at rc
    have hm := Int.dvd_of_emod_eq_zero hmod
    have e : wseq c u (i + lv.L) - wseq c u i
        = (wseq c u (lv.L + i) - ap (xpow c.Q0 (lv.q : Int) c.fuel (lv.L + i)) (wl c) 0)
          + (Wval c lv.q (lv.L + i) - wl c i) := by
      rw [hwl i (by omega), Nat.add_comm i lv.L]; simp only [Wval]; grind
    rw [e]; exact Int.dvd_add rc hm
  intro j
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    have e : wseq c u (n + (j+1) * lv.L) - wseq c u n
        = (wseq c u (n + j * lv.L + lv.L) - wseq c u (n + j * lv.L))
          + (wseq c u (n + j * lv.L) - wseq c u n) := by
      rw [show n + (j+1) * lv.L = n + j * lv.L + lv.L by rw [Nat.succ_mul]; omega]; grind
    rw [e]; exact Int.dvd_add (base _) (ih n)

/-- The digit step with a periodic `w`. -/
theorem digitW (c : Cert) (u : Nat → Int) (hw : Rec c.Q0 (wseq c u))
    (hwl : ∀ i, i < c.init.length → wseq c u i = wl c i)
    (hlen0 : c.Q0.length + 2 ≤ c.init.length)
    (lv : Level) (hl : levelOKW c lv = true) (c0 n : Nat) (hn : n % lv.L = c0)
    (hlen : (xpow c.Q0 lv.q c.fuel c0).length ≤ c.init.length)
    (hz : u n = 0) : (lv.q : Int) ∣ (n : Int) - dval c lv c0 := by
  obtain ⟨hq, hLpos, hf, _, hinv⟩ := levelOKW_spec c lv hl
  have hc0 : c0 < 2 ^ c.fuel := by
    have := Nat.mod_lt n hLpos; omega
  have per := w_period c u hw hwl hlen0 lv hl (n / lv.L) c0
  rw [show c0 + n / lv.L * lv.L = n by rw [← hn, Nat.mul_comm]; exact Nat.mod_add_div n lv.L] at per
  have rc := xpow_rep c.Q0 (lv.q : Int) c.fuel c0 hc0 (wseq c u) hw 0
  rw [Nat.zero_add, ap_congr _ (wseq c u) (wl c) 0 (fun i _ h2 => hwl i (by omega))] at rc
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

theorem walkG_sound (c : Cert) (u : Nat → Int) (hw : Rec c.Q0 (wseq c u))
    (hwl : ∀ i, i < c.init.length → wseq c u i = wl c i)
    (hlen0 : c.Q0.length + 2 ≤ c.init.length) :
    ∀ ls : List Level, (∀ lv ∈ ls, levelOKW c lv = true) →
    ∀ ch dead Lcur c0, walkG c Lcur c0 ls ch dead = true →
    ∀ n, n % Lcur = c0 → n < c.N → u n = 0 → n ∈ c.zeros := by
  have fin : ∀ Lcur c0, endOK c Lcur c0 = true →
      ∀ n, n % Lcur = c0 → n < c.N → n ∈ c.zeros := by
    intro Lcur c0 h n hn hN
    simp only [endOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem] at h
    obtain ⟨hNL, hc⟩ := h
    rw [Nat.mod_eq_of_lt (by omega)] at hn
    subst hn
    rcases hc with h | h
    · omega
    · exact h
  intro ls
  induction ls with
  | nil =>
    intro _ ch dead Lcur c0 hwk n hn hN hz
    cases ch with
    | cons e ch => simp [walkG] at hwk
    | nil =>
      cases dead with
      | true => simp [walkG] at hwk
      | false => exact fin Lcur c0 (by simpa [walkG] using hwk) n hn hN
  | cons lv rest ih =>
    intro hls ch dead Lcur c0 hwk n hn hN hz
    have hlv := hls lv (List.mem_cons_self ..)
    have hLpos := (levelOKW_spec c lv hlv).2.1
    cases ch with
    | cons e ch =>
      simp only [walkG, stepOKG, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwk
      obtain ⟨⟨⟨⟨⟨hdiv, hlen⟩, he⟩, hd⟩, hlt⟩, hrest⟩ := hwk
      have hnL : n % lv.L = c0 % lv.L := by
        rw [← hn]; exact (Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hdiv)).symm
      have hq := digitW c u hw hwl hlen0 lv hlv (c0 % lv.L) n hnL hlen hz
      have hq2 : (lv.q : Int) ∣ (n : Int) - e := by
        have h3 := Int.dvd_of_emod_eq_zero hd
        have : (n : Int) - e = ((n : Int) - dval c lv (c0 % lv.L)) - ((e : Int) - dval c lv (c0 % lv.L)) := by grind
        rw [this]; exact Int.dvd_sub hq h3
      have hm := merge n e Lcur lv.q (by rw [hn, he]) (natmod_of_intdvd n e lv.q hq2)
      rw [Nat.mod_eq_of_lt hlt] at hm
      exact ih (fun l h => hls l (List.mem_cons_of_mem _ h)) ch dead _ e hrest n hm hN hz
    | nil =>
      cases dead with
      | false => exact fin Lcur c0 (by simpa [walkG] using hwk) n hn hN
      | true =>
        simp only [walkG, deadOKG, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hwk
        obtain ⟨⟨hdiv, hlen⟩, hg⟩ := hwk
        exfalso
        apply hg
        have hnL : n % lv.L = c0 % lv.L := by
          rw [← hn]; exact (Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hdiv)).symm
        have hq := digitW c u hw hwl hlen0 lv hlv (c0 % lv.L) n hnL hlen hz
        let g := Nat.gcd Lcur lv.q
        have g1 : (g : Int) ∣ (n : Int) - c0 := by
          have hLc : (Lcur : Int) ∣ (n : Int) - c0 :=
            intdvd_of_natmod n c0 Lcur (by rw [← hn, Nat.mod_mod])
          exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) hLc
        have g2 : (g : Int) ∣ (n : Int) - dval c lv (c0 % lv.L) :=
          Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) hq
        apply Int.emod_eq_zero_of_dvd
        have : (c0 : Int) - dval c lv (c0 % lv.L) = ((n : Int) - dval c lv (c0 % lv.L)) - ((n : Int) - c0) := by grind
        rw [this]; exact Int.dvd_sub g2 g1

/-! ## Splitting a class into one declaration per step -/

def LatG (M0 : Nat) (ls : List Level) : Nat → Nat
  | 0 => M0
  | k+1 => Nat.lcm (LatG M0 ls k) (ls.getD k dfl).q

theorem LatG_cons (M0 : Nat) (lv : Level) (rest : List Level) :
    ∀ k, LatG M0 (lv :: rest) (k+1) = LatG (Nat.lcm M0 lv.q) rest k := by
  intro k
  induction k with
  | zero => simp [LatG]
  | succ k ih => simp only [LatG] at *; rw [ih]; simp

theorem walkG_of_steps (c : Cert) (dead : Bool) :
    ∀ (ch : List Nat) (ls : List Level) (M0 c0 : Nat),
    ch.length ≤ ls.length →
    (∀ k, k < ch.length →
      stepOKG c (ls.getD k dfl) (LatG M0 ls k) (cat c0 ch k) (ch.getD k 0) = true) →
    walkG c (LatG M0 ls ch.length) (cat c0 ch ch.length) (ls.drop ch.length) [] dead = true →
    walkG c M0 c0 ls ch dead = true := by
  intro ch
  induction ch with
  | nil => intro ls M0 c0 _ _ h; simpa [LatG, cat] using h
  | cons e ch ih =>
    intro ls M0 c0 hlen hst hend
    cases ls with
    | nil => simp at hlen
    | cons lv rest =>
      simp only [walkG, Bool.and_eq_true]
      refine ⟨by simpa [LatG, cat] using hst 0 (by simp), ?_⟩
      apply ih rest (Nat.lcm M0 lv.q) e (by simp at hlen; omega)
      · intro k hk
        have := hst (k+1) (by simp; omega)
        rw [LatG_cons] at this
        cases k with
        | zero => simpa [cat] using this
        | succ k => simpa [cat] using this
      · simp only [List.length_cons] at hend
        rw [LatG_cons] at hend
        cases hch : ch.length with
        | zero =>
          have h0 : ch = [] := List.eq_nil_of_length_eq_zero hch
          subst h0
          simpa [cat] using hend
        | succ k =>
          rw [hch] at hend
          simpa [cat] using hend

/-- **Soundness** of multi-prime certificates. -/
theorem sound_ofG (c : Cert) (M0 : Nat) (hh : headerG c M0 = true)
    (hlev : ∀ lv ∈ c.levels, levelOKW c lv = true)
    (hcl : ∀ i, i < c.classes.length →
      walkG c M0 i c.levels (c.classes.getD i ([], false)).1
        (c.classes.getD i ([], false)).2 = true)
    (u : Nat → Int)
    (hu : ∀ n, ap c.P u n = 0) (hi : ∀ i, i < c.init.length → u i = c.init.getD i 0) :
    ∀ n, n < c.N → u n = 0 → n ∈ c.zeros := by
  intro n hN hz
  simp only [headerG, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨hP, hlen⟩, h0⟩, h1⟩, hM0⟩, hlen2⟩ := hh
  have hw := w_rec c u hP hu hi hlen h0 h1
  have hwl := w_eq_wl c u hi
  have hr : n % M0 < c.classes.length := by rw [hlen2]; exact Nat.mod_lt _ hM0
  exact walkG_sound c u hw hwl hlen c.levels hlev _ _ M0 (n % M0) (hcl _ hr) n rfl hN hz

theorem getD_tail (Ms : List Nat) (k : Nat) : Ms.tail.getD k 0 = Ms.getD (k+1) 0 := by
  cases Ms with
  | nil => simp
  | cons m rest => simp

/-- Per-step splitting with the moduli given as data (`Ms`), so that no
declaration recomputes the whole chain of `lcm`s. -/
theorem walkG_of_stepsM (c : Cert) (dead : Bool) :
    ∀ (ch : List Nat) (ls : List Level) (Ms : List Nat) (c0 : Nat),
    ch.length ≤ ls.length →
    (∀ k, k < ch.length →
      stepOKG c (ls.getD k dfl) (Ms.getD k 0) (cat c0 ch k) (ch.getD k 0) = true ∧
      Ms.getD (k+1) 0 = Nat.lcm (Ms.getD k 0) (ls.getD k dfl).q) →
    walkG c (Ms.getD ch.length 0) (cat c0 ch ch.length) (ls.drop ch.length) [] dead = true →
    walkG c (Ms.getD 0 0) c0 ls ch dead = true := by
  intro ch
  induction ch with
  | nil => intro ls Ms c0 _ _ h; simpa [cat] using h
  | cons e ch ih =>
    intro ls Ms c0 hlen hst hend
    cases ls with
    | nil => simp at hlen
    | cons lv rest =>
      simp only [walkG, Bool.and_eq_true]
      have h0 := hst 0 (by simp)
      simp only [List.getD_cons_zero, cat] at h0
      refine ⟨by simpa using h0.1, ?_⟩
      have hM1 : Nat.lcm (Ms.getD 0 0) lv.q = Ms.tail.getD 0 0 := by
        rw [getD_tail]; exact h0.2.symm
      rw [hM1]
      apply ih rest Ms.tail e (by simp at hlen; omega)
      · intro k hk
        have := hst (k+1) (by simp; omega)
        rw [getD_tail, getD_tail]
        cases k with
        | zero => simpa [cat] using this
        | succ k => simpa [cat] using this
      · simp only [List.length_cons] at hend
        rw [getD_tail]
        cases hch : ch.length with
        | zero =>
          have h0' : ch = [] := List.eq_nil_of_length_eq_zero hch
          subst h0'
          simpa [cat] using hend
        | succ k =>
          rw [hch] at hend
          simpa [cat] using hend

/-! ## Compact certificates: one final candidate per class

The candidate before step `k` is `cfin % LatG M0 ls k`, so a certificate
need not store the chain: the kernel recomputes each modulus and residue. -/

theorem getD_mem {α : Type} (l : List α) (d : α) (k : Nat) (hk : k < l.length) :
    l.getD k d ∈ l := by
  have e : l.getD k d = l[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
  rw [e]; exact List.getElem_mem hk

theorem closed_sound (c : Cert) (u : Nat → Int) (hw : Rec c.Q0 (wseq c u))
    (hwl : ∀ i, i < c.init.length → wseq c u i = wl c i)
    (hlen0 : c.Q0.length + 2 ≤ c.init.length)
    (ls : List Level) (hlev : ∀ lv ∈ ls, levelOKW c lv = true)
    (M0 cfin K : Nat) (hK : K ≤ ls.length)
    (hst : ∀ k, k < K → stepOKG c (ls.getD k dfl) (LatG M0 ls k)
      (cfin % LatG M0 ls k) (cfin % LatG M0 ls (k+1)) = true)
    (hend : endOK c (LatG M0 ls K) (cfin % LatG M0 ls K) = true) :
    ∀ n, n % M0 = cfin % M0 → n < c.N → u n = 0 → n ∈ c.zeros := by
  intro n hn0 hN hz
  have inv : ∀ k, k ≤ K → n % LatG M0 ls k = cfin % LatG M0 ls k := by
    intro k
    induction k with
    | zero => intro _; simpa [LatG] using hn0
    | succ k ih =>
      intro hk
      have hn := ih (by omega)
      have hs := hst k (by omega)
      have hlv := hlev _ (getD_mem ls dfl k (by omega))
      simp only [stepOKG, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨⟨hdiv, hlen⟩, he⟩, hd⟩, hlt⟩ := hs
      have hnL : n % (ls.getD k dfl).L = cfin % LatG M0 ls k % (ls.getD k dfl).L := by
        rw [← hn]; exact (Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hdiv)).symm
      have hq := digitW c u hw hwl hlen0 _ hlv _ n hnL hlen hz
      have hq2 : ((ls.getD k dfl).q : Int) ∣ (n : Int) - (cfin % LatG M0 ls (k+1) : Nat) := by
        have h3 := Int.dvd_of_emod_eq_zero hd
        have : (n : Int) - (cfin % LatG M0 ls (k+1) : Nat)
            = ((n : Int) - dval c (ls.getD k dfl) (cfin % LatG M0 ls k % (ls.getD k dfl).L))
              - (((cfin % LatG M0 ls (k+1) : Nat) : Int)
                 - dval c (ls.getD k dfl) (cfin % LatG M0 ls k % (ls.getD k dfl).L)) := by grind
        rw [this]; exact Int.dvd_sub hq h3
      have hm := merge n _ (LatG M0 ls k) (ls.getD k dfl).q (by rw [hn, he])
        (natmod_of_intdvd n _ _ hq2)
      rw [Nat.mod_eq_of_lt hlt] at hm
      simpa [LatG] using hm
  have hK' := inv K (Nat.le_refl K)
  simp only [endOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hend
  obtain ⟨hNL, hc⟩ := hend
  rw [Nat.mod_eq_of_lt (by omega)] at hK'
  rcases hc with h | h
  · have : cfin % LatG M0 ls K < LatG M0 ls K := Nat.mod_lt _ (by omega)
    omega
  · rw [hK']; exact h

/-- **Soundness** for a compact certificate with a single starting class. -/
theorem sound_closed1 (c : Cert) (hh : headerG c 1 = true)
    (hlev : ∀ lv ∈ c.levels, levelOKW c lv = true)
    (cfin K : Nat) (hK : K ≤ c.levels.length)
    (hst : ∀ k, k < K → stepOKG c (c.levels.getD k dfl) (LatG 1 c.levels k)
      (cfin % LatG 1 c.levels k) (cfin % LatG 1 c.levels (k+1)) = true)
    (hend : endOK c (LatG 1 c.levels K) (cfin % LatG 1 c.levels K) = true)
    (u : Nat → Int)
    (hu : ∀ n, ap c.P u n = 0) (hi : ∀ i, i < c.init.length → u i = c.init.getD i 0) :
    ∀ n, n < c.N → u n = 0 → n ∈ c.zeros := by
  intro n hN hz
  simp only [headerG, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨hP, hlen⟩, h0⟩, h1⟩, _⟩, _⟩ := hh
  exact closed_sound c u (w_rec c u hP hu hi hlen h0 h1) (w_eq_wl c u hi) hlen
    c.levels hlev 1 cfin K hK hst hend n (by rw [Nat.mod_one, Nat.mod_one]) hN hz

/-! ## Checkpoints: moduli stored every few steps -/

theorem getD_drop' {α : Type} (ls : List α) (lo i : Nat) (d : α) :
    (ls.drop lo).getD i d = ls.getD (lo + i) d := by
  simp [List.getD, List.getElem?_drop]

theorem LatG_shift (M0 : Nat) (ls : List Level) (lo : Nat) :
    ∀ i, LatG M0 ls (lo + i) = LatG (LatG M0 ls lo) (ls.drop lo) i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    show Nat.lcm (LatG M0 ls (lo + i)) (ls.getD (lo + i) dfl).q
      = Nat.lcm (LatG (LatG M0 ls lo) (ls.drop lo) i) ((ls.drop lo).getD i dfl).q
    rw [ih, getD_drop']

theorem ck_next (ls : List Level) (lo n Mj Mj' : Nat) (hM : LatG 1 ls lo = Mj)
    (h : LatG Mj (ls.drop lo) n = Mj') : LatG 1 ls (lo + n) = Mj' := by
  rw [LatG_shift, hM, h]

theorem steps_from_chunk (c : Cert) (ls : List Level) (cfin lo n Mj : Nat)
    (hM : LatG 1 ls lo = Mj)
    (h : ∀ i, i < n → stepOKG c (ls.getD (lo + i) dfl) (LatG Mj (ls.drop lo) i)
      (cfin % LatG Mj (ls.drop lo) i) (cfin % LatG Mj (ls.drop lo) (i+1)) = true) :
    ∀ k, lo ≤ k → k < lo + n → stepOKG c (ls.getD k dfl) (LatG 1 ls k)
      (cfin % LatG 1 ls k) (cfin % LatG 1 ls (k+1)) = true := by
  intro k h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, k = lo + i := ⟨k - lo, by omega⟩
  have := h i (by omega)
  rw [show lo + i + 1 = lo + (i + 1) by omega, LatG_shift 1 ls lo i, LatG_shift 1 ls lo (i+1), hM]
  exact this

end LrsSieve
