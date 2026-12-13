import Lean

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace Orbital

structure G where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def mul (a b : G) : G := ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩
def conj (a : G) : G := ⟨a.re,-a.im⟩
def norm (a : G) : Int := a.re*a.re+a.im*a.im
def one : G := ⟨1,0⟩
def gp (a : G) : Nat → G
  | 0 => one
  | n+1 => mul (gp a n) a

theorem geq (a b : G) (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a
  cases b
  simp_all

@[simp] theorem gp_zero (a : G) : gp a 0 = one := rfl
@[simp] theorem gp_succ (a : G) (n : Nat) : gp a (n+1) = mul (gp a n) a := rfl

theorem mul_one (a : G) : mul a one = a := by
  apply geq <;> simp [mul, one]
theorem mul_assoc (a b c : G) : mul (mul a b) c = mul a (mul b c) := by
  apply geq <;> simp [mul] <;> grind
theorem mul_shuffle (a b c d : G) : mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  apply geq <;> simp [mul] <;> grind
theorem gp_add (a : G) (n m : Nat) : gp a (n+m) = mul (gp a n) (gp a m) := by
  induction m with
  | zero => simp [mul_one]
  | succ m ih => simp only [Nat.add_succ, gp_succ, ih, mul_assoc]
theorem gp_product (a b : G) (n : Nat) : gp (mul a b) n = mul (gp a n) (gp b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gp_succ, ih]
    exact mul_shuffle _ _ _ _
theorem gp_multiple (a : G) (n m : Nat) : gp a (n*m) = gp (gp a n) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, gp_add, ih, gp_succ]
theorem conj_mul (a b : G) : conj (mul a b) = mul (conj a) (conj b) := by
  apply geq <;> simp [conj, mul] <;> grind
theorem gp_conj (a : G) (n : Nat) : gp (conj a) n = conj (gp a n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gp_succ, ih, conj_mul]
theorem norm_mul (a b : G) : norm (mul a b) = norm a * norm b := by
  simp [norm, mul]
  grind
theorem norm_gp (a : G) (n : Nat) : norm (gp a n) = norm a ^ n := by
  induction n with
  | zero => simp [norm,one]
  | succ n ih => simp [gp_succ, norm_mul, ih, Int.pow_succ]

def A : G := ⟨8,1⟩
def B : G := ⟨-4,7⟩
def U : G := ⟨2,-1⟩
def V : G := ⟨3,2⟩
def former (n : Nat) : Int := 8*(gp A n).re+4*(gp B n).re+(n:Int)
def newer (n : Nat) : Int := 68*(gp A n).re+8*(gp B n).re-2*(gp B n).im+(n:Int)

-- Method I: discrete axial synchronization. Exact finite phase facts.
theorem axial23 :
    (gp A 12).re % 23 = 0 ∧ (gp B 12).re % 23 = 0 ∧
    (gp A 12).im % 23 = 21 ∧ (gp B 12).im % 23 = 21 ∧
    (gp A 24).im % 23 = 0 ∧ (gp B 24).im % 23 = 0 := by decide

-- Method II: joint orbit, exact geometric intersection.
theorem factorA (n : Nat) : gp A n = mul (gp U n) (gp V n) := by
  rw [← gp_product]
  rfl
theorem factorB_even (k : Nat) : gp B (2*k) = mul (gp U (2*k)) (conj (gp V (2*k))) := by
  rw [← gp_conj, ← gp_product, gp_multiple B 2 k, gp_multiple (mul U (conj V)) 2 k]
  rfl
def dot (a b : G) : Int := a.re*b.re+a.im*b.im
def cross (a b : G) : Int := a.re*b.im-a.im*b.re
def weighted (a : G) : G := ⟨38*a.re-a.im,a.re-30*a.im⟩
theorem lagrange (a b : G) : dot a b * dot a b + cross a b * cross a b = norm a * norm b := by
  simp [dot,cross,norm]
  grind
theorem joint (k : Nat) :
    newer (2*k) = 2*dot (weighted (gp U (2*k))) (gp V (2*k)) + ((2*k:Nat):Int) := by
  unfold newer
  rw [factorA, factorB_even]
  simp [mul,conj,dot,weighted]
  grind
theorem necessary_square (k : Nat) (hz : newer (2*k) = 0) :
    ∃ K : Int, K*K = norm (weighted (gp U (2*k))) * (13:Int)^(2*k) - (k:Int)*(k:Int) := by
  have hd : dot (weighted (gp U (2*k))) (gp V (2*k)) = -(k:Int) := by
    rw [joint] at hz
    omega
  have hn : norm (gp V (2*k)) = (13:Int)^(2*k) := by
    rw [norm_gp]
    rfl
  have h := lagrange (weighted (gp U (2*k))) (gp V (2*k))
  rw [hd, hn] at h
  refine ⟨cross (weighted (gp U (2*k))) (gp V (2*k)), ?_⟩
  grind

-- Method III: exact reflection and local linear remainder.
theorem reverse_minus (x z w q n : Int) :
    (68*x+8*z-2*w+n)-(68*x+8*z+2*w-n*q) = n*(q+1)-4*w := by grind

def Close (m : Int) (a : G) : Prop :=
  ∃ x y : Int, a.re = 1+m*x ∧ a.im = m*y

-- All exponents, no enumeration: first-order expansion modulo m^2.
theorem pow_linear (m u v : Int) (n : Nat) :
    ∃ r s : Int,
      (gp ⟨1+m*u,m*v⟩ n).re = 1+(n:Int)*m*u+m*m*r ∧
      (gp ⟨1+m*u,m*v⟩ n).im = (n:Int)*m*v+m*m*s := by
  induction n with
  | zero =>
    exact ⟨0,0,by simp [one],by simp [one]⟩
  | succ n ih =>
    obtain ⟨r,s,hr,hs⟩ := ih
    refine ⟨(n:Int)*(u*u-v*v)+r+m*(r*u-s*v),
      (n:Int)*(2*u*v)+s+m*(r*v+s*u), ?_, ?_⟩
    all_goals
      simp only [gp_succ, mul, hr, hs]
      have hcast : ((n+1:Nat):Int) = (n:Int)+1 := by omega
      rw [hcast]
      grind

theorem close_pow (m : Int) (a : G) (ha : Close m a) (n : Nat) : Close m (gp a n) := by
  obtain ⟨u,v,hu,hv⟩ := ha
  have he : a = ⟨1+m*u,m*v⟩ := geq _ _ hu hv
  rw [he]
  obtain ⟨r,s,hr,hs⟩ := pow_linear m u v n
  exact ⟨(n:Int)*u+m*r,(n:Int)*v+m*s,by rw [hr]; grind,by rw [hs]; grind⟩

theorem close_raise7 (m : Int) (a : G) (ha : Close m a) (t : Int) (hm : m = 7*t) :
    Close (7*m) (gp a 7) := by
  obtain ⟨u,v,hu,hv⟩ := ha
  have he : a = ⟨1+m*u,m*v⟩ := geq _ _ hu hv
  rw [he]
  obtain ⟨r,s,hr,hs⟩ := pow_linear m u v 7
  refine ⟨u+t*r,v+t*s,?_,?_⟩
  · rw [hr,hm]; grind
  · rw [hs,hm]; grind

theorem closeA7 : Close 7 (gp A 48) := by
  exact ⟨((gp A 48).re-1)/7,(gp A 48).im/7,by decide,by decide⟩
theorem closeB7 : Close 7 (gp B 48) := by
  exact ⟨((gp B 48).re-1)/7,(gp B 48).im/7,by decide,by decide⟩
theorem closeA48 : Close 48 (gp A 48) := by
  exact ⟨((gp A 48).re-1)/48,(gp A 48).im/48,by decide,by decide⟩
theorem closeB48 : Close 48 (gp B 48) := by
  exact ⟨((gp B 48).re-1)/48,(gp B 48).im/48,by decide,by decide⟩

-- A generic exact step certificate for the new sequence.
theorem step_delta (n h : Nat) (m : Int)
    (ha : Close m (gp A h)) (hb : Close m (gp B h)) :
    ∃ q : Int, newer (n+h)-newer n = (h:Int)+m*q := by
  obtain ⟨u,v,hu,hv⟩ := ha
  obtain ⟨r,s,hr,hs⟩ := hb
  refine ⟨68*((gp A n).re*u-(gp A n).im*v) +
      8*((gp B n).re*r-(gp B n).im*s) -
      2*((gp B n).re*s+(gp B n).im*r),?_⟩
  simp only [newer,gp_add,mul,hu,hv,hr,hs]
  have hc : ((n+h:Nat):Int) = (n:Int)+(h:Int) := by omega
  rw [hc]
  grind

theorem finite_new_gate : ∀ i : Fin 48, newer i.val % 48 = 0 → i.val = 4 := by decide
theorem finite_former_gate : ∀ i : Fin 48, former i.val % 48 = 0 → i.val = 36 := by decide

theorem new_gate (n : Nat) (hz : newer n = 0) : n % 48 = 4 := by
  have ha := close_pow 48 _ closeA48 (n/48)
  have hb := close_pow 48 _ closeB48 (n/48)
  rw [←gp_multiple] at ha hb
  obtain ⟨q,hq⟩ := step_delta (n%48) (48*(n/48)) 48 ha hb
  have hn : n%48+48*(n/48) = n := by omega
  rw [hn,hz] at hq
  have hm : newer (n%48) % 48 = 0 := by omega
  exact finite_new_gate ⟨n%48,by omega⟩ hm

-- Complete former-case extension.
theorem former_delta (n h : Nat) (m : Int)
    (ha : Close m (gp A h)) (hb : Close m (gp B h)) :
    ∃ q : Int, former (n+h)-former n = (h:Int)+m*q := by
  obtain ⟨u,v,hu,hv⟩ := ha
  obtain ⟨r,s,hr,hs⟩ := hb
  refine ⟨8*((gp A n).re*u-(gp A n).im*v) +
      4*((gp B n).re*r-(gp B n).im*s),?_⟩
  simp only [former,gp_add,mul,hu,hv,hr,hs]
  have hc : ((n+h:Nat):Int) = (n:Int)+(h:Int) := by omega
  rw [hc]
  grind

theorem former_gate (n : Nat) (hz : former n = 0) : n % 48 = 36 := by
  have ha := close_pow 48 _ closeA48 (n/48)
  have hb := close_pow 48 _ closeB48 (n/48)
  rw [←gp_multiple] at ha hb
  obtain ⟨q,hq⟩ := former_delta (n%48) (48*(n/48)) 48 ha hb
  have hn : n%48+48*(n/48) = n := by omega
  rw [hn,hz] at hq
  have hm : former (n%48) % 48 = 0 := by omega
  exact finite_former_gate ⟨n%48,by omega⟩ hm

def Axis (d : Int) (z : G) : Prop := ∃ a : Int, z.re = d*a
def RealAxis (d : Int) (z : G) : Prop := ∃ a : Int, z.im = d*a

theorem realAxis_mul (d : Int) (z w : G)
    (hz : RealAxis d z) (hw : RealAxis d w) : RealAxis d (mul z w) := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨b,hb⟩ := hw
  refine ⟨z.re*b+a*w.re,?_⟩
  simp [mul,ha,hb]
  grind

theorem axis_mul (d : Int) (z w : G)
    (hz : Axis d z) (hw : RealAxis d w) : Axis d (mul z w) := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨b,hb⟩ := hw
  refine ⟨a*w.re-z.im*b,?_⟩
  simp [mul,ha,hb]
  grind

theorem realAxis_pow (d : Int) (z : G) (hz : RealAxis d z) (n : Nat) :
    RealAxis d (gp z n) := by
  induction n with
  | zero => exact ⟨0,by simp [one]⟩
  | succ n ih => exact realAxis_mul d _ _ ih hz

theorem phase_axis (z : G) (h12 : Axis 23 (gp z 12))
    (h24 : RealAxis 23 (gp z 24)) (n : Nat) (hn : n % 24 = 12) :
    Axis 23 (gp z n) := by
  have he : n = 12+24*(n/24) := by omega
  rw [he]
  rw [gp_add,gp_multiple]
  exact axis_mul 23 _ _ h12 (realAxis_pow 23 _ h24 _)

theorem phaseA (n : Nat) (hn : n % 24 = 12) : Axis 23 (gp A n) :=
  phase_axis A ⟨(gp A 12).re/23,by decide⟩ ⟨(gp A 24).im/23,by decide⟩ n hn
theorem phaseB (n : Nat) (hn : n % 24 = 12) : Axis 23 (gp B n) :=
  phase_axis B ⟨(gp B 12).re/23,by decide⟩ ⟨(gp B 24).im/23,by decide⟩ n hn

-- First-order odd-power expansion, valid for every k.
theorem odd_linear (d a b : Int) (k : Nat) :
    ∃ r s : Int,
      (gp ⟨d*a,b⟩ (2*k+1)).re = (2*(k:Int)+1)*d*a*(-b*b)^k+d*d*r ∧
      (gp ⟨d*a,b⟩ (2*k+1)).im = b*(-b*b)^k+d*d*s := by
  induction k with
  | zero =>
    exact ⟨0,0,by simp [gp,mul,one],by simp [gp,mul,one]⟩
  | succ k ih =>
    obtain ⟨r,s,hr,hs⟩ := ih
    let T : Int := (-b*b)^k
    let c : Int := 2*(k:Int)+1
    refine ⟨c*d*a*a*a*T+r*(d*d*a*a-b*b)-2*d*a*b*s,
      2*c*a*a*b*T+2*d*a*b*r+b*T*a*a+s*(d*d*a*a-b*b), ?_,?_⟩
    all_goals
      have hidx : 2*(k+1)+1 = (2*k+1)+2 := by omega
      rw [hidx,gp_add]
      simp only [mul,hr,hs,show gp ⟨d*a,b⟩ 2 = ⟨d*d*a*a-b*b,2*d*a*b⟩ by
        apply geq <;> simp [gp,mul,one] <;> grind]
      have hc : ((k+1:Nat):Int) = (k:Int)+1 := by omega
      simp only [hc,Int.pow_succ]
      dsimp [T,c]
      grind

theorem axis_raise23 (d t : Int) (z : G) (hd : d=23*t) (hz : Axis d z) :
    Axis (23*d) (gp z 23) := by
  obtain ⟨a,ha⟩ := hz
  have he : z = ⟨d*a,z.im⟩ := geq _ _ ha rfl
  obtain ⟨r,s,hr,hs⟩ := odd_linear d a z.im 11
  change (gp ⟨d*a,z.im⟩ 23).re = _ at hr
  refine ⟨a*(-z.im*z.im)^11+t*r,?_⟩
  rw [he,hr]
  -- Avoid rewriting z inside the right hand side.
  simp only
  grind

-- Strong descent supplies a common divisor of the projections which does not divide n.
theorem separator (n : Nat) (hn : n % 24 = 12) :
    ∃ d : Int, (∃ t : Int, d=23*t) ∧ Axis d (gp A n) ∧
      Axis d (gp B n) ∧ ¬ ∃ q : Int, (n:Int)=d*q := by
  by_cases hp : n % 23 = 0
  · let m := n / 23
    have hnm : n = m*23 := by dsimp [m]; omega
    have hm : m % 24 = 12 := by omega
    have hlt : m < n := by omega
    obtain ⟨d,⟨t,ht⟩,ha,hb,hnd⟩ := separator m hm
    have ha' := axis_raise23 d t _ ht ha
    have hb' := axis_raise23 d t _ ht hb
    rw [←gp_multiple,←hnm] at ha' hb'
    refine ⟨23*d,⟨d,rfl⟩,ha',hb',?_⟩
    intro h
    obtain ⟨q,hq⟩ := h
    apply hnd
    refine ⟨q,?_⟩
    have hni : (n:Int)=23*(m:Int) := by omega
    have hq' : (n:Int)=23*(d*q) := by rw [hq]; grind
    omega
  · refine ⟨23,⟨1,by decide⟩,phaseA n hn,phaseB n hn,?_⟩
    intro h
    obtain ⟨q,hq⟩ := h
    omega
termination_by n

theorem former_no_zero (n : Nat) : former n ≠ 0 := by
  intro hz
  have h := former_gate n hz
  have hn : n % 24 = 12 := by omega
  obtain ⟨d,hd,⟨a,ha⟩,⟨b,hb⟩,hnd⟩ := separator n hn
  apply hnd
  refine ⟨-8*a-4*b,?_⟩
  simp only [former,ha,hb] at hz
  grind

-- Initial conditions and recurrence identity for the closed form.
theorem former_initial :
    former 0=12 ∧ former 1=49 ∧ former 2=374 ∧ former 3=6003 ∧
    former 4=21520 ∧ former 5=150773 := by decide

theorem former_recurrence (n : Nat) :
    former (n+6) = 10*former (n+5)-19*former (n+4)+532*former (n+3)
      -5267*former (n+2)+8970*former (n+1)-4225*former n := by
  simp only [former,gp_add,mul]
  have h1 : (gp A 1).re=8 ∧ (gp A 1).im=1 := by decide
  have h2 : (gp A 2).re=63 ∧ (gp A 2).im=16 := by decide
  have h3 : (gp A 3).re=488 ∧ (gp A 3).im=191 := by decide
  have h4 : (gp A 4).re=3713 ∧ (gp A 4).im=2016 := by decide
  have h5 : (gp A 5).re=27688 ∧ (gp A 5).im=19841 := by decide
  have h6 : (gp A 6).re=201663 ∧ (gp A 6).im=186416 := by decide
  have hb1 : (gp B 1).re=-4 ∧ (gp B 1).im=7 := by decide
  have hb2 : (gp B 2).re=-33 ∧ (gp B 2).im=-56 := by decide
  have hb3 : (gp B 3).re=524 ∧ (gp B 3).im=-7 := by decide
  have hb4 : (gp B 4).re=-2047 ∧ (gp B 4).im=3696 := by decide
  have hb5 : (gp B 5).re=-17684 ∧ (gp B 5).im=-29113 := by decide
  have hb6 : (gp B 6).re=274527 ∧ (gp B 6).im=-7336 := by decide
  simp only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,
    hb1.1,hb1.2,hb2.1,hb2.2,hb3.1,hb3.2,hb4.1,hb4.2,hb5.1,hb5.2,hb6.1,hb6.2,
    Int.natCast_add]
  grind

theorem recurrence_equal (u : Nat → Int)
    (hi : u 0=12 ∧ u 1=49 ∧ u 2=374 ∧ u 3=6003 ∧ u 4=21520 ∧ u 5=150773)
    (hr : ∀ n : Nat, u (n+6) = 10*u (n+5)-19*u (n+4)+532*u (n+3)
      -5267*u (n+2)+8970*u (n+1)-4225*u n) (n : Nat) : u n = former n := by
  by_cases h : n < 6
  · have hh : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases hh with h0|h1|h2|h3|h4|h5 <;> subst n <;> grind [former_initial]
  · let m := n-6
    have hm : n=m+6 := by dsimp [m]; omega
    have e0 := recurrence_equal u hi hr m
    have e1 := recurrence_equal u hi hr (m+1)
    have e2 := recurrence_equal u hi hr (m+2)
    have e3 := recurrence_equal u hi hr (m+3)
    have e4 := recurrence_equal u hi hr (m+4)
    have e5 := recurrence_equal u hi hr (m+5)
    rw [hm,hr,former_recurrence,e0,e1,e2,e3,e4,e5]
termination_by n
decreasing_by all_goals omega

theorem order6_no_zero (u : Nat → Int)
    (hi : u 0=12 ∧ u 1=49 ∧ u 2=374 ∧ u 3=6003 ∧ u 4=21520 ∧ u 5=150773)
    (hr : ∀ n : Nat, u (n+6) = 10*u (n+5)-19*u (n+4)+532*u (n+3)
      -5267*u (n+2)+8970*u (n+1)-4225*u n) (n : Nat) : u n ≠ 0 := by
  rw [recurrence_equal u hi hr n]
  exact former_no_zero n

end Orbital
#print axioms Orbital.former_no_zero
#print axioms Orbital.order6_no_zero
