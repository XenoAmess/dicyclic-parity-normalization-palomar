module

public import Std

@[expose] public section
instance (priority := high) Dicyclic.nonzero4 : NeZero 4 := ⟨Nat.succ_ne_zero 3⟩
instance (priority := high) Dicyclic.nonzero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩

/-! Gaussian binomial expansion of the probability generating function.
The row recursion is [n+1,t] = 2^t [n,t] + [n,t-1]. -/
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]

def g : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, t+1 => (2:R)^(t+1) * g n (t+1) + g n t

theorem above (n t : Nat) (h : n < t) : (g n t : R) = 0 := by
  induction n generalizing t with
  | zero => cases t with
    | zero => omega
    | succ t => rfl
  | succ n ih => cases t with
    | zero => omega
    | succ t =>
      rw [g, ih (t+1) (by omega), ih t (by omega)]
      grind

def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)

def eval (z : R) (n : Nat) : Nat → R
  | 0 => 0
  | t+1 => eval z n t + g n t * factor z t

theorem step (z : R) (n t : Nat) :
    eval z (n+1) (t+1) = z*eval z n t + 2^t * g n t * factor z t := by
  induction t with
  | zero => cases n <;> simp only [eval, g, factor] <;> grind
  | succ t ih =>
    rw [eval, ih, g, show eval z n (t+1) = eval z n t + g n t * factor z t by rfl, factor]
    grind

theorem expansion (z : R) (n : Nat) : eval z n (n+1) = z^n := by
  induction n with
  | zero => simp only [eval, g, factor]; grind
  | succ n ih =>
    rw [step z n (n+1), ih, above n (n+1) (by omega)]
    grind

end Dicyclic.Newton


/-! The parity polynomial. With Q=2 and parameter a, its j-th summand
is the Gaussian coefficient times (z-1)...(z-Q^(j-1)) times
(1-a)...(1-a*4^(m-j-1)). The specialization z=a*2^(m-1)
annihilates the entire polynomial when m is odd. -/
namespace Dicyclic.Cancellation
open Lean.Grind Dicyclic.Newton
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1500000

def prodQ (a : R) : Nat → R
  | 0 => 1
  | n+1 => prodQ a n * (1-a*(2^n)*(2^n))

theorem shift (a : R) (n : Nat) :
    prodQ a (n+1) = (1-a) * prodQ (a*2*2) n := by
  induction n with
  | zero => simp only [prodQ]; grind
  | succ n ih =>
    rw [prodQ, ih, prodQ, Semiring.pow_succ]
    grind

theorem remove (n j : Nat) :
    (1-2^(n+1-j)) * g (n+1) j = ((1:R)-2^(n+1)) * g n j := by
  induction n generalizing j with
  | zero =>
    match j with
    | 0 => rfl
    | 1 => simp only [g]; grind
    | j+2 => rw [above 1 _ (by omega), above 0 _ (by omega)]; grind
  | succ n ih =>
    cases j with
    | zero => simp only [g, Nat.sub_zero]
    | succ j =>
      by_cases h : n+1 < j
      · rw [above (n+2) _ (by omega), above (n+1) _ (by omega)]; grind
      have hpow : (2:R)^(n+1-j) * 2^j = 2^(n+1) := by
        rw [← Semiring.pow_add, Nat.sub_add_cancel (by omega)]
      have prev := ih j
      rw [show (g (n+1+1) (j+1) : R) = 2^(j+1)*g (n+1) (j+1) + g (n+1) j by rfl, Nat.succ_sub_succ_eq_sub]
      have next : (g (n+1) (j+1) : R) = 2^(j+1)*g n (j+1) + g n j := rfl
      have other := ih (j+1)
      by_cases hj : j = n+1
      · subst j
        simp only [Nat.sub_self]
        rw [above (n+1) (n+1+1) (by omega)]
        grind
      rw [show n+1-j = n+1-(j+1)+1 by omega, Semiring.pow_succ] at hpow prev ⊢
      grind

def total (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => total f n + f n

def summandQ (a z : R) (m j : Nat) :=
  g m j * factor z j * prodQ a (m-j)

def polynomial (a z : R) (m : Nat) := total (summandQ a z m) (m+1)

theorem collect (a z : R) (n j : Nat) :
    total (summandQ a z (n+1)) (j+1) =
      total (fun i => g n i * factor z i *
        (2^i * prodQ a (n+1-i) + (z-2^i)*prodQ a (n-i))) j +
      g n j * factor z j * 2^j * prodQ a (n+1-j) := by
  induction j with
  | zero => cases n <;> simp only [total, summandQ, g, factor, Nat.sub_zero] <;> grind
  | succ j ih =>
    rw [total, ih, total.eq_2 (fun i => g n i * factor z i *
      (2^i * prodQ a (n+1-i) + (z-2^i)*prodQ a (n-i))) j]
    unfold summandQ
    rw [g, factor, Nat.succ_sub_succ_eq_sub]
    grind

theorem collapse (a z : R) (n j : Nat) (h : j ≤ n+1)
    (hz : z = a*2^(n+1)) :
    g (n+1) j * factor z j *
      (2^j * prodQ a (n+2-j) + (z-2^j)*prodQ a (n+1-j)) =
    z * (1-2^(n+1)) * (1-a) * summandQ (a*2*2) z n j := by
  have hp : (2:R)^(n+1-j) * 2^j = 2^(n+1) := by
    rw [← Semiring.pow_add, Nat.sub_add_cancel h]
  have he : 2^j * prodQ a (n+2-j) + (z-2^j)*prodQ a (n+1-j) =
      z * (1-2^(n+1-j)) * prodQ a (n+1-j) := by
    rw [show n+2-j = n+1-j+1 by omega, prodQ]
    grind
  rw [he]
  unfold summandQ
  have hr := remove (R := R) n j
  by_cases hj : j = n+1
  · subst j
    rw [above n (n+1) (by omega)]
    simp only [Nat.sub_self]
    grind
  have hs : prodQ a (n+1-j) = (1-a) * prodQ (a*2*2) (n-j) := by
    rw [show n+1-j = n-j+1 by omega, shift]
  grind

theorem recurrence (a z : R) (n : Nat) (hz : z = a*2^(n+1)) :
    polynomial a z (n+2) = z*(1-2^(n+1))*(1-a) * polynomial (a*2*2) z n := by
  have ht (k : Nat) (hk : k ≤ n+2) :
      total (fun i => g (n+1) i * factor z i *
        (2^i * prodQ a (n+2-i) + (z-2^i)*prodQ a (n+1-i))) k =
      z*(1-2^(n+1))*(1-a) * total (summandQ (a*2*2) z n) k := by
    induction k with
    | zero => simp only [total]; grind
    | succ k ih =>
      rw [total, ih (by omega), collapse a z n k (by omega) hz, total]
      grind
  unfold polynomial
  rw [collect a z (n+1) (n+2), ht (n+2) (by omega),
      above (n+1) (n+2) (by omega), total.eq_2 (summandQ (a*2*2) z n) (n+1)]
  unfold summandQ
  rw [above n (n+1) (by omega)]
  grind

theorem odd_zero (a z : R) (n : Nat) (hz : z = a*2^(2*n)) :
    polynomial a z (2*n+1) = 0 := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, Semiring.pow_zero, polynomial, total, summandQ, g, prodQ, factor] at *
    grind
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, recurrence a z (2*n+1) hz,
      ih (a*2*2) (by rw [hz, Nat.mul_add, Semiring.pow_add]; grind)]
    grind

/-- The two parity projections of T_j have this coupled recurrence when
multiplication by one Laurent monomial switches the parity of a term. -/
structure Pair (a : R) (m : Nat) where
  even : Nat → R
  odd : Nat → R
  shiftBy : Nat → R
  stepE : ∀ j, j < m → even j = even (j+1) + shiftBy j * odd (j+1)
  stepO : ∀ j, j < m → odd j = odd (j+1) + shiftBy j * even (j+1)
  square : ∀ j, j < m → shiftBy j * shiftBy j = a * 2^(m-1-j) * 2^(m-1-j)

def diff {a : R} {m : Nat} (p : Pair a m) (j : Nat) :=
  p.even j * p.even j - p.odd j * p.odd j

theorem one_step {a : R} {m : Nat} (p : Pair a m) (j : Nat) (hj : j < m) :
    diff p j = (1-a*2^(m-1-j)*2^(m-1-j)) * diff p (j+1) := by
  unfold diff
  rw [p.stepE j hj, p.stepO j hj, ← p.square j hj]
  grind

theorem project {a : R} {m : Nat} (p : Pair a m) (j : Nat) (hj : j ≤ m) :
    diff p j = prodQ a (m-j) * diff p m := by
  suffices ∀ b i : Nat, i+b = m → diff p i = prodQ a b * diff p m from
    this (m-j) j (by omega)
  intro b
  induction b with
  | zero =>
    intro i h
    rw [prodQ, show i=m by omega]
    grind
  | succ b ih =>
    intro i h
    rw [one_step p i (by omega), ih (i+1) (by omega),
        show m-1-i=b by omega, prodQ]
    grind

def projected (z : R) (f : Nat → R) (m i : Nat) :=
  total (fun j => g m j * factor z j * (f j * f j)) i

theorem weighted_difference {a : R} {m : Nat} (p : Pair a m) (z : R)
    (i : Nat) (hi : i ≤ m+1) :
    projected z p.even m i - projected z p.odd m i =
      total (summandQ a z m) i * diff p m := by
  unfold projected
  induction i with
  | zero => simp only [total]; grind
  | succ i ih =>
    have h := project p i (by omega)
    specialize ih (by omega)
    unfold diff at *
    simp only [total]
    unfold summandQ at *
    grind

/-- Exact equality of the parity transforms for every odd multiplicity.
No choice of values of t or of the Laurent variable is required. -/
theorem parity_transform {a : R} {n : Nat} (p : Pair a (2*n+1)) (z : R)
    (hz : z = a*2^(2*n)) :
    projected z p.even (2*n+1) (2*n+2) = projected z p.odd (2*n+1) (2*n+2) := by
  have h := weighted_difference p z (2*n+2) (by omega)
  have h0 := odd_zero a z n hz
  unfold polynomial at h0
  rw [h0] at h
  grind

end Dicyclic.Cancellation

namespace Dicyclic.Diagnostics
open Lean.Grind Dicyclic.Cancellation
def evenProduct (z : Rat) : Nat → Rat
  | 0 => 1
  | j+1 => z*(1-2^(2*j+1))*(1-z/2^(2*j+1))*evenProduct z j

theorem even_product (z a : Rat) (n : Nat) (h : z = a*2^(2*n-1) ∨ n=0) :
    polynomial a z (2*n) = evenProduct z n := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.mul_zero, Nat.sub_self, polynomial, total, summandQ, Newton.g, prodQ, Newton.factor,
      evenProduct]
    grind
  | succ n ih =>
    have e : z = a*2^(2*n+1) := by
      rw [show 2*n+1 = 2*(n+1)-1 by omega]
      exact h.resolve_right (by omega)
    have d : z/2^(2*n+1) = a := by
      rw [e,Rat.mul_div_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide +kernel)))]
    rw [show 2*(n+1)=2*n+2 by omega,recurrence _ _ _ e,evenProduct,d,ih]
    by_cases hn : n=0
    · exact .inr hn
    left
    rw [e,show 2*n+1 = 2*n-1+2 by omega,Semiring.pow_add]
    grind

end Dicyclic.Diagnostics

namespace Dicyclic.Normalization
open Lean.Grind
variable {R : Type} [CommRing R]
set_option maxHeartbeats 2500000

def choose (q : R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, i+1 => q^(i+1) * choose q n (i+1) + choose q n i

def poch (a q : R) : Nat → R
  | 0 => 1
  | j+1 => poch a q j * (1-a*q^j)

def fall (q : R) (n : Nat) : Nat → R
  | 0 => 1
  | j+1 => fall q n j * (1-q^(n-j))

def linear (q z : R) : Nat → R
  | 0 => 1
  | j+1 => linear q z j * (z-q^j)

theorem fall_step (q : R) (n j : Nat) :
    fall q (n+1) (j+1) = (1-q^(n+1)) * fall q n j := by
  induction j with
  | zero => simp only [fall,Nat.sub_zero]; grind
  | succ j ih =>
    rw [fall, ih, Nat.succ_sub_succ_eq_sub, fall]
    grind

theorem choose_above (q : R) (n j : Nat) (h : n < j) : choose q n j = 0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ => rfl
  | succ n ih => cases j with
    | zero => omega
    | succ j => rw [choose,ih (j+1) (by omega),ih j (by omega)]; grind

theorem choose_poch (q : R) (n j : Nat) (hj : j ≤ n) :
    choose q n j * poch q q j = fall q n j := by
  induction n generalizing j with
  | zero =>
    have : j=0 := by omega
    subst j
    simp only [choose,poch,fall]
    grind
  | succ n ih =>
    cases j with
    | zero => simp only [choose,poch,fall]; grind
    | succ j =>
      have h₀ := ih j (by omega)
      have h₁ : choose q n (j+1) * poch q q (j+1) = fall q n (j+1) := by
        by_cases h : j < n
        · exact ih (j+1) h
        · rw [choose_above q n (j+1) (by omega),fall,
              show n-j=0 by omega, Semiring.pow_zero]
          grind
      have h₂ : q^(j+1) * q^(n-j) = q^(n+1) := by
        rw [← Semiring.pow_add, show j+1+(n-j)=n+1 by omega]
      rw [choose,fall_step]
      rw [fall] at h₁
      have h₃ : poch q q (j+1) = poch q q j*(1-q^(j+1)) := by
        rw [poch,Semiring.pow_succ]; grind
      grind

theorem step (u v x y z t q : R) (h : u*x*v=1) (hz : z*t=1) (hu : u=q*y) :
    (1-u)*(z-x)*(1-q*v*t*(x*x)) =
    (1-v*x)*(1-t*x)*(q*x)*(1-q*v*z*(y*y)) := by
  have h₁ : 1-u = -u*(1-v*x) := by grind
  have h₂ : z-x = z*(1-t*x) := by grind
  have h₃ : -u*z*(1-q*v*t*(x*x)) = q*x*(1-q*v*z*(y*y)) := by
    grind
  rw [h₁,h₂]
  grind

theorem pow_square (q : R) (n : Nat) : (q*q)^n = q^n*q^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ,ih,Semiring.pow_succ]; grind

theorem triangle (j : Nat) :
    (j+1)*(j+1+1)/2 = j*(j+1)/2 + (j+1) := by
  rw [Nat.add_mul, Nat.mul_add j (j+1) 1, Nat.mul_one, Nat.one_mul]
  omega

theorem combine (a b c d e f g h k l w x y z r : R)
    (ih : a*b*(c*d)*e = f*g*h*k)
    (recurrence : l*w*x = y*z*r*d) :
    a*l*(b*w)*c*(e*x) = f*(g*y)*(h*z)*(k*r) := by
  grind

/-- Page 10, the single summand with the Gaussian numerator.
Here v is Q^(-m), t is z^(-1), and alpha is Q*v*z. -/
theorem product (q z v t : R) (m j : Nat) (hv : q^m*v=1) (ht : z*t=1)
    (hj : j ≤ m) :
    fall q m j * linear q z j * poch (q*v*z) (q*q) (m-j) * poch (q*v*t) (q*q) j =
    poch (q*v*z) (q*q) m * poch v q j * poch t q j * q^(j*(j+1)/2) := by
  induction j with
  | zero =>
    simp only [Nat.sub_zero,fall,linear,poch,Nat.zero_mul,Nat.zero_div,Semiring.pow_zero]
    grind
  | succ j ih =>
    specialize ih (by omega)
    have hu : q^(m-j) = q*q^(m-(j+1)) := by
      rw [show m-j=m-(j+1)+1 by omega, Semiring.pow_succ]; grind
    have h : q^(m-j)*q^j*v=1 := by
      rw [← Semiring.pow_add, Nat.sub_add_cancel (by omega),hv]
    have s := step _ _ _ _ _ _ _ h ht hu
    rw [← pow_square, ← pow_square, show q*q^j = q^(j+1) by rw [Semiring.pow_succ]; grind] at s
    have h₁ : poch (q*v*z) (q*q) (m-j) =
        poch (q*v*z) (q*q) (m-(j+1))*(1-q*v*z*(q*q)^(m-(j+1))) := by
      rw [show m-j=m-(j+1)+1 by omega, poch]
    rw [h₁] at ih
    rw [fall, linear, poch.eq_2 (q*v*t), poch.eq_2 v, poch.eq_2 t,triangle,Semiring.pow_add]
    exact combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih s

/-- The displayed normalization after clearing both denominators. No assumption
about division at singular values of the finite polynomial is needed. -/
theorem summand (q z v t : R) (m j : Nat) (hv : q^m*v=1) (ht : z*t=1)
    (hj : j ≤ m) :
    choose q m j * linear q z j * poch (q*v*z) (q*q) (m-j) *
      (poch q q j * poch (q*v*t) (q*q) j) =
    poch (q*v*z) (q*q) m * (poch v q j * poch t q j * q^(j*(j+1)/2)) := by
  have a := product q z v t m j hv ht hj
  have b := choose_poch q m j hj
  grind

theorem termination (q v : R) (m : Nat) (h : q^m*v=1) :
    poch v q (m+1) = 0 := by
  rw [poch]
  grind

end Dicyclic.Normalization

namespace Dicyclic.Normalization
open Lean.Grind Dicyclic.Cancellation Dicyclic.Newton
variable {R : Type} [CommRing R]

theorem choose_two (m j : Nat) : choose (2:R) m j = g m j := by
  induction m generalizing j with
  | zero => cases j <;> rfl
  | succ m ih => cases j with
    | zero => rfl
    | succ j => rw [choose,g,ih,ih]

theorem linear_two (z : R) (j : Nat) : linear 2 z j = factor z j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [linear,factor,ih]

theorem poch_two (a : R) (j : Nat) : poch a (2*2) j = prodQ a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [poch,prodQ,ih,pow_square]; grind

theorem initial (a z : R) :
    polynomial a z 0 = 1 ∧ polynomial a a 1 = 0 := by
  simp only [polynomial,total,summandQ,prodQ,g,factor,Nat.sub_zero,Nat.sub_self,Semiring.pow_zero]
  grind

theorem specialize_two (z v t : R) (m j : Nat) (hv : 2^m*v=1) (ht : z*t=1)
    (hj : j ≤ m) :
    summandQ (2*v*z) z m j * (poch 2 2 j * poch (2*v*t) (2*2) j) =
    summandQ (2*v*z) z m 0 * (poch v 2 j * poch t 2 j * 2^(j*(j+1)/2)) := by
  have e := summand 2 z v t m j hv ht hj
  rw [choose_two,linear_two,poch_two (2*v*z),poch_two (2*v*z)] at e
  have h₀ : g m 0 = (1:R) := by cases m <;> rfl
  unfold summandQ
  rw [h₀, factor, Nat.sub_zero]
  grind

end Dicyclic.Normalization
