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

theorem above (n t : Nat) (h : n < t) : (g n t : R) = 0 := by sorry

def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)

def eval (z : R) (n : Nat) : Nat → R
  | 0 => 0
  | t+1 => eval z n t + g n t * factor z t

theorem step (z : R) (n t : Nat) :
    eval z (n+1) (t+1) = z*eval z n t + 2^t * g n t * factor z t := by sorry

theorem expansion (z : R) (n : Nat) : eval z n (n+1) = z^n := by sorry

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
    prodQ a (n+1) = (1-a) * prodQ (a*2*2) n := by sorry

theorem remove (n j : Nat) :
    (1-2^(n+1-j)) * g (n+1) j = ((1:R)-2^(n+1)) * g n j := by sorry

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
      g n j * factor z j * 2^j * prodQ a (n+1-j) := by sorry

theorem collapse (a z : R) (n j : Nat) (h : j ≤ n+1)
    (hz : z = a*2^(n+1)) :
    g (n+1) j * factor z j *
      (2^j * prodQ a (n+2-j) + (z-2^j)*prodQ a (n+1-j)) =
    z * (1-2^(n+1)) * (1-a) * summandQ (a*2*2) z n j := by sorry

theorem recurrence (a z : R) (n : Nat) (hz : z = a*2^(n+1)) :
    polynomial a z (n+2) = z*(1-2^(n+1))*(1-a) * polynomial (a*2*2) z n := by sorry

theorem odd_zero (a z : R) (n : Nat) (hz : z = a*2^(2*n)) :
    polynomial a z (2*n+1) = 0 := by sorry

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
    diff p j = (1-a*2^(m-1-j)*2^(m-1-j)) * diff p (j+1) := by sorry

theorem project {a : R} {m : Nat} (p : Pair a m) (j : Nat) (hj : j ≤ m) :
    diff p j = prodQ a (m-j) * diff p m := by sorry

def projected (z : R) (f : Nat → R) (m i : Nat) :=
  total (fun j => g m j * factor z j * (f j * f j)) i

theorem weighted_difference {a : R} {m : Nat} (p : Pair a m) (z : R)
    (i : Nat) (hi : i ≤ m+1) :
    projected z p.even m i - projected z p.odd m i =
      total (summandQ a z m) i * diff p m := by sorry

/-- Exact equality of the parity transforms for every odd multiplicity.
No choice of values of t or of the Laurent variable is required. -/
theorem parity_transform {a : R} {n : Nat} (p : Pair a (2*n+1)) (z : R)
    (hz : z = a*2^(2*n)) :
    projected z p.even (2*n+1) (2*n+2) = projected z p.odd (2*n+1) (2*n+2) := by sorry

end Dicyclic.Cancellation

namespace Dicyclic.Diagnostics
open Lean.Grind Dicyclic.Cancellation
def evenProduct (z : Rat) : Nat → Rat
  | 0 => 1
  | j+1 => z*(1-2^(2*j+1))*(1-z/2^(2*j+1))*evenProduct z j

theorem even_product (z a : Rat) (n : Nat) (h : z = a*2^(2*n-1) ∨ n=0) :
    polynomial a z (2*n) = evenProduct z n := by sorry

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
    fall q (n+1) (j+1) = (1-q^(n+1)) * fall q n j := by sorry

theorem choose_above (q : R) (n j : Nat) (h : n < j) : choose q n j = 0 := by sorry

theorem choose_poch (q : R) (n j : Nat) (hj : j ≤ n) :
    choose q n j * poch q q j = fall q n j := by sorry

theorem step (u v x y z t q : R) (h : u*x*v=1) (hz : z*t=1) (hu : u=q*y) :
    (1-u)*(z-x)*(1-q*v*t*(x*x)) =
    (1-v*x)*(1-t*x)*(q*x)*(1-q*v*z*(y*y)) := by sorry

theorem pow_square (q : R) (n : Nat) : (q*q)^n = q^n*q^n := by sorry

theorem triangle (j : Nat) :
    (j+1)*(j+1+1)/2 = j*(j+1)/2 + (j+1) := by sorry

theorem combine (a b c d e f g h k l w x y z r : R)
    (ih : a*b*(c*d)*e = f*g*h*k)
    (recurrence : l*w*x = y*z*r*d) :
    a*l*(b*w)*c*(e*x) = f*(g*y)*(h*z)*(k*r) := by sorry

/-- Page 10, the single summand with the Gaussian numerator.
Here v is Q^(-m), t is z^(-1), and alpha is Q*v*z. -/
theorem product (q z v t : R) (m j : Nat) (hv : q^m*v=1) (ht : z*t=1)
    (hj : j ≤ m) :
    fall q m j * linear q z j * poch (q*v*z) (q*q) (m-j) * poch (q*v*t) (q*q) j =
    poch (q*v*z) (q*q) m * poch v q j * poch t q j * q^(j*(j+1)/2) := by sorry

/-- The displayed normalization after clearing both denominators. No assumption
about division at singular values of the finite polynomial is needed. -/
theorem summand (q z v t : R) (m j : Nat) (hv : q^m*v=1) (ht : z*t=1)
    (hj : j ≤ m) :
    choose q m j * linear q z j * poch (q*v*z) (q*q) (m-j) *
      (poch q q j * poch (q*v*t) (q*q) j) =
    poch (q*v*z) (q*q) m * (poch v q j * poch t q j * q^(j*(j+1)/2)) := by sorry

theorem termination (q v : R) (m : Nat) (h : q^m*v=1) :
    poch v q (m+1) = 0 := by sorry

end Dicyclic.Normalization

namespace Dicyclic.Normalization
open Lean.Grind Dicyclic.Cancellation Dicyclic.Newton
variable {R : Type} [CommRing R]

theorem choose_two (m j : Nat) : choose (2:R) m j = g m j := by sorry

theorem linear_two (z : R) (j : Nat) : linear 2 z j = factor z j := by sorry

theorem poch_two (a : R) (j : Nat) : poch a (2*2) j = prodQ a j := by sorry

theorem initial (a z : R) :
    polynomial a z 0 = 1 ∧ polynomial a a 1 = 0 := by sorry

theorem specialize_two (z v t : R) (m j : Nat) (hv : 2^m*v=1) (ht : z*t=1)
    (hj : j ≤ m) :
    summandQ (2*v*z) z m j * (poch 2 2 j * poch (2*v*t) (2*2) j) =
    summandQ (2*v*z) z m 0 * (poch v 2 j * poch t 2 j * 2^(j*(j+1)/2)) := by sorry

end Dicyclic.Normalization
