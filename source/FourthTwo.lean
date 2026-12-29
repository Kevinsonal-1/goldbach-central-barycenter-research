-- On almost all central positions, three primes and a fourth entry with at most two prime factors.
-- Uses FourthThree from the companion grid directory.
import ChenSignal
import FourthThree

namespace Barycenter.Chen
open Finset Real Filter Triple Barycenter.Frequencies.Grid
open scoped Classical
noncomputable section
theorem combined2 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
    (∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions2 t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
          Accepted2 t (2*n+2*e) (4*p+2*e+2*j-6)) ∧
    (∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions2 t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted2 t (2*n+2*e) y) :=
  (relative2 input3 signal A).and ((few_exceptions2 input3 signal A).and (every_shift2.and within_two2))


#print axioms signal
#print axioms input3
#print axioms combined2
end
end Barycenter.Chen
