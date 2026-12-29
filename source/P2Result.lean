-- Unconditional 3 + P₂, with two branches, all admissible shifts, and a common exceptional set.
-- This is an intermediate theorem. In particular m-r may be a product of two primes.
import P2Statement
import ChenSignal
import RichTwo

namespace Barycenter.P2
open Finset Real Filter Triple Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
variable {t n p e y m : ℕ}


theorem three_primes_and_P2 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    262144 ≤ 8*t ∧ exceptions2 t ⊆ tested t ∧
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
    (t:ℝ)^2 ≤ 256*(actual t).card*(log t)^2 ∧ universal t (exceptions2 t) :=
  combine signal A

open BranchTwo

theorem many_P2 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
    ((excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
    (∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
        (t:ℝ)/(log t)^12 < ((tickets t (2*n+2*e) (4*p+2*e+2*j-6)).card:ℝ)+1) ∧
    (∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧
        (t:ℝ)/(log t)^12 < ((tickets t (2*n+2*e) y).card:ℝ)+1) :=
  (rich_relative Frequencies.Grid.input3 signal A).and
    ((few_excluded Frequencies.Grid.input3 signal A).and (rich_shifts.and rich_distance))

#print axioms Barycenter.Chen.signal
#print axioms Barycenter.Frequencies.Grid.input3
#print axioms three_primes_and_P2
#print axioms many_P2
end
end Barycenter.P2
