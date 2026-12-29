import IntervalEstimate
import MaskWindows
namespace Barycenter.ShiftMatrix
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

/-- Conditional on the stated interval estimate, with the correction allowed in that estimate.
    No assertion here proves the external analytic result. -/
theorem interval_rectangles (hs : Transfer.IntervalEstimate) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop, Rectangles Q t a :=
  windows_rectangles (Transfer.poly_from_interval hs) a

theorem interval_prime_rows (hs : Transfer.IntervalEstimate) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((obstacles Nat.Prime t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉obstacles Nat.Prime t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, (t:ℝ) ≤ cost * D.card * (log t)^3 ∧
        ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j :=
  windows_prime_rows (Transfer.poly_from_interval hs) A

#print axioms interval_rectangles
#print axioms interval_prime_rows
end
end Barycenter.ShiftMatrix
