import MaskBound
import MaskLift
import MaskDownstream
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

open Correlation

theorem lift_estimate (Q : ℕ → Prop) (ht : 1 ≤ t) : LiftEstimate Q t := by
  intro v
  apply cube_score (N:=128*t+1) (f:=scaledLift t v) Q ht (by omega)
  exact fun _ _ hn => scaledLift_at (by omega) hn

/-- One uniformity assumption gives the masked rectangle estimate for every support predicate. -/
theorem windows_rectangles (hw : PolyWindows) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop, Rectangles Q t a := by
  filter_upwards [rectangles_from_lift hw a,eventually_ge_atTop (1:ℕ)] with t h ht Q
  exact h Q (lift_estimate Q ht)

theorem windows_predicate_rows (hw : PolyWindows) (A : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop,
    (∀ p : ℕ, p.Prime → Q p) →
    ((obstacles Q t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉obstacles Q t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, (t:ℝ) ≤ cost * D.card * (log t)^3 ∧
          ∀ p∈D, p<n ∧ p.Prime ∧ Q (n-p) ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [windows_rectangles hw (A+3),predicate_of_rectangles A] with t h h' Q hQ
  exact h' Q hQ (h Q)

/-- Conditional on polynomial-window U³ uniformity. Labels may vary with e. -/
theorem windows_prime_rows (hw : PolyWindows) (A : ℕ) : ∀ᶠ t : ℕ in atTop, 
    ((obstacles Nat.Prime t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉obstacles Nat.Prime t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, (t:ℝ) ≤ cost * D.card * (log t)^3 ∧
        ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [windows_rectangles hw (A+3),prime_of_rectangles A] with t h h'
  exact h' (h Nat.Prime)

#print axioms lift_estimate
#print axioms windows_rectangles
#print axioms windows_predicate_rows
#print axioms windows_prime_rows
end
end Barycenter.ShiftMatrix
