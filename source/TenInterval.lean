import MaskInterval
import TenRows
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

open RowEight (inflation)

theorem ten_of_forecast (A : ℕ) : ∀ᶠ t : ℕ in atTop, Forecast Nat.Prime t (A+4) →
    ((extraRows t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉extraRows t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, inflation n * t ≤ Ten.cost * D.card * (log t)^2 ∧
        ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [masked_rectangles (A+4),ten_of_rectangles A] with t h h' hf
  exact h' (h Nat.Prime hf)

theorem windows_ten_rows (hw : Correlation.PolyWindows) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((extraRows t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉extraRows t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, inflation n * t ≤ Ten.cost * D.card * (log t)^2 ∧
        ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [windows_rectangles hw (A+4),ten_of_rectangles A] with t h h'
  exact h' (h Nat.Prime)

/-- A ten-form count with both prime parents. The interval assumption remains explicit. -/
theorem interval_ten_rows (hs : Transfer.IntervalEstimate) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((extraRows t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉extraRows t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, inflation n * t ≤ Ten.cost * D.card * (log t)^2 ∧
        ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j :=
  windows_ten_rows (Transfer.poly_from_interval hs) A

#print axioms RowEight.Ten.series_strength
#print axioms RowEight.Ten.regular_power
#print axioms RowEight.Ten.ten_energy
#print axioms Ten.cost_pos
#print axioms ten_of_forecast
#print axioms windows_ten_rows
#print axioms interval_ten_rows
end
end Barycenter.ShiftMatrix
