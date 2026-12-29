import TenInterval
import TenMass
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

theorem ratio_of_rectangles (A : ℕ) : ∀ᶠ t : ℕ in atTop, Rectangles Nat.Prime t (A+5) →
    ((ratioExceptions t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉ratioExceptions t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D ⊆ RowEight.labels n,
          primary n * t ≤ Singular.cost * D.card * (log t)^2 ∧
          inflation n * t ≤ Ten.cost * D.card * (log t)^2 ∧
          ((RowEight.labels n).card:ℝ) ≤ 14 * Singular.cost * D.card ∧
          ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
            Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [ratio_bound A,singular_choices,choice_info,eventually_ge_atTop (32:ℕ)]
    with t h hc hi ht hr
  refine ⟨h hr,?_⟩
  intro n h₁ h₂ he hn
  have hs : strip t n := ⟨h₁,h₂,he⟩
  have hx : n∉extraRows t := fun hh => hn (mem_union_left _ hh)
  have ho : n∉overfull (7*t) := fun hh => hn (mem_union_right _ hh)
  obtain ⟨r,_,hw⟩ := hc n hs hx
  have hj := lane_bounds (n%3) r
  refine ⟨_,hj.1,hj.2,?_⟩
  intro e he'
  have hi' (p : ℕ) (hp : p∈choices Nat.Prime t n r e) :
      Pair n p ∧ Mid n p ∧ n<2*p ∧
      Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e (lane (n%3) r) := by
    obtain ⟨h₅,h₆,h₇,hh⟩ := hi Nat.Prime n hs r e he' p hp
    exact ⟨⟨h₅,h₆,h₇⟩,hh⟩
  refine ⟨_,?_,hw e he',singular_power ht hs (hw e he'),retained ht hs ho (hw e he'),hi'⟩
  intro p hp
  exact RowEight.in_labels.mpr ⟨(hi' p hp).1,(hi' p hp).2.1⟩

theorem windows_ratio_rows (hw : Correlation.PolyWindows) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((ratioExceptions t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉ratioExceptions t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D ⊆ RowEight.labels n,
          primary n * t ≤ Singular.cost * D.card * (log t)^2 ∧
          inflation n * t ≤ Ten.cost * D.card * (log t)^2 ∧
          ((RowEight.labels n).card:ℝ) ≤ 14 * Singular.cost * D.card ∧
          ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
            Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [windows_rectangles hw (A+5),ratio_of_rectangles A] with t h h'
  exact h' (h Nat.Prime)

/-- A fixed fraction of all central labels in each typical row. The same shift
    works in each branch, with a possibly different set D. -/
theorem interval_ratio_rows (hs : Transfer.IntervalEstimate) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((ratioExceptions t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉ratioExceptions t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D ⊆ RowEight.labels n,
          primary n * t ≤ Singular.cost * D.card * (log t)^2 ∧
          inflation n * t ≤ Ten.cost * D.card * (log t)^2 ∧
          ((RowEight.labels n).card:ℝ) ≤ 14 * Singular.cost * D.card ∧
          ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
            Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j :=
  windows_ratio_rows (Transfer.poly_from_interval hs) A

#print axioms Singular.cost_pos
#print axioms ratio_of_rectangles
#print axioms windows_ratio_rows
#print axioms interval_ratio_rows
end
end Barycenter.ShiftMatrix
