import MaskResult
import MaskBridge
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

theorem predicate_of_rectangles (A : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop,
    (∀ p : ℕ, p.Prime → Q p) → Rectangles Q t (A+3) →
    ((obstacles Q t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉obstacles Q t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, (t:ℝ) ≤ cost * D.card * (log t)^3 ∧
          ∀ p∈D, p<n ∧ p.Prime ∧ Q (n-p) ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [obstacle_bound A,many_choices,choice_info,
    eventually_ge_atTop (32:ℕ)] with t hb hc hi ht Q hQ h
  refine ⟨hb _ h,?_⟩
  intro n h₁ h₂ he hn
  have hs : strip t n := ⟨h₁,h₂,he⟩
  have hh : n ∉ Twin.holes (18*t) := fun hw => hn (mem_union_left _ hw)
  obtain ⟨r,hr,h₀⟩ := abundant_block hQ ht hs hh
  have hj := lane_bounds (n%3) r
  exact ⟨_,hj.1,hj.2,fun e he' => ⟨choices Q t n r e,
    hc Q n hs hn r hr h₀ e he',hi Q n hs r e he'⟩⟩

/-- Specialization to true Goldbach parents. This is a conditional typical-row theorem. -/
theorem prime_of_rectangles (A : ℕ) : ∀ᶠ t : ℕ in atTop, Rectangles Nat.Prime t (A+3) →
    ((obstacles Nat.Prime t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉obstacles Nat.Prime t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, (t:ℝ) ≤ cost * D.card * (log t)^3 ∧
        ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [predicate_of_rectangles A] with t hh h
  obtain ⟨hb,hq⟩ := hh Nat.Prime (fun _ hp => hp) h
  refine ⟨hb,?_⟩
  intro n h₁ h₂ he hn
  obtain ⟨j,h₃,h₄,hj⟩ := hq n h₁ h₂ he hn
  refine ⟨j,h₃,h₄,?_⟩
  intro e he'
  obtain ⟨D,hd,hD⟩ := hj e he'
  refine ⟨D,hd,?_⟩
  intro p hp
  obtain ⟨h₅,h₆,h₇,hr⟩ := hD p hp
  exact ⟨⟨h₅,h₆,h₇⟩,hr⟩


#print axioms predicate_of_rectangles
#print axioms prime_of_rectangles
end
end Barycenter.ShiftMatrix
