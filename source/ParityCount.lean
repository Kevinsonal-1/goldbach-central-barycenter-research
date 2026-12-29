-- This implication does not prove the sign-saving estimate.
import ParityCore
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


theorem count_of_saving {δ : ℝ} (hp : 0 < δ)
    (ht : (t:ℝ) < 2000000000000*T t m y*(log t)^4)
    (h : S t m y ≤ (1-δ)*T t m y) :
    δ*t < 4000000000000*((trueSet t m y).card:ℝ)*(log t)^4 := by
  have hh : δ * T t m y ≤ 2*((trueSet t m y).card:ℝ) := by
    rw [identity]
    linarith only [h]
  linarith only [mul_lt_mul_of_pos_left ht hp,
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (log t)^4)]

/-- Outside the same exceptional set as many_two, any relative one-sided saving
    on a permitted target gives a quantitative lower bound on its true prime labels. -/
theorem many_conditional (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉AbundantTwo.excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
      ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
      let m := 2*n+2*e
      let y := 4*p+2*e+2*j-6
      ∀ δ : ℝ, 0 < δ → S t m y ≤ (1-δ)*T t m y →
      δ*t < 4000000000000*((trueSet t m y).card:ℝ)*(log t)^4 := by
  filter_upwards [many_two A] with t hh
  refine ⟨hh.1,hh.2.1,fun n p hn hn' hc hE e j he hj hg δ hp hs => ?_⟩
  exact count_of_saving hp (hh.2.2 n p hn hn' hc hE e j he hj hg) hs

theorem near_conditional (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉AbundantTwo.excluded t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧
      ∀ δ : ℝ, 0 < δ → S t (2*n+2*e) y ≤ (1-δ)*T t (2*n+2*e) y →
      δ*t < 4000000000000*((trueSet t (2*n+2*e) y).card:ℝ)*(log t)^4 := by
  filter_upwards [many_near A] with t hh
  refine ⟨hh.1,hh.2.1,fun n p hn hn' hc hE e he => ?_⟩
  obtain ⟨y,hy,hg,h⟩ := hh.2.2 n p hn hn' hc hE e he
  exact ⟨y,hy,hg,fun _ hδ hs => count_of_saving hδ h hs⟩

#print axioms count_of_saving
#print axioms many_conditional
#print axioms near_conditional
end
end Barycenter.Parity
