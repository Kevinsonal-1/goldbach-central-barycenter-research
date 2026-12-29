-- The fully expanded version of the two-prime-factor conclusion.
import FourthThree
import ChenSelect

namespace Barycenter.P2
open Finset Real Filter Triple Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
variable {t n p e y m : ℕ}


def witness (t m y : ℕ) :=
  ∃ q r : ℕ, q < m ∧ q.Prime ∧ (m-q).Prime ∧ r < m ∧ r.Prime ∧ q ≠ r ∧
    (m ≤ 4*q ∧ 4*q ≤ 3*m) ∧ q+r=y ∧ 1 < m-r ∧ (m-r).primeFactorsList.length ≤ 2 ∧
    ∀ l : ℕ, l.Prime → l ∣ m-r → t < l^12

theorem expand (h : Accepted2 t m y) : witness t m y := by
  obtain ⟨q,r,⟨hq,h₁,h₂⟩,hr,h₃,hd,hc,he,hu⟩ := h
  exact ⟨q,r,hq,h₁,h₂,hr,h₃,hd,hc,he,hu⟩

def universal (t : ℕ) (E : Finset (ℕ × ℕ)) :=
  ∀ n p : ℕ, 8*t ≤ n → n < 10*t → n ≤ 4*p → 4*p ≤ 3*n → (n,p) ∉ E →
    ∀ e : ℕ, e ≤ 1 →
    (∃ y : ℕ, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3 = y%3 ∧ witness t (2*n+2*e) y) ∧
    ∀ j : ℕ, j ≤ 6 →
      ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
      witness t (2*n+2*e) (4*p+2*e+2*j-6)

theorem all_allowed : ∀ᶠ t : ℕ in atTop, universal t (exceptions2 t) := by
  filter_upwards [every_shift2,within_two2] with t ha hb n p hn hn' h₁ h₂ hf e he
  obtain ⟨y,h₃,h₄,h₅⟩ := hb n p hn hn' ⟨h₁,h₂⟩ hf e he
  exact ⟨⟨y,h₃,h₄,expand h₅⟩,fun j hj hl => expand (ha n p hn hn' ⟨h₁,h₂⟩ hf e j he hj hl)⟩

theorem exceptional_subset (t : ℕ) : exceptions2 t ⊆ tested t := by
  intro a ha
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  exact (mem_filter.mp hi).1

theorem combine (hs : Chen.Signal) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    262144 ≤ 8*t ∧ exceptions2 t ⊆ tested t ∧
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
    (t:ℝ)^2 ≤ 256*(actual t).card*(log t)^2 ∧ universal t (exceptions2 t) := by
  filter_upwards [relative2 Frequencies.Grid.input3 hs A,
    few_exceptions2 Frequencies.Grid.input3 hs A,actual_lower,all_allowed,
    eventually_ge_atTop (32768:ℕ)] with t h₁ h₂ h₃ h₄ h₅
  exact ⟨by omega,exceptional_subset t,h₁,h₂,by linarith only [h₃],h₄⟩

#print axioms Barycenter.Frequencies.Grid.input3
#print axioms all_allowed
#print axioms combine
end
end Barycenter.P2
