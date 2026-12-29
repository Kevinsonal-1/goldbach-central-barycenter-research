-- This is a standalone statement of the 3 + P₂ milestone.
-- All the substantive ingredients are proved in its imports.
import P2Result
import AbundantTwo

namespace Barycenter.P2
open Finset Real Filter Triple Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
variable {t n p e y m : ℕ}


def labels (t m y : ℕ) := (range m).filter fun q =>
  ∃ r : ℕ, (q < m ∧ q.Prime ∧ (m-q).Prime) ∧ r < m ∧ r.Prime ∧ q ≠ r ∧
    (m ≤ 4*q ∧ 4*q ≤ 3*m) ∧ q+r=y ∧
    (1 < m-r ∧ (m-r).primeFactorsList.length ≤ 2 ∧
      ∀ l : ℕ, l.Prime → l ∣ m-r → t < l^12)

def valid (t : ℕ) :=
  (((Ico (8*t) (10*t)) ×ˢ range (10*t)).filter fun x =>
    x.1 ≤ 4*x.2 ∧ 4*x.2 ≤ 3*x.1).filter fun x =>
      Even x.1 ∧ (x.2 < x.1 ∧ x.2.Prime ∧ (x.1-x.2).Prime)

lemma valid_eq (t : ℕ) : valid t = actual t := by
  ext x
  simp only [valid,actual,tested,mem_filter]
  rfl

def supplies (t m y : ℕ) :=
  witness t m y ∧ (t:ℝ) < 2000000000000*((labels t m y).card:ℝ)*(log t)^4

lemma supply_of_count (h : (t:ℝ) <
    2000000000000*((AbundantTwo.tickets t m y).card:ℝ)*(log t)^4) :
    supplies t m y := by
  have hp : (AbundantTwo.tickets t m y).Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,Nat.cast_zero,mul_zero,zero_mul] at h
    exact (Nat.cast_nonneg (α:=ℝ) t).not_gt h
  obtain ⟨q,hq⟩ := hp
  exact ⟨expand ⟨q,(mem_filter.mp hq).2⟩,h⟩

/-- One exceptional family works for every fixed logarithmic exponent, both branches
    and every admissible shift. Counts are of distinct central labels q. -/
theorem certified :
    ∃ E : ℕ → Finset (ℕ × ℕ), ∀ A : ℕ, ∀ᶠ t : ℕ in atTop,
      262144 ≤ 8*t ∧ E t ⊆ valid t ∧
      ((E t).card:ℝ)*(log t)^A ≤ (valid t).card ∧
      ((E t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      (t:ℝ)^2 ≤ 256*(valid t).card*(log t)^2 ∧
      ∀ n p : ℕ, (n,p) ∈ valid t → (n,p) ∉ E t →
        ∀ e : ℕ, e ≤ 1 →
        (∃ y : ℕ, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ supplies t (2*n+2*e) y) ∧
        ∀ j : ℕ, j ≤ 6 →
          ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
          supplies t (2*n+2*e) (4*p+2*e+2*j-6) := by
  refine ⟨fun t => valid t ∩ AbundantTwo.excluded t,fun A => ?_⟩
  filter_upwards [AbundantTwo.many_two A,AbundantTwo.many_near A,three_primes_and_P2 A]
    with t ha hb hc
  have hle : (((valid t ∩ AbundantTwo.excluded t).card):ℝ)*(log t)^A ≤
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right))
      (pow_nonneg (log_natCast_nonneg _) _)
  refine ⟨hc.1,inter_subset_left,hle.trans (by rw [valid_eq];exact ha.1),hle.trans ha.2.1,
    by rw [valid_eq];exact hc.2.2.2.2.1,
    fun n p hv hf e he => ?_⟩
  have hn : (n,p)∉AbundantTwo.excluded t := fun hh => hf (mem_inter.mpr ⟨hv,hh⟩)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hv).1
  obtain ⟨hu,hu'⟩ := mem_Ico.mp (mem_product.mp h₁).1
  obtain ⟨y,hy,hg,h⟩ := hb.2.2 n p hu hu' h₂ hn e he
  exact ⟨⟨y,hy,hg,supply_of_count h⟩,fun j hj hl =>
    supply_of_count (ha.2.2 n p hu hu' h₂ hn e j he hj hl)⟩

#print axioms Barycenter.Chen.signal
#print axioms Barycenter.Frequencies.Grid.input3
#print axioms Barycenter.Chen.combined2
#print axioms Barycenter.AbundantTwo.many_two
#print axioms Barycenter.AbundantTwo.many_near
#print axioms certified
end
end Barycenter.P2
