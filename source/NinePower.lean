import NineCount
import PrimeParents
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open RowsPrime Rect
variable {Y : Finset ℕ} {u : ℕ}

def factor := (64000000000:ℝ)^2 * major
lemma factor_pos : 0 < factor := mul_pos (by norm_num) major_pos

lemma active_mass (h0 : (t:ℝ) ≤ 16*Y.card*log t)
    (h1 : (Y.card:ℝ)*t ≤ 2000000000*(log t)^4*(∑ y∈Y,hits t u m y)) :
    (t:ℝ)^2 ≤ 64000000000*(log t)^5 * ∑ y∈RowsPrime.active t u m Y,hits t u m y := by
  let P := fun y => (t:ℝ) ≤ 4000000000*(log t)^4*hits t u m y
  have H (y : ℕ) (_ : y∈Y) :
      4000000000*(log t)^4*hits t u m y ≤
        (t:ℝ)+4000000000*(log t)^4*(if P y then hits t u m y else 0) := by
    split
    · exact le_add_of_nonneg_left (by positivity)
    next h =>
      rw [mul_zero,add_zero]
      exact (lt_of_not_ge h).le
  have hh := sum_le_sum H
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_filter] at hh
  have hs : (Y.card:ℝ)*t ≤ 4000000000*(log t)^4*∑ y∈RowsPrime.active t u m Y,hits t u m y := by
    unfold RowsPrime.active
    unfold P at hh
    linarith only [hh,h1]
  linarith only [mul_le_mul_of_nonneg_right hs (log_natCast_nonneg t),
    mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg t)]

lemma power_rule {Y : Finset ℕ} (ht : 0 < t)
    (h0 : (t:ℝ) ≤ 16*Y.card*log t)
    (h1 : (Y.card:ℝ)*t ≤ 2000000000*(log t)^4*(∑ y∈Y,hits t u m y))
    (h2 : ∀ y∈Y, hits t u m y ≤ count m y)
    (h3 : (∑ y∈Y,(count m y)^2)*(log t)^9 ≤ major * (inflation m)^4 * (t:ℝ)^3) :
    (t:ℝ) ≤ factor * (inflation m)^4 * (RowsPrime.active t u m Y).card * log t := by
  let U := RowsPrime.active t u m Y
  have hl := log_natCast_nonneg t
  have hu : U ⊆ Y := filter_subset _ _
  have h4 : (∑ y∈U,hits t u m y)^2 ≤ (U.card:ℝ) * ∑ y∈Y,(count m y)^2 := by
    refine (sq_sum_le_card_mul_sum_sq (s:=U) (f:=hits t u m)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine (sum_le_sum (s:=U) (g:=fun y => (count m y)^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _))
    intro y hy
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h2 _ (hu hy)) 2
  have h5 := pow_le_pow_left₀ (sq_nonneg _) (active_mass h0 h1) 2
  rw [mul_pow] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t:ℝ)^3)
  calc
    _ = ((t:ℝ)^2)^2 := by ring
    _ ≤ _ := h6
    _ = (64000000000:ℝ)^2 * U.card * log t * ((∑ y∈Y,(count m y)^2)*(log t)^9) := by ring
    _ ≤ (64000000000:ℝ)^2 * U.card * log t * (major*(inflation m)^4*(t:ℝ)^3) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by unfold factor U; ring

#print axioms power_rule
end
end Barycenter.RowEight.Nine
