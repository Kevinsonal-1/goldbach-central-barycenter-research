import BoostPower
import TenCount
namespace Barycenter.ShiftMatrix.Ten
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Rect RowEight RowEight.Boost
variable {Y : Finset ℕ} {u : ℕ}

def factor := (256000000000*inflation 2:ℝ)^2 * RowEight.Ten.major
lemma factor_pos : 0 < factor := mul_pos (by have := inflation_pos 2; positivity) RowEight.Ten.major_pos

def cost := factor * allowance^2
lemma cost_pos : 0 < cost := mul_pos factor_pos (pow_pos allowance_pos _)

lemma active_mass (h0 : inflation n * t ≤ 64*inflation 2*Y.card*(log t)^2)
    (h1 : (Y.card:ℝ)*power m*t ≤ 2000000000*(log t)^4*(∑ y∈Y,hits t u m y)) :
    inflation n * (t:ℝ)^2 * power m ≤ 256000000000*inflation 2*(log t)^6 * ∑ y∈illuminated t u m Y,hits t u m y := by
  have hp := power_pos m
  let P := fun y => power m * (t:ℝ) ≤ 4000000000*(log t)^4*hits t u m y
  have H (y : ℕ) (_ : y∈Y) :
      4000000000*(log t)^4*hits t u m y ≤
        power m*(t:ℝ)+4000000000*(log t)^4*(if P y then hits t u m y else 0) := by
    split
    · exact le_add_of_nonneg_left (by positivity)
    next h =>
      rw [mul_zero,add_zero]
      exact (lt_of_not_ge h).le
  have hh := sum_le_sum H
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_filter] at hh
  have hs : (Y.card:ℝ)*power m*t ≤ 4000000000*(log t)^4*∑ y∈illuminated t u m Y,hits t u m y := by
    unfold illuminated
    unfold P at hh
    linarith only [hh,h1]
  have hπ := inflation_pos 2
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ inflation 2 * (log t)^2 by positivity),
    mul_le_mul_of_nonneg_right h0 (mul_nonneg (power_pos m).le (Nat.cast_nonneg t))]

lemma power_rule {Y : Finset ℕ} (ht : 0 < t)
    (h0 : inflation n * t ≤ 64*inflation 2*Y.card*(log t)^2)
    (h1 : (Y.card:ℝ)*power m*t ≤ 2000000000*(log t)^4*(∑ y∈Y,hits t u m y))
    (h2 : ∀ y∈Y, hits t u m y ≤ count m y)
    (h3 : (∑ y∈Y,(count m y)^2)*(log t)^10 ≤ RowEight.Ten.major * (inflation m)^4 * inflation n * (t:ℝ)^3) :
    inflation n * t * (power m)^2 ≤ factor * (inflation m)^4 * (illuminated t u m Y).card * (log t)^2 := by
  let U := illuminated t u m Y
  have hl := log_natCast_nonneg t
  have hu : U ⊆ Y := filter_subset _ _
  have h4 : (∑ y∈U,hits t u m y)^2 ≤ (U.card:ℝ) * ∑ y∈Y,(count m y)^2 := by
    refine (sq_sum_le_card_mul_sum_sq (s:=U) (f:=hits t u m)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine (sum_le_sum (s:=U) (g:=fun y => (count m y)^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _))
    intro y hy
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h2 _ (hu hy)) 2
  have hn := inflation_pos n
  have h5 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hn.le (sq_nonneg _)) (power_pos m).le) (active_mass h0 h1) 2
  rw [mul_pow ((256000000000*inflation 2:ℝ)*(log t)^6)] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < inflation n * (t:ℝ)^3)
  calc
    _ = (inflation n * (t:ℝ)^2 * power m)^2 := by ring
    _ ≤ _ := h6
    _ = (256000000000*inflation 2:ℝ)^2 * U.card * (log t)^2 * ((∑ y∈Y,(count m y)^2)*(log t)^10) := by ring
    _ ≤ (256000000000*inflation 2:ℝ)^2 * U.card * (log t)^2 * (RowEight.Ten.major*(inflation m)^4*inflation n*(t:ℝ)^3) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by unfold factor U; ring


lemma cancel_power {D : Finset ℕ}
    (h : inflation n * t * (power m)^2 ≤ factor * (inflation m)^4 * D.card * (log t)^2) :
    inflation n * t ≤ cost * D.card * (log t)^2 := by
  have hl := pow_nonneg (log_natCast_nonneg t) 2
  have hp := power_floor m
  have hs : (inflation m)^4 ≤ (power m * allowance)^2 :=
    by simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hp 2
  apply le_of_mul_le_mul_right _ (pow_pos (power_pos m) 2)
  calc
    _ ≤ _ := h
    _ ≤ factor * (power m * allowance)^2 * D.card * (log t)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs factor_pos.le) (Nat.cast_nonneg _)) hl
    _ = _ := by unfold cost;ring

#print axioms power_rule
#print axioms cancel_power
end
end Barycenter.ShiftMatrix.Ten
