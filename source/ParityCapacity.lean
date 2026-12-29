-- Nonconstant positive weights and individually assigned bucket capacities.
import ParityEnergy
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


variable {k : ℕ → ℕ} {l : ℕ}

def excess (t m y : ℕ) (k : ℕ → ℕ) (l : ℕ) : ℝ :=
  ((bucket t m y l).card - k l : ℕ)

def paid (t m y : ℕ) (k : ℕ → ℕ) :=
  ∑ l∈smallPrimes t m,((min (k l) (bucket t m y l).card : ℕ) : ℝ)

def above (t m y : ℕ) (k : ℕ → ℕ) :=
  (smallPrimes t m).filter fun l => k l < (bucket t m y l).card

def inverseMass (t m y : ℕ) (k : ℕ → ℕ) (w : ℕ → ℝ) :=
  ∑ l∈above t m y k,1/w l

def weightedPairs (t m y : ℕ) (w : ℕ → ℝ) :=
  ∑ l∈smallPrimes t m,w l * ((bucket t m y l).offDiag.card:ℝ)

def residualPairs (t m y : ℕ) (k : ℕ → ℕ) (w : ℕ → ℝ) :=
  ∑ l∈above t m y k,w l * (excess t m y k l)^2

lemma paid_split (t m y : ℕ) (k : ℕ → ℕ) :
    paid t m y k + ∑ l∈above t m y k,excess t m y k l = semis t m y := by
  rw [paid,above,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  unfold excess hits
  split
  next h =>
    rw [min_eq_left h.le,← Nat.cast_add,Nat.add_sub_of_le h.le]
  next h =>
    rw [min_eq_right (le_of_not_gt h),add_zero]

lemma excess_bound (hk : 1 ≤ k l) (t m y : ℕ) :
    (excess t m y k l)^2 ≤ ((bucket t m y l).offDiag.card:ℝ) := by
  unfold excess
  have hh : ((bucket t m y l).card - k l)^2 ≤ (bucket t m y l).offDiag.card := by
    rw [offDiag_card,←Nat.mul_sub_one,sq]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le_sub_left hk _)
  exact_mod_cast hh

lemma excess_moment (hw : ∀ l∈smallPrimes t m, 0 < w l) (k : ℕ → ℕ) (y : ℕ) :
    (T t m y - (trueSet t m y).card - paid t m y k)^2 ≤
      inverseMass t m y k w * residualPairs t m y k w := by
  have he : T t m y - (trueSet t m y).card - paid t m y k =
      ∑ l∈above t m y k,excess t m y k l := by
    linarith only [paid_split t m y k,prime_plus_semi t m y]
  rw [he,inverseMass,residualPairs]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun l hl => div_nonneg zero_le_one (hw l (mem_filter.mp hl).1).le
  · exact fun l hl => mul_nonneg (hw l (mem_filter.mp hl).1).le (sq_nonneg _)
  intro l hl
  rw [←mul_assoc,one_div,inv_mul_cancel₀ (hw l (mem_filter.mp hl).1).ne',one_mul]

theorem capacity_moment (hw : ∀ l∈smallPrimes t m, 0 < w l)
    (hk : ∀ l∈smallPrimes t m,1 ≤ k l) (y : ℕ) :
    (T t m y - (trueSet t m y).card - paid t m y k)^2 ≤
      inverseMass t m y k w * weightedPairs t m y w := by
  have hi : 0 ≤ inverseMass t m y k w := sum_nonneg fun l hl =>
    div_nonneg zero_le_one (hw l (mem_filter.mp hl).1).le
  refine (excess_moment hw k y).trans (mul_le_mul_of_nonneg_left ?_ hi)
  unfold residualPairs weightedPairs
  refine le_trans (b:=∑ l∈above t m y k,w l * ((bucket t m y l).offDiag.card:ℝ))
    (sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
      (excess_bound (hk l (mem_filter.mp hl).1) t m y) (hw l (mem_filter.mp hl).1).le) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun l hl _ => mul_nonneg (hw l hl).le (Nat.cast_nonneg _))

theorem capacity_gap (hw : ∀ l∈smallPrimes t m,0 < w l)
    (hk : ∀ l∈smallPrimes t m,1 ≤ k l)
    (he : inverseMass t m y k w * weightedPairs t m y w < (T t m y - paid t m y k)^2) :
    S t m y < T t m y := by
  by_contra! hn
  have h : ((trueSet t m y).card:ℝ) = 0 := by
    linarith only [hn,identity t m y,Nat.cast_nonneg (α:=ℝ) (trueSet t m y).card]
  have hv := capacity_moment hw hk y
  rw [h,sub_zero] at hv
  exact he.not_ge hv

theorem capacity_lower {C b : ℝ} (hw : ∀ l∈smallPrimes t m,0 < w l)
    (hk : ∀ l∈smallPrimes t m,1 ≤ k l) (hb : paid t m y k ≤ b) (hc : 0 ≤ C)
    (he : inverseMass t m y k w * weightedPairs t m y w ≤ C^2) :
    T t m y - b - C ≤ ((trueSet t m y).card:ℝ) := by
  have h := le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) hc ((capacity_moment hw hk y).trans he)
  linarith only [h,hb]

def occupied (t m y : ℕ) := (smallPrimes t m).filter fun l => 0<(bucket t m y l).card
def repeatedMass (t m y : ℕ) := inverseMass t m y (fun _ => 1) (fun l => l)

lemma paid_one (t m y : ℕ) : paid t m y (fun _ => 1) = ((occupied t m y).card:ℝ) := by
  rw [paid,occupied,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro l _
  split
  next h => rw [min_eq_left h]
  next h => rw [min_eq_right (by omega),show (bucket t m y l).card=0 by omega]

theorem repeated_gap (h : repeatedMass t m y * collision t m y <
    (T t m y - (occupied t m y).card)^2) : S t m y < T t m y := by
  refine capacity_gap (w:=fun l => l) (k:=fun _ => 1) (fun l hl => ?_) (fun _ _ => le_rfl) ?_
  · exact_mod_cast (small_info hl).1.pos
  rw [paid_one]
  exact h

#print axioms excess_moment
#print axioms capacity_moment
#print axioms capacity_gap
#print axioms capacity_lower
#print axioms repeated_gap
end
end Barycenter.Parity
