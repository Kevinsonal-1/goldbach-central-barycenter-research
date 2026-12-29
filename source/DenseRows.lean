import DenseFail
namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open Diagonal (heads)

def removed (t n : ℕ) := (columns t).filter fun p => (n,p)∈discarded t
def weak (t b : ℕ) := (rows t).filter fun n =>
  (t:ℝ) < ((removed t n).card:ℝ)*(log t)^(b+3)
def exceptional (t b : ℕ) := weak t b ∪ Twin.holes (18*t)

lemma fiber_budget (t : ℕ) :
    ∑ n∈rows t,((removed t n).card:ℝ) ≤ (discarded t).card := by
  have h : ∑ n∈rows t,((removed t n).card:ℝ) =
      ∑ x∈rows t ×ˢ columns t, if x∈discarded t then (1:ℝ) else 0 := by
    rw [sum_product]
    refine sum_congr rfl fun n _ => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [h,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (fun x hx => (mem_filter.mp hx).2))

lemma weak_bound (hs : Transfer.IntervalEstimate) (A b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((weak t b).card:ℝ)*(log t)^A ≤ t := by
  filter_upwards [discarded_bound hs (A+(b+3)),eventually_ge_atTop (2:ℕ)] with t h ht
  have hl := log_natCast_nonneg t
  have hh := sum_le_sum (s:=weak t b) (fun n hn => (mem_filter.mp hn).2.le)
  rw [sum_const,nsmul_eq_mul,←sum_mul] at hh
  have hf : ∑ n∈weak t b,((removed t n).card:ℝ) ≤ (discarded t).card :=
    (sum_le_sum_of_subset_of_nonneg (show weak t b ⊆ rows t from filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (fiber_budget t)
  have hx := hh.trans (mul_le_mul_of_nonneg_right hf (pow_nonneg hl _))
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (by exact_mod_cast (show 0<t by omega) : 0 < (t:ℝ))
  linarith only [h,mul_le_mul_of_nonneg_right hx (pow_nonneg hl A)]

theorem exceptional_bound (hs : Transfer.IntervalEstimate) (A b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((exceptional t b).card:ℝ)*(log t)^A ≤ t := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weak_bound hs (A+1) b,binary_holes (A+1),hg.eventually_ge_atTop 19]
    with t h hh hl
  change 19 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hc : ((exceptional t b).card:ℝ) ≤ ((weak t b).card:ℝ)+(Twin.holes (18*t)).card :=
    by exact_mod_cast (card_union_le _ _)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,←pow_succ]
  linarith only [h,hh,mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le (A+1)),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg t)]

def lost (t n : ℕ) := heads (6*t) n ∩ removed t n

lemma lost_bound (ht : 32 ≤ t) (hl : 16 ≤ log t) (hn : strip t n)
    (hx : n∉exceptional t b) :
    (t:ℝ) ≤ 16 * (heads (6*t) n).card * (log t)^2 ∧
    ((lost t n).card:ℝ)*(log t)^b ≤ (heads (6*t) n).card := by
  have ha := abundant_heads ht hn (fun h => hx (mem_union_right _ h))
  have hr : n∈rows t := by
    have := hn.1
    have := hn.2.1
    exact mem_Icc.mpr (by omega)
  have hh : ((removed t n).card:ℝ)*(log t)^(b+3) ≤ t :=
    le_of_not_gt (fun h => hx (mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)))
  have hp : 0 < log t := by linarith
  have hs : ((lost t n).card:ℝ) ≤ (removed t n).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hf := (mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le (b+3))).trans hh
  rw [pow_add] at hf
  refine ⟨ha,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 16*(log t)^2)
  linarith only [hf,ha,mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ ((lost t n).card:ℝ)*(log t)^b*(log t)^2)]

#print axioms fiber_budget
#print axioms weak_bound
#print axioms exceptional_bound
#print axioms lost_bound
end
end Barycenter.ShiftMatrix.Dense
