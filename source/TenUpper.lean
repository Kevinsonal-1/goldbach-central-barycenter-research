import TenSupply
import RowCount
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

open Diagonal (meanError)
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.vonMangoldt

def primary (n : ℕ) := goldbachBinarySingularSeries n

def overfull (N : ℕ) :=
  (Ioc N (N+N)).filter fun n =>
    (N:ℝ) < |Diagonal.weight N n - primary n*(N+N+1-n:ℕ)|

lemma overfull_bound (A : ℕ) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ((overfull N).card:ℝ)*(log N)^A ≤ C*N := by
  have mean : meanError goldbachBinarySingularSeries =O[atTop]
      (fun N : ℕ => (N:ℝ)^2/(log N)^A) := Window.goldbachBinaryWeighted_mean_isBigO A
  obtain ⟨C,_,hC⟩ := mean.exists_pos
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_ge_atTop (2:ℕ)] with N h hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1<N by omega))
  have hh : ((overfull N).card:ℝ)*(N:ℝ) ≤ meanError goldbachBinarySingularSeries N := by
    rw [←nsmul_eq_mul,←sum_const]
    exact (sum_le_sum (fun n hn => (mem_filter.mp hn).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg (show overfull N ⊆ Ioc N (N+N) from filter_subset _ _)
        (fun _ _ _ => abs_nonneg _))
  rw [Real.norm_of_nonneg (by unfold meanError;positivity),Real.norm_of_nonneg (by positivity)] at h
  have h' := hh.trans h
  rw [←mul_div_assoc C,le_div_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_right _ hn
  linarith only [h']

/-- The binary weighted count at 7t contains every label in the central half. -/
lemma whole_row (ht : 32 ≤ t) (hn : strip t n) (ho : n∉overfull (7*t)) :
    ((RowEight.labels n).card:ℝ)*(log t)^2 ≤ 14 * primary n * t := by
  obtain ⟨ha,hb,he⟩ := hn
  have hp : 1 ≤ primary n := one_le_goldbachBinarySingularSeries_of_even he (by omega)
  have hs : RowEight.labels n ⊆ Icc (n-7*t) (7*t) := by
    intro p hx
    obtain ⟨_,h₁,h₂⟩ := RowEight.in_labels.mp hx
    exact mem_Icc.mpr (by omega)
  have hw : ((RowEight.labels n).card:ℝ)*(log t)^2 ≤ Diagonal.weight (7*t) n := by
    rw [Diagonal.weight_interval (by omega),←nsmul_eq_mul,←sum_const]
    refine (sum_le_sum (g:=fun p => Λ p * Λ (n-p)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    intro p hq
    obtain ⟨⟨_,hpr,hqr⟩,h₁,h₂⟩ := RowEight.in_labels.mp hq
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr,
      ArithmeticFunction.vonMangoldt_apply_prime hqr,sq]
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
    exact mul_le_mul (log_le_log ht' (Nat.cast_le.mpr (by omega)))
      (log_le_log ht' (Nat.cast_le.mpr (by omega)))
      (log_natCast_nonneg _) (log_natCast_nonneg _)
  have h₀ : |Diagonal.weight (7*t) n - primary n*(7*t+7*t+1-n:ℕ)| ≤ ((7*t:ℕ):ℝ) :=
    le_of_not_gt (fun h => ho (mem_filter.mpr ⟨mem_Ioc.mpr (by omega),h⟩))
  have h₁ : ((7*t+7*t+1-n:ℕ):ℝ) ≤ 7*t := by
    exact_mod_cast (show 7*t+7*t+1-n ≤ 7*t by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₀
  linarith only [hw,(abs_le.mp h₀).2,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hp),
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) t)]

def ratioExceptions (t : ℕ) := extraRows t ∪ overfull (7*t)

theorem ratio_bound (A : ℕ) : ∀ᶠ t : ℕ in atTop, Rectangles Nat.Prime t (A+5) →
    ((ratioExceptions t).card:ℝ)*(log t)^A ≤ t := by
  obtain ⟨C,hC⟩ := overfull_bound (A+1)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hC
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [extra_bound (A+1),eventually_ge_atTop (k+2),
    hg.eventually_ge_atTop (7*C+1)] with t hb ht hl h
  have hh := hk (7*t) (by omega)
  have hc := log_le_log (by exact_mod_cast (show 0<t by omega) : 0 < (t:ℝ))
    (by exact_mod_cast (show t ≤ 7*t by omega) : (t:ℝ) ≤ ((7*t:ℕ):ℝ))
  have hs := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg t) hc (A+1))
    (Nat.cast_nonneg _)).trans hh
  have ha : ((ratioExceptions t).card:ℝ) ≤ ((extraRows t).card:ℝ)+(overfull (7*t)).card :=
    by exact_mod_cast (card_union_le _ _)
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  change 7*C+1 ≤ log t at hl
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,←pow_succ]
  rw [Nat.cast_mul,Nat.cast_ofNat] at hs
  linarith only [hb h,hs,mul_le_mul_of_nonneg_right ha (pow_nonneg hp.le (A+1)),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg t)]

#print axioms overfull_bound
#print axioms whole_row
#print axioms ratio_bound
end
end Barycenter.ShiftMatrix
