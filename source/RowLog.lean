import AnalyticNumberTheory.PrimeDistribution.Chebyshev
import RowClip
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open AnalyticNumberTheory.PrimeDistribution

def sievers (z : ℕ) := z.primesLE \ (17:ℕ).primesLE
lemma sievers_valid (z : ℕ) : valid (sievers z) := by
  intro p hp
  obtain ⟨hp,ha⟩ := mem_sdiff.mp hp
  have hh := (Nat.mem_primesLE.mp hp).2
  exact ⟨hh,Nat.lt_of_not_ge (fun h => ha (Nat.mem_primesLE.mpr ⟨h,hh⟩))⟩

lemma small_expense : ∀ᶠ z : ℕ in atTop, 16*meanLog (sievers z) ≤ log ((z^72:ℕ):ℝ) := by
  have hu := mertens_first_theorem_tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu.eventually_lt_const (show (1:ℝ)<2 by norm_num),eventually_ge_atTop (2:ℕ)]
    with z h hz
  change (∑ p∈Nat.primesLE ⌊(z:ℝ)⌋₊,log p / p)/ log z < 2 at h
  rw [Nat.floor_natCast,div_lt_iff₀ (log_pos (by exact_mod_cast (show 1<z by omega) : (1:ℝ)<z))] at h
  have hs : meanLog (sievers z) ≤ ∑ p∈Nat.primesLE z,log p / p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
      div_nonneg (log_natCast_nonneg _) (by positivity)
  rw [Nat.cast_pow,log_pow]
  push_cast
  linarith [log_natCast_nonneg z]

def loss (m : ℕ) := ∑ p∈m.primeFactors,(p:ℝ)⁻¹
def inflation (m : ℕ) := exp (loss m)
lemma inflation_pos (m : ℕ) : 0 < inflation m := exp_pos _
lemma one_le_inflation (m : ℕ) : 1 ≤ inflation m :=
  one_le_exp_iff.mpr (sum_nonneg (fun _ _ => by positivity))

lemma single_log (m p : ℕ) :
    8*(p:ℝ)⁻¹ - 64*((p:ℝ)^2)⁻¹ - (if p∣m then 4*(p:ℝ)⁻¹ else 0)
      ≤ log (1+cost m p/(p:ℝ)) := by
  let a := cost m p/(p:ℝ)
  have h₀ : 0 ≤ a := div_nonneg (cost_bounds m p).1.le (by positivity)
  have ht : 0 < 1+a := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ht)
  refine le_trans (b:=a-a^2) ?_ ?_
  · unfold a cost width
    split <;> simp only [div_eq_mul_inv,←inv_pow] <;> nlinarith [sq_nonneg (p:ℝ)⁻¹]
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ ht]
  nlinarith [show 0 ≤ a^3 by positivity]

def tailSum := ∑' p : ℕ, ((p:ℝ)^2)⁻¹
def startCost := ∑ p∈(17:ℕ).primesLE, (p:ℝ)⁻¹
def logLoss := 8*(startCost + 2*mertensOneBound - meisselMertensConstant) + 64*tailSum

lemma whole_log (hm : 0 < m) (hz : 17 ≤ z) (hl : 1 ≤ log z) :
    8*log (log z) - logLoss - 4*loss m ≤ log (whole m (sievers z)) := by
  have hs := Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)
  have hh : ∑ p∈sievers z,((p:ℝ)^2)⁻¹ ≤ tailSum :=
    hs.sum_le_tsum (sievers z) (fun i _ => by positivity)
  have ht := (abs_le.mp (abs_mertens_two_sub_le (by exact_mod_cast (show 2 ≤ z by omega) :
      (2:ℝ) ≤ z))).1
  rw [Nat.floor_natCast] at ht
  have hk := div_le_self (by have := mertensOneBound_pos; positivity : 0 ≤ 2*mertensOneBound) hl
  have hi : ∑ p∈sievers z,(p:ℝ)⁻¹ = (∑ p∈z.primesLE,(p:ℝ)⁻¹) - startCost :=
    sum_sdiff_eq_sub (Nat.primesLE_mono hz)
  have he := sum_le_sum (s:=sievers z) (fun p _ => single_log m p)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hi,←sum_filter,←mul_sum] at he
  have hsub : (sievers z).filter (fun p => p∣m) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(sievers_valid z p hp).1,hd,hm.ne'⟩
  have hsum : ∑ p∈(sievers z).filter (fun p => p∣m),(p:ℝ)⁻¹ ≤ loss m :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [whole_product,log_prod (fun p _ => by have := (cost_bounds m p).1; positivity)]
  unfold logLoss
  linarith only [he,hh,ht,hk,hsum]

theorem gain_bound : ∀ᶠ z : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (log z)^8 ≤ exp logLoss * (inflation m)^4 * (2*gain m (sievers z) (z^72)) := by
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small_expense,hu.eventually_ge_atTop 1,eventually_ge_atTop (17:ℕ)]
    with z h hl hz
  intro m hm
  change 1 ≤ log z at hl
  have hp : 0 < log z := by linarith
  have he : 8*log (log z) ≤ logLoss + 4*loss m + log (whole m (sievers z)) :=
    by linarith only [whole_log hm hz hl]
  have hh := Real.exp_le_exp.mpr he
  rw [exp_add,exp_add,exp_log (whole_pos _ _),← show ((8:ℕ):ℝ)=8 by norm_num,
      exp_nat_mul,exp_log hp,← show ((4:ℕ):ℝ)=4 by norm_num,exp_nat_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (clip_gain m (sievers_valid z) (one_lt_pow₀ (by omega) (by decide : 72 ≠ 0)) h) (by positivity))

#print axioms gain_bound

end
end Barycenter.RowEight
