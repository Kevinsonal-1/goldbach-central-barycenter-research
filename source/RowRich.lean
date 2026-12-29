import RowDensity
import RowCauchy
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {y : ℕ}
def toll : ℝ := 64^4 * 4 * sieveLoss
lemma toll_pos : 0 < toll := by have := sieveLoss_pos;unfold toll;positivity

theorem ample_many : ∀ᶠ m : ℕ in atTop, Rich m → ∀ d : ℕ, 0 < d → d ≤ m →
    (m:ℝ) ≤ toll * d^2 * (ample m d).card := by
  filter_upwards [energy_bound] with m he hr d hd hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hd.trans_le hm
  have hi := inflation_pos m
  have hc := ample_cauchy hd hm
  have hf := pow_le_pow_left₀ (mul_nonneg hi.le hm'.le) hr 4
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (inflation m)^4 * (m:ℝ)^3)
  calc
    _ = (inflation m * m)^4 := by ring
    _ ≤ (64 * ((labels m).card:ℝ)*(log m)^2)^4 := hf
    _ = 64^4 * (((labels m).card:ℝ)^4 * (log m)^8) := by ring
    _ ≤ 64^4 * (4*d^2 * (ample m d).card * energy m * (log m)^8) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = 64^4 * 4*d^2 * (ample m d).card * (energy m*(log m)^8) := by ring
    _ ≤ 64^4 * 4*d^2 * (ample m d).card * (sieveLoss * (inflation m)^4 * (m:ℝ)^3) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by unfold toll; ring

lemma ample_point (hm : 0 < m) (hr : Rich m) (hy : y∈ample m d) :
    (inflation m)^2 * (m:ℝ) ≤ 24576 * count m y * (log m)^4 := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hi := inflation_pos m
  have hf := pow_le_pow_left₀ (mul_nonneg hi.le hm'.le) hr 2
  apply le_of_mul_le_mul_right _ hm'
  calc
    _ = (inflation m * m)^2 := by ring
    _ ≤ (64 * ((labels m).card:ℝ)*(log m)^2)^2 := hf
    _ = 64^2 * (log m)^4 * ((labels m).card:ℝ)^2 := by ring
    _ ≤ 64^2 * (log m)^4 * (6 * m * count m y) :=
      mul_le_mul_of_nonneg_left (ample_size hy) (by positivity)
    _ = _ := by ring

theorem ample_large : ∀ᶠ m : ℕ in atTop, Rich m → ∀ d y : ℕ, y∈ample m d →
    8 ≤ (work m y).card := by
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Twin.slow 5,hu.eventually_ge_atTop 196608,
      eventually_ge_atTop (1:ℕ)] with m hs ht hm hr d y hy
  change 196608 ≤ log m at ht
  have hv : 0 < log m := by linarith
  have hi : (m:ℝ) ≤ (inflation m)^2 * (m:ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (one_le_inflation m))
  have he := hs.trans (hi.trans (ample_point hm hr hy))
  change (log m)^5 ≤ 24576 * ((work m y).card:ℝ) * (log m)^4 at he
  rw [pow_succ'] at he
  have hh := le_of_mul_le_mul_right he (by positivity)
  have hx : (8:ℝ) ≤ (work m y).card := by linarith only [ht,hh]
  exact_mod_cast hx

#print axioms ample_many
#print axioms ample_point
#print axioms ample_large
end
end Barycenter.RowEight
