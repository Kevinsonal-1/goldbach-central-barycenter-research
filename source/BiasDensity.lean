import BiasCells

namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}


def coeff := 1024 * divisor 8
def upper := 9*(8*log 4)^2 + 1
def fraction := 1/(coeff*upper)
lemma coeff_pos : 0 < coeff := mul_pos (by norm_num) (divisor_pos _)
lemma upper_pos : 0 < upper := by unfold upper;positivity
lemma fraction_pos : 0 < fraction := div_pos one_pos (mul_pos coeff_pos upper_pos)

lemma cells_many : ∀ᶠ t : ℕ in atTop, (t:ℝ)^2 ≤ coeff*(cells t).card*(log t)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((subset_density (by norm_num : (0:ℝ)<8)).and source_lower)
  filter_upwards [eventually_ge_atTop (4*M+4)] with t ht
  have hm : M ≤ scale t := by unfold scale;omega
  have hz : 0 < scale t := by unfold scale;omega
  have hq : (t:ℝ) ≤ 4*scale t := by
    exact_mod_cast (show t ≤ 4*scale t by unfold scale;omega)
  obtain ⟨hd,hp⟩ := hM (scale t) hm
  have hc : ((source (scale t)).card:ℝ)^2 ≤ divisor 8 * (cells t).card := by
    rw [cells,card_image_of_injective _ join_inj]
    exact hd _ (Subset.refl _) hp
  have hl := log_le_log (by positivity) (show (scale t:ℝ) ≤ t from
    Nat.cast_le.mpr (by unfold scale;omega))
  have hk : (t:ℝ) ≤ 32*(source (scale t)).card * log t := by
    linarith only [hq,hp,mul_le_mul_of_nonneg_left hl
      (Nat.cast_nonneg (α:=ℝ) (source (scale t)).card)]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg t) hk 2).trans ?_
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (log t))]

lemma parent_ceiling (ht : 4 ≤ t) :
    (Triple.actual t).card*(log t)^2 ≤ upper*(t:ℝ)^2 := by
  have hh : Triple.actual t ⊆ Overlap.band (3*t) := by
    rintro ⟨n,p⟩ h
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₀
    obtain ⟨h₅,h₆⟩ := mem_product.mp h₃
    have hv : 8*t ≤ n ∧ n < 10*t := mem_Ico.mp h₅
    have hw : p < 10*t := mem_range.mp h₆
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,
      mem_range.mpr (by dsimp;omega)⟩,h₁,h₂,h₄⟩
  have hl := log_le_log (by positivity) (show (t:ℝ) ≤ ((3*t:ℕ):ℝ) from Nat.cast_le.mpr (by omega))
  refine le_trans (mul_le_mul (Nat.cast_le.mpr (card_le_card hh))
    (pow_le_pow_left₀ (log_natCast_nonneg _) hl 2) (by positivity) (by positivity)) ?_
  have hu := band_upper (X:=3*t) (by omega)
  push_cast at *
  unfold upper
  linarith only [hu,sq_nonneg (t:ℝ)]

theorem cells_fraction : ∀ᶠ t : ℕ in atTop,
    fraction * (Triple.actual t).card ≤ (cells t).card := by
  filter_upwards [cells_many,eventually_ge_atTop (4:ℕ)] with t h ht
  have hl := log_pos (show (1:ℝ)<t by exact_mod_cast (show 1<t by omega))
  rw [fraction,div_mul_eq_mul_div,one_mul,div_le_iff₀ (mul_pos coeff_pos upper_pos)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  linarith only [parent_ceiling ht,mul_le_mul_of_nonneg_left h upper_pos.le]

#print axioms cells_fraction
end
end Barycenter.Bias
