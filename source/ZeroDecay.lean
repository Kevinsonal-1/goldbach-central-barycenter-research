import ZeroPoint
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}

open AnalyticNumberTheory.DirichletLFunctions

lemma attenuation {c : ℝ} (hc : 0<c) (r : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (log X)*exp (-(c/2)*Real.sqrt (log X))*(log X)^r ≤ 1 := by
  have h₁ := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ := Real.tendsto_sqrt_atTop.comp h₁
  have h₃ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((2*(r+1):ℕ):ℝ) (c/2) (by positivity)
  filter_upwards [(h₃.comp h₂).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with X hx
  change (Real.sqrt (log X))^((2*(r+1):ℕ):ℝ) * exp (-(c/2)*Real.sqrt (log X)) < 1 at hx
  rw [Real.rpow_natCast,pow_mul,Real.sq_sqrt (log_natCast_nonneg X),pow_succ] at hx
  linarith only [hx]

theorem zero_error (B r : ℕ) (hB : 0<B) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, 16≤z → (z:ℝ)≤(log X)^B →
    ∀ w : ℕ → ℝ, correction z w → ∀ n : ℕ, X≤n^2 →
      |w n| ≤ 1/(log X)^r := by
  obtain ⟨c,hc,hz⟩ := siegel_zero_bound (1/(2*(B:ℝ))) (by positivity)
  filter_upwards [eventually_ge_atTop (4:ℕ),gain_poly B,attenuation hc r]
    with X hx hg hd z hl hu w hw n hn
  have hp : 0 < log X := log_pos (by exact_mod_cast (show 1<X by omega))
  rcases hw with h|⟨q,hne,hq,hqz,χ,β,hχ,h',hb,hf⟩
  · rw [h,Pi.zero_apply,abs_zero]
    positivity
  have h₁ := hz hq hχ h' β hb
  have h₂ := zero_point hc hB hx hn hq ((Nat.cast_le.mpr hqz).trans hu) h₁
  refine (hf n (by nlinarith)).trans ?_
  refine (mul_le_mul (hg z hl hu) h₂ (by positivity) hp.le).trans ?_
  rwa [le_div_iff₀ (by positivity)]

#print axioms gain_poly
#print axioms zero_error
end
end Barycenter.Transfer
