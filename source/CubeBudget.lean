import WindowSupport
import ZeroDecay
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


lemma cost {N : ℝ} (hl : 1000000 ≤ L) (r : ℕ) :
    (1/L^(r+1))^8*N^4 + N^3*(8*(3*L)^7*(2*N/L^(8*r+10))) ≤
    (1/L^r)^8*N^4 := by
  have hp : 0 < L := by linarith
  have he : 1 + 34992*L^5 ≤ L^8 := by
    have hn : 1 ≤ L^5 := one_le_pow₀ (by linarith)
    have ht := mul_le_mul_of_nonneg_right
      (show 34993 ≤ L^3 from (show (34993:ℝ) ≤ 1000000^3 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hl 3)) (by positivity : 0 ≤ L^5)
    linarith only [ht,hn]
  rw [pow_add L (8*r),mul_comm 8 r,pow_mul,pow_succ L r]
  calc
    _ = (1 + 34992*L^5)*((1/L^r)^8*N^4/L^8) := by field_simp;ring
    _ ≤ L^8*((1/L^r)^8*N^4/L^8) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by field_simp

lemma power_budget (r A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X:ℝ) ≤ 128*H*(log X)^A →
    24*Real.sqrt X*log X ≤ (Fintype.card (Spectrum.Cycle H):ℝ)/(log X)^r := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [power_event (r+A),hg.eventually_ge_atTop 1] with X hh hl H hH
  change 1 ≤ log X at hl
  have hp : 0 < log X := by linarith
  have he : 64*((X/64:ℕ):ℝ) ≤ X := by exact_mod_cast (show 64*(X/64)≤X by omega)
  rw [le_div_iff₀ (by positivity),ZMod.card]
  have ht : 2*(24*Real.sqrt X*log X) ≤ 128*Real.sqrt X*(log X)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (show 48*log X ≤ 128*(log X)^2 by nlinarith)
      (Real.sqrt_nonneg (X:ℝ))]
  have hv := mul_le_mul ht (show (log X)^(r+A) ≤ ((log X)^(r+A))^2 by
    nlinarith [one_le_pow₀ (n:=r+A) hl]) (by positivity) (by positivity)
  have hs := hv.trans hh
  rw [pow_add] at hs
  refine le_trans (b:=(H:ℝ)) ?_ (by exact_mod_cast (show H≤16*H+1 by omega))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (log X)^A)
  linarith only [hs,he,hH]

lemma level_budget (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, (z:ℝ)≤(log X)^B → z^82 ≤ X/64 := by
  filter_upwards [PairWindow.Mean.slow_growth 128 (B*82) (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (128:ℕ)] with X hh hx z hz
  rw [Real.rpow_one,pow_mul] at hh
  have hs := pow_le_pow_left₀ (by positivity) hz 82
  have hX : (X:ℝ) ≤ 128*((X/64:ℕ):ℝ) := by exact_mod_cast (show X≤128*(X/64) by omega)
  exact_mod_cast (show (z:ℝ)^82 ≤ ((X/64:ℕ):ℝ) by linarith only [hh,hs,hX])

#print axioms cost
#print axioms power_budget
#print axioms level_budget
end
end Barycenter.Transfer
