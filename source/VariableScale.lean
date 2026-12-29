import CorrectedWindows
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


lemma short_size (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X:ℝ)≤128*H*(log X)^A →
    (16*X)^3 ≤ H^4 ∧ X ≤ H^2 := by
  filter_upwards [PairWindow.Mean.slow_growth (16^3*128^4) (A*4)
    (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with X hh hx H hv
  rw [rpow_one,pow_mul] at hh
  have he : (16*X)^3 ≤ H^4 := by
    have hy := pow_le_pow_left₀ (by positivity) hv 4
    have hs := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (H:ℝ)^4)
    suffices (16*(X:ℝ))^3 ≤ (H:ℝ)^4 by exact_mod_cast this
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<X)
    linarith only [hs,hy]
  refine ⟨he,?_⟩
  by_contra! hr
  have hu := Nat.pow_le_pow_left hr.le 2
  have hc := Nat.pow_le_pow_right hx (by decide : 2≤3)
  nlinarith [show 0<X^3 by positivity]

lemma extract (A : ℕ) (ha : 1≤A) :
    ∀ᶠ X : ℕ in atTop, ∃ H : ℕ,
      0 < H ∧ (H:ℝ)*(log X)^A ≤ X ∧ (X:ℝ) ≤ 2*H*(log X)^A ∧ 64*H ≤ X := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [PairWindow.Mean.slow_growth 2 A (by norm_num : (0:ℝ)<1),
    hg.eventually_ge_atTop 64] with X hh hl
  change 64 ≤ log X at hl
  rw [rpow_one] at hh
  let D := (log X)^A
  have hd : 64 ≤ D := by
    have hi := pow_le_pow_right₀ (by linarith : 1 ≤ log X) ha
    rw [pow_one] at hi
    exact hl.trans hi
  have hp : 0 < D := by linarith
  let H := ⌊(X:ℝ)/D⌋₊
  have h₀ : (H:ℝ) ≤ (X:ℝ)/D := Nat.floor_le (by positivity)
  have h₁ : (X:ℝ)/D < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ := (le_div_iff₀ hp).mp h₀
  have h₃ := (div_lt_iff₀ hp).mp h₁
  have h₄ : 2*D ≤ (X:ℝ) := hh
  have h₅ : (0:ℝ)<H := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hp.le]
  refine ⟨H,Nat.cast_pos.mp h₅,h₂,?_,?_⟩
  · change (X:ℝ) ≤ 2*H*D
    linarith
  · exact_mod_cast (show 64*(H:ℝ) ≤ X by linarith [mul_le_mul_of_nonneg_right hd h₅.le])

#print axioms short_size
#print axioms extract
end
end Barycenter.Transfer
