import PureCorrelation
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}

open AnalyticNumberTheory.DirichletLFunctions

def correction (z : ℕ) (w : ℕ → ℝ) :=
  w=0 ∨ ∃ (q : ℕ) (_ : NeZero q), 2≤q ∧ q≤z ∧
    ∃ (χ : DirichletCharacter ℂ q) (β : ℝ), IsReal χ ∧ χ ≠ 1 ∧
      DirichletCharacter.LFunction χ (β:ℂ) = 0 ∧
      ∀ n : ℕ, 0<n → |w n| ≤ gain z * (n:ℝ)^(β-1)

lemma gain_poly (B : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, 16≤z → (z:ℝ)≤(log X)^B →
    gain z ≤ log X := by
  filter_upwards [Barycenter.Triple.log_bound (gain 16 * Real.exp 1 * (B:ℝ)^2)]
    with X hb z hz he
  have hx : 1 < (z:ℝ) := by exact_mod_cast (show 1<z by omega)
  have hh := log_le_log (by positivity : 0 < (z:ℝ)) he
  rw [Real.log_pow] at hh
  refine (gain_mertens hz).trans ?_
  have ht : (log z)^2 ≤ ((B:ℝ)*log (log X))^2 :=
    pow_le_pow_left₀ (log_pos hx).le hh _
  have hr := mul_le_mul_of_nonneg_left ht (mul_nonneg (gain_pos 16).le (Real.exp_pos 1).le)
  exact hr.trans (le_trans (by ring_nf; exact le_rfl) hb)

lemma zero_point {c β : ℝ} {B : ℕ} (hc : 0<c) (hB : 0<B)
    (hx : 4≤X) (hn : X≤n^2) (hq : 2≤q) (hz : (q:ℝ)≤(log X)^B)
    (hb : β ≤ 1-c*(q:ℝ)^(-(1/(2*(B:ℝ))))) :
    (n:ℝ)^(β-1) ≤ exp (-(c/2)*Real.sqrt (log X)) := by
  let ε : ℝ := 1/(2*(B:ℝ))
  have hl : 0 < log X := log_pos (by exact_mod_cast (show 1<X by omega))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have h₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 < ε := by unfold ε;positivity
  have hu : (q:ℝ)^ε ≤ Real.sqrt (log X) := by
    refine (Real.rpow_le_rpow h₀.le hz hε.le).trans_eq ?_
    rw [←Real.rpow_natCast_mul hl.le,Real.sqrt_eq_rpow]
    congr 1
    unfold ε
    field_simp
  have hp : 0 < Real.sqrt (log X) := by positivity
  have hi : (Real.sqrt (log X))⁻¹ ≤ (q:ℝ)^(-ε) := by
    rw [Real.rpow_neg h₀.le]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hu
  have hh : log X ≤ 2 * log n := by
    have hw : (X:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast hn
    have hw' := log_le_log (Nat.cast_pos.mpr (by omega)) hw
    rwa [log_pow,Nat.cast_ofNat] at hw'
  change β ≤ 1-c*(q:ℝ)^(-ε) at hb
  have hg : β-1 ≤ -(c*(Real.sqrt (log X))⁻¹) := by
    linarith only [hb,mul_le_mul_of_nonneg_left hi hc.le]
  rw [Real.rpow_def_of_pos hn',Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hg (log_natCast_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,show -(c*(Real.sqrt (log X))⁻¹)*Real.sqrt (log X) = -c by field_simp,
    mul_assoc,←sq,Real.sq_sqrt hl.le]
  nlinarith

#print axioms zero_point
end
end Barycenter.Transfer
