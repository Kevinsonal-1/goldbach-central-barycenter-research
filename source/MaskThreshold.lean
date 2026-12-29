import MaskKernel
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

/-- Scalar conversion from a normalized third Gowers moment.
    X may be any real number satisfying the two bounds. -/
lemma scalar_score {X δ : ℝ} (ht : 2 ≤ t) (hN : N ≤ 512*t)
    (hd : 0 ≤ δ) (hδ : δ*(log t)^d ≤ 3000)
    (hc : X ≤ δ^8 * (N:ℝ)^4)
    (hs : score Q t v ^ 2 ≤ 96*(t:ℝ)^5*N*Real.sqrt X) :
    score Q t v ≤ (t:ℝ)^2 * (scaleD t d)^2 := by
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hr : Real.sqrt X ≤ δ^4 * (N:ℝ)^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,hc.trans_eq (by ring)⟩
  have hD : δ ≤ 3000/(log t)^d := (le_div_iff₀ (by positivity)).mpr hδ
  have hn : (N:ℝ) ≤ 512*t := by exact_mod_cast hN
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := hs
    _ ≤ 96*(t:ℝ)^5*N*(δ^4*N^2) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 96*(t:ℝ)^5*((N:ℝ)^3*δ^4) := by ring
    _ ≤ 96*(t:ℝ)^5*((512*(t:ℝ))^3*(3000/(log t)^d)^4) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hn 3)
          (pow_le_pow_left₀ hd hD 4) (by positivity) (by positivity)) (by positivity)
    _ = (96*512^3*3000^4:ℝ) * ((t:ℝ)^8/(log t)^(d*4)) := by rw [pow_mul];ring
    _ ≤ (1024000:ℝ)^4 * ((t:ℝ)^8/(log t)^(d*4)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by unfold scaleD;rw [pow_mul];ring

lemma small_score {X δ : ℝ} (ht : 2 ≤ t) (hN : N ≤ 512*t)
    (hd : 0 ≤ δ) (hδ : δ*(log t)^d ≤ 1)
    (hc : X ≤ δ^8 * (N:ℝ)^4)
    (hs : score Q t v ^ 2 ≤ 96*(t:ℝ)^5*N*Real.sqrt X) :
    score Q t v ≤ (t:ℝ)^2 * (scaleD t d)^2 :=
  scalar_score ht hN hd (hδ.trans (by norm_num)) hc hs

lemma lower_tolerance (h : Large t) (hab : a ≤ b) :
    toler t b ≤ toler t a := by
  have hl : 1 ≤ log t := by linarith only [h.h₁]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hl (by omega : a+12 ≤ b+12))

lemma residual_price (h : Large t) (had : a+16 ≤ d) :
    hitPrice t d ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith only [h.h₁]
  have hc : (6400:ℝ)*1024000 ≤ log t := by linarith only [h.h₁]
  have hd := pow_le_pow_right₀ hv (by omega : a+12+1+3 ≤ d)
  refine le_trans (le_of_eq ?_) (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold hitPrice scaleD
  ring

#print axioms scalar_score
#print axioms small_score
#print axioms lower_tolerance
#print axioms residual_price
end
end Barycenter.ShiftMatrix
