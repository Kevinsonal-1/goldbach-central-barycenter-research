import ShortScale
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


/-- Sufficient specialization of J. Teräväinen, arXiv:2610.03707v2, Thm 1.1.
Parameters k=3, ε=1/8. Y is the left endpoint J-H-1. T=4H.
This is a proposition parameter, not a proof of the cited theorem.
Only the size envelope for the possible exceptional character is needed. -/
def IntervalEstimate : Prop :=
  ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ N : ℕ,
    ∀ H J z : ℕ, N ≤ J-H-1 → 4*H ≤ J-H-1 → (J-H-1)^3 ≤ (4*H)^4 →
      2≤z → (z:ℝ) ≤ exp ((log (J-H-1:ℕ))^(1/10:ℝ)) →
      ∃ w : ℕ → ℝ, correction z w ∧
        integerCube (raw z w) J H ≤
        (C*((z:ℝ)^(-(1/32:ℝ)) + exp (-((log (J-H-1:ℕ))^c))))^8 *
          integerCube (fun _ => 1) J H

lemma vol_pos (J H : ℕ) : 0 ≤ integerCube (fun _ => 1) J H := by
  have h (i : ℤ) : 0 ≤ patch (fun _ => 1) J H i := by
    unfold patch
    split <;> norm_num
  unfold integerCube
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ =>
    sum_nonneg fun d _ => ?_
  unfold corners
  exact mul_nonneg (mul_nonneg (mul_nonneg (h _) (h _)) (mul_nonneg (h _) (h _)))
    (mul_nonneg (mul_nonneg (h _) (h _)) (mul_nonneg (h _) (h _)))

theorem from_estimate (u : IntervalEstimate) : ShortInput := by
  obtain ⟨c,C,hc,hC,N,hN⟩ := u
  intro r
  let B := (r+1)*32+1
  refine ⟨B,by unfold B;omega,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large_window N,cutoff r,exp_cost (by norm_num : (0:ℝ)<1/10) B,
    exp_cost hc (r+1),ht.eventually_ge_atTop (2*C)] with X hy hz hw hd hl
  change 2*C ≤ log X at hl
  have hp : 0 < log X := by linarith
  obtain ⟨z,h₁,h₂,h₃⟩ := hz
  refine ⟨z,h₁,h₂,?_⟩
  intro H J ha _ hb he
  obtain ⟨w,hcor,hs⟩ := hN H J z (hy _ ha) hb he (by omega) (h₂.trans (hw _ ha))
  refine ⟨w,hcor,hs.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ?_ 8) (vol_pos ..))⟩
  have h₄ : exp (-((log (J-H-1:ℕ))^c)) ≤ 1/(log X)^(r+1) := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (hd _ ha)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hC.le).trans ?_
  rw [pow_succ]
  field_simp
  linarith only [hl]

theorem dyadic_from_interval (u : IntervalEstimate) : DyadicUniformity :=
  dyadic (from_estimate u)

theorem poly_from_interval (u : IntervalEstimate) : PolyWindows :=
  poly (from_estimate u)

#print axioms from_estimate
#print axioms dyadic_from_interval
#print axioms poly_from_interval
end
end Barycenter.Transfer
