import CubeBudget
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


/-- Local arithmetic input with a possible real zero. The exponent B, then z,
are chosen before the center J. This is an explicit hypothesis, not an axiom. -/
def CorrectedWindows : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, 0<B ∧ ∀ᶠ X : ℕ in atTop, ∃ z : ℕ,
    16 ≤ z ∧ (z:ℝ) ≤ (log X)^B ∧
    ∀ J : ℕ, 2*X ≤ 4*(J-X/64-1) → J ≤ 4*(2*X) →
      ∃ w : ℕ → ℝ, correction z w ∧
      Uniform.small (liftAt (raw z w) J (X/64)) (1/(log X)^r)

theorem exchange (A r B : ℕ) (hB : 0<B) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, 16≤z → (z:ℝ)≤(log X)^B →
    ∀ H : ℕ, 64*H≤X → (X:ℝ) ≤ 128*H*(log X)^A →
    ∀ J : ℕ, X≤(J-H)^2 → J≤17*X →
    ∀ w : ℕ → ℝ, correction z w →
    Uniform.small (liftAt (raw z w) J H) (1/(log X)^(r+1)) →
    Uniform.small (cooked z J H) (1/(log X)^r) := by
  let a := 8*r+10
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [power_budget a A,zero_error B a hB,gain_poly B,
    hg.eventually_ge_atTop 1000000,eventually_ge_atTop (32:ℕ)] with
    X ha hc hd hl ht z hz hZ H hu hv J h₁ h₂ w hc' hs
  change 1000000 ≤ log X at hl
  have hp : 0 < log X := by linarith
  have hgain := hd z hz hZ
  have hle : 1/(log X)^a ≤ log X := by
    have he : 1 ≤ (log X)^a := one_le_pow₀ (by linarith)
    exact (div_le_self (by norm_num : (0:ℝ)≤1) he).trans (by linarith)
  obtain ⟨hf,hg',hd'⟩ := local_bounds ht hu h₂ h₁ hgain (hc z hz hZ w hc') (by positivity) hle
  let N : ℝ := Fintype.card (Spectrum.Cycle H)
  have hdv : deviation (cooked z J H) (liftAt (raw z w) J H) ≤
      2*N/(log X)^a := by
    refine hd'.trans ((add_le_add (ha H hv) le_rfl).trans ?_)
    change N/(log X)^a + N*(1/(log X)^a) ≤ _
    exact le_of_eq (by ring)
  unfold Uniform.small at hs ⊢
  refine (cube_dev hf hg').trans ((add_le_add hs ?_).trans (cost hl r))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdv (by positivity)) (by positivity)

theorem of_windows (u : CorrectedWindows) : DyadicUniformity := by
  intro r
  obtain ⟨B,hB,hu⟩ := u (r+1)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu,exchange 0 r B hB,level_budget B,gain_poly B,
    hg.eventually_ge_atTop 1,eventually_ge_atTop (128:ℕ)] with X hx ha hb hd hl ht
  obtain ⟨z,hz,hZ,hw⟩ := hx
  change 1 ≤ log X at hl
  have hp : 0 < log X := by linarith
  have hgain := hd z hz hZ
  refine ⟨z,1/(log X)^r,by omega,hb z hZ,by linarith,by positivity,
    le_of_eq (by field_simp),?_⟩
  intro J h₁ h₂
  obtain ⟨w,hc',hs⟩ := hw J h₁ h₂
  refine ha z hz hZ _ (by omega) ?_ J ?_ (by omega) w hc' hs
  · rw [pow_zero,mul_one]
    exact_mod_cast (show X≤128*(X/64) by omega)
  · have h : X ≤ 2*(J-X/64) := by omega
    nlinarith [show 2 ≤ J-X/64 by omega]

#print axioms exchange
#print axioms of_windows
end
end Barycenter.Transfer
