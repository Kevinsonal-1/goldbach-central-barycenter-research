import CubeLift
import VariableScale
import PolyWindows
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


/-- A real, eighth-power, integer version of the short-interval input.
Here Y=J-H-1, T=4H, k=3. A possible real-character correction is included.
No analytic uniformity result is postulated as an axiom. -/
def ShortInput : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, 0<B ∧ ∀ᶠ X : ℕ in atTop, ∃ z : ℕ,
    16≤z ∧ (z:ℝ)≤(log X)^B ∧
    ∀ H J : ℕ, X ≤ (J-H-1)^2 → J-H-1 ≤ 16*X →
    4*H ≤ J-H-1 → (J-H-1)^3 ≤ (4*H)^4 →
    ∃ w : ℕ → ℝ, correction z w ∧
      integerCube (raw z w) J H ≤ (1/(log X)^r)^8 * integerCube (fun _ => 1) J H

lemma bridge (r : ℕ) {w : ℕ → ℝ}
    (h : integerCube (raw z w) J H ≤ (1/(log X)^r)^8 * integerCube (fun _ => 1) J H) :
    Uniform.small (liftAt (raw z w) J H) (1/(log X)^r) := by
  rw [Uniform.small,exact_lift]
  exact h.trans (mul_le_mul_of_nonneg_left (volume ..) (by positivity))

lemma length_check (ha : (16*X)^3 ≤ H^4) (hu : J-H-1 ≤ 16*X) :
    (J-H-1)^3 ≤ (4*H)^4 := by
  exact (Nat.pow_le_pow_left hu 3).trans (ha.trans (Nat.pow_le_pow_left (by omega) 4))

theorem specialize (u : ShortInput) : CorrectedWindows := by
  intro r
  obtain ⟨B,hB,hu⟩ := u r
  refine ⟨B,hB,?_⟩
  filter_upwards [hu,short_size 0,eventually_ge_atTop (128:ℕ)] with X hx ha ht
  obtain ⟨z,hz,hZ,hw⟩ := hx
  refine ⟨z,hz,hZ,?_⟩
  intro J h₁ h₂
  have h := ha (X/64) (by rw [pow_zero,mul_one];exact_mod_cast (show X≤128*(X/64) by omega))
  obtain ⟨w,hc,hs⟩ := hw (X/64) J (h.2.trans (Nat.pow_le_pow_left (by omega) 2))
    (by omega) (by omega) (length_check h.1 (by omega))
  exact ⟨w,hc,bridge r hs⟩

theorem dyadic (u : ShortInput) : DyadicUniformity := of_windows (specialize u)

theorem poly (u : ShortInput) : PolyWindows := by
  intro A r ha
  obtain ⟨B,hB,hu⟩ := u (r+1)
  refine ⟨B,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu,short_size A,extract A ha,exchange A r B hB,gain_poly B,
    hg.eventually_ge_atTop 1] with X hx hh he hv hd hl
  obtain ⟨z,hz,hZ,hw⟩ := hx
  obtain ⟨H,h₁,h₂,h₃,h₄⟩ := he
  change 1 ≤ log X at hl
  have hp : 0 < log X := by linarith
  have hgain := hd z hz hZ
  have ht : (X:ℝ) ≤ 128*H*(log X)^A := h₃.trans (by gcongr;norm_num)
  have hs := hh H ht
  refine ⟨H,z,1/(log X)^r,h₁,h₂,h₃,hz,hZ,by linarith,by positivity,
    le_of_eq (by field_simp),?_⟩
  intro J hJ hj
  obtain ⟨w,hc,hv'⟩ := hw H J (hs.2.trans (Nat.pow_le_pow_left (by omega) 2))
    (by omega) (by omega) (length_check hs.1 (by omega))
  exact hv z hz hZ H h₄ ht J (hs.2.trans (Nat.pow_le_pow_left (by omega) 2))
    (by omega) w hc (bridge (r+1) hv')

#print axioms specialize
#print axioms dyadic
#print axioms poly
end
end Barycenter.Transfer
