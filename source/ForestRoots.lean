import ForestCover
import IntervalBridge
namespace Barycenter.Forest
open Finset Real Filter Shadow P2Rows Barycenter.Alignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {D : SetN} {t i j k r a b c d v : ℕ} {σ τ : Bits} {M : Mask}

def reliable (v c d : ℕ) : Paths := fun t i σ =>
  ∀ τ : Bits, binary τ → changes t c d σ τ →
    ∀ j, (Nat.dist i j:ℝ) ≤ (log t)^c → Routes.twoModes v c t j τ

lemma reliable_at (ht : 1≤t) (hl : 4≤log t) (hi : i∈block t)
    (hr : ∀ s≥t, Routes.fieldReady v s) (hs : binary σ)
    (hh : Shadow.clear (layers c (Routes.blocked v) (d+2)) t i σ) :
    reliable v c d t i σ := by
  intro τ hτ he j hj
  have hv : i∉layers c (Routes.blocked v) (d+2) t := by
    simpa only [branch,scale,pow_zero,one_mul] using hh 0
  have h₂ : Shadow.clear (layers c (Routes.blocked v) (d+1)) t j σ := relocate ht hl hj hh
  have h₃ := patches_safe ht hl hs he h₂
  obtain ⟨h₄,_⟩ := Routes.quiet_both ht hl hi (skip_extra (d:=d+1) hv) hj
  exact Routes.together hr hτ (Routes.zone_joint ht hl h₄ hτ h₃)

theorem either_mode (v c d a b r : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)*(log t)^r ≤ t ∧
      ∀ i∈block t, i∉E → covers (reliable v c d) a b t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Routes.field_event v)
  let D := layers c (Routes.blocked v) (d+2)
  have hd : Sparse 1 D := sparse_layers (Routes.sparse_blocked v) c _
  filter_upwards [sparse hd a b r,eventually_ge_atTop (N+1),log_event 4] with t he ht hl
  rw [pow_one] at he
  exact ⟨_,he,fun _ hi hv => apply_cover (by omega) hl hi hv
    (fun _ hs hh => reliable_at (by omega) hl hi (fun s hu => hN s (by omega)) hs hh)⟩

theorem all_prime (u : Spectrum.DyadicUniformity) (a b r : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)*(log t)^r ≤ t ∧
      ∀ i∈block t, i∉E → covers ExactFlow.unbroken a b t i := by
  filter_upwards [sparse (ExactFlow.sparse_holes' u) a b r,ExactFlow.final_event,
    eventually_ge_atTop (1:ℕ),log_event 4] with t he hr ht hl
  rw [pow_one] at he
  exact ⟨_,he,fun _ hi hv => apply_cover ht hl hi hv
    (fun _ hs hh => ExactFlow.on_path hr hi hs hh)⟩

theorem from_interval_estimate (u : Transfer.IntervalEstimate) (a b r : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)*(log t)^r ≤ t ∧
      ∀ i∈block t, i∉E → covers ExactFlow.unbroken a b t i :=
  all_prime (Transfer.dyadic_from_interval u) a b r

#print axioms either_mode
#print axioms all_prime
#print axioms from_interval_estimate
end
end Barycenter.Forest
