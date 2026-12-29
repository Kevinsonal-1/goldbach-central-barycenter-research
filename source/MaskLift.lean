import MaskBridge
import ScaledLift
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

open Correlation

def LiftEstimate (Q : ℕ → Prop) (t : ℕ) : Prop :=
  ∀ v : ℕ, score Q t v ^ 2 ≤ 96*(t:ℝ)^5*((128*t+1:ℕ):ℝ)*
    Real.sqrt (Uniform.cube (scaledLift t v))

lemma lifted_data (ht : 1 ≤ t) (he : LiftEstimate Q t)
    (hs : Uniform.small (scaledLift t v) (1/(log t)^d)) :
    CubeData Q t v d := by
  refine ⟨128*t+1,Uniform.cube (scaledLift t v),by omega,?_,he v⟩
  unfold Uniform.small at hs
  rwa [ZMod.card] at hs

theorem rectangles_from_lift (hw : PolyWindows) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop, LiftEstimate Q t → Rectangles Q t a := by
  obtain ⟨b,hb,hh⟩ := scaledLift_windows hw (a+16) a
  filter_upwards [hh,cube_rectangles a b hb,eventually_ge_atTop (1:ℕ)]
    with t h hR ht Q he
  exact hR Q (fun v k hk => lifted_data ht he (h v k hk))

#print axioms lifted_data
#print axioms rectangles_from_lift
end
end Barycenter.ShiftMatrix
