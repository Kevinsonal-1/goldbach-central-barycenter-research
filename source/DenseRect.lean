import DenseCube

namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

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

#print axioms small_score
end
end Barycenter.ShiftMatrix.Dense



namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

def Rectangles (Q : ℕ → ℕ → Prop) (t a : ℕ) : Prop :=
  ∀ M ⊆ rows t, ∀ P ⊆ columns t, ∀ e : ℕ, e ≤ 1 → ∀ j : ℕ, j ≤ 6 →
    Board t (11*t) (cells Q M P e j) →
    (t:ℝ)^2 ≤ ((cells Q M P e j).card:ℝ)*(log t)^a →
    weight (cells Q M P e j)*t ≤
      2000000000*(log t)^4*picked (cells Q M P e j) t (11*t)

/-- Large sieve parameter b and small density exponent a can be chosen independently. -/
lemma wide_rectangles (a b : ℕ) (hab : a ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → ℕ → Prop,
    (∀ v k : ℕ, Level (8192*t) v k (8*b+400) →
      score Q t v ≤ (t:ℝ)^2 * (scaleD t (a+16))^2) →
    Rectangles Q t a := by
  filter_upwards [wide_sharp b,eventually_ge_atTop (20:ℕ)]
    with t hh ht Q h M hM P hP e he j hj hb hf
  obtain ⟨z,v,k,hv,hlog,hs⟩ := hh
  exact bridge_total hab ht hlog hs hb (shift_cost hs.hz.1 hM hP he hj (h v k hv) z) hf

def CubeData (Q : ℕ → ℕ → Prop) (t v d : ℕ) : Prop :=
    ∃ (N : ℕ) (X : ℝ), N ≤ 512*t ∧ X ≤ (1/(log t)^d)^8*(N:ℝ)^4 ∧
      score Q t v ^ 2 ≤ 96*(t:ℝ)^5*N*Real.sqrt X

theorem cube_rectangles (a b : ℕ) (hab : a ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → ℕ → Prop,
    (∀ v k : ℕ, Level (8192*t) v k (8*b+400) → CubeData Q t v (a+16)) →
    Rectangles Q t a := by
  filter_upwards [wide_rectangles a b hab,eventually_ge_atTop (2:ℕ)] with t h ht Q hQ
  refine h Q ?_
  intro v k hk
  obtain ⟨N,X,hN,hX,hS⟩ := hQ v k hk
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  exact small_score ht hN (by positivity : 0 ≤ 1/(log t)^(a+16))
    (div_mul_cancel₀ _ (by positivity)).le hX hS

#print axioms wide_rectangles
#print axioms cube_rectangles
end
end Barycenter.ShiftMatrix.Dense


namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open Correlation

def LiftEstimate (Q : ℕ → ℕ → Prop) (t : ℕ) : Prop :=
  ∀ v : ℕ, score Q t v ^ 2 ≤ 96*(t:ℝ)^5*((128*t+1:ℕ):ℝ)*
    Real.sqrt (Uniform.cube (scaledLift t v))

lemma lifted_data (ht : 1 ≤ t) (he : LiftEstimate Q t)
    (hs : Uniform.small (scaledLift t v) (1/(log t)^d)) :
    CubeData Q t v d := by
  refine ⟨128*t+1,Uniform.cube (scaledLift t v),by omega,?_,he v⟩
  unfold Uniform.small at hs
  rwa [ZMod.card] at hs

theorem rectangles_from_lift (hw : PolyWindows) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → ℕ → Prop, LiftEstimate Q t → Rectangles Q t a := by
  obtain ⟨b,hb,hh⟩ := scaledLift_windows hw (a+16) a
  filter_upwards [hh,cube_rectangles a b hb,eventually_ge_atTop (1:ℕ)]
    with t h hR ht Q he
  exact hR Q (fun v k hk => lifted_data ht he (h v k hk))

#print axioms lifted_data
#print axioms rectangles_from_lift
end
end Barycenter.ShiftMatrix.Dense



namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open Correlation

theorem lift_estimate (Q : ℕ → ℕ → Prop) (ht : 1 ≤ t) : LiftEstimate Q t := by
  intro v
  apply cube_score (N:=128*t+1) (f:=scaledLift t v) Q ht (by omega)
  exact fun _ _ hn => scaledLift_at (by omega) hn

/-- One uniformity assumption gives the masked rectangle estimate for every support predicate. -/
theorem windows_rectangles (hw : PolyWindows) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → ℕ → Prop, Rectangles Q t a := by
  filter_upwards [rectangles_from_lift hw a,eventually_ge_atTop (1:ℕ)] with t h ht Q
  exact h Q (lift_estimate Q ht)


theorem dense_rectangles (hs : Transfer.IntervalEstimate) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → ℕ → Prop, Rectangles Q t a :=
  windows_rectangles (Transfer.poly_from_interval hs) a
#print axioms windows_rectangles
#print axioms dense_rectangles
end
end Barycenter.ShiftMatrix.Dense
