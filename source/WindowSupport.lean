import CubeStability
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


def root (H J : ℕ) (x : Cycle H) := J-H+(x+(H:Cycle H)).val

lemma root_injective (H J : ℕ) : Function.Injective (root H J) := by
  intro x y h
  unfold root at h
  exact add_right_cancel (ZMod.val_injective _ (Nat.add_left_cancel h))

lemma root_bounds (hx : 32 ≤ X) (hw : 64*H ≤ X) (hj : J ≤ 17*X)
    (hl : X ≤ (J-H)^2) (x : Cycle H) :
    X ≤ (root H J x)^2 ∧ root H J x < 20*X := by
  have hv := (x+(H:Cycle H)).val_lt
  refine ⟨hl.trans (Nat.pow_le_pow_left (by unfold root;omega) _),?_⟩
  unfold root
  omega

lemma root_sum (hx : 32 ≤ X) (hw : 64*H ≤ X) (hj : J ≤ 17*X)
    (hl : X ≤ (J-H)^2) :
    ∑ x : Cycle H,powers (root H J x) ≤ 24*Real.sqrt X*log X := by
  have hs : (univ.image (root H J)) ⊆ Icc 0 (20*X) := by
    intro n hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨by omega,(root_bounds hx hw hj hl x).2.le⟩
  rw [←sum_image (f:=powers) (root_injective H J).injOn]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => power_pos _)).trans ?_
  have hu := PairWindow.Mean.nonprime_weight (by omega : 1 ≤ 20*X)
  push_cast at hu
  have h₁ : Real.sqrt (20*(X:ℝ)) ≤ 6*Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff];norm_num : Real.sqrt 20 ≤ 6) (Real.sqrt_nonneg _)
  have h₂ : log (20*(X:ℝ)) ≤ 2*log X := by
    rw [two_mul,←Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show 20*X ≤ X*X by nlinarith))
  have h₃ := log_natCast_nonneg X
  exact hu.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (by
    linarith only [mul_le_mul_of_nonneg_right h₁ h₃]))

def raw (z : ℕ) (w : ℕ → ℝ) := fun n => mob z n + w n
def cooked (z J H : ℕ) := liftAt theta J H - liftAt (rough z) J H

lemma local_bounds {w : ℕ → ℝ} (hx : 32 ≤ X) (hw : 64*H ≤ X) (hj : J ≤ 17*X)
    (hl : X ≤ (J-H)^2) (hg : gain z ≤ log X)
    (he : ∀ n : ℕ, X≤n^2 → |w n| ≤ δ) (hd : 0 ≤ δ) (hu : δ ≤ log X) :
    Uniform.cap (cooked z J H) (3*log X) ∧
    Uniform.cap (liftAt (raw z w) J H) (3*log X) ∧
    deviation (cooked z J H) (liftAt (raw z w) J H) ≤
      24*Real.sqrt X*log X + (Fintype.card (Cycle H):ℝ)*δ := by
  have hL := log_natCast_nonneg X
  have hb (x : Cycle H) :
      |cooked z J H x| ≤ 3*log X ∧ |liftAt (raw z w) J H x| ≤ 3*log X ∧
      |cooked z J H x - liftAt (raw z w) J H x| ≤ powers (root H J x)+δ := by
    obtain ⟨h₀,h₁⟩ := root_bounds hx hw hj hl x
    have hsize : (root H J x:ℝ) ≤ (X:ℝ)*X := by exact_mod_cast (show root H J x ≤ X*X by nlinarith)
    have hlm : Λ (root H J x) ≤ 2*log X := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      rw [two_mul,←Real.log_mul (by positivity) (by positivity)]
      exact log_le_log (Nat.cast_pos.mpr (by nlinarith)) hsize
    have hτ : theta (root H J x) ≤ 2*log X := by
      apply theta_le (by positivity)
      rw [two_mul,exp_add,exp_log (by positivity)]
      exact_mod_cast hsize
    have hrs := rough_bounds z (root H J x)
    have hmc : |mob z (root H J x)| ≤ 2*log X := by
      rw [mob,abs_le]
      constructor <;> linarith [show 0 ≤ Λ (root H J x) by positivity]
    have htc : |(theta-rough z) (root H J x)| ≤ 2*log X := by
      rw [Pi.sub_apply,abs_le]
      constructor <;> linarith [theta_nonneg (root H J x)]
    have hcor := he _ h₀
    unfold cooked
    simp only [Pi.sub_apply,liftAt]
    by_cases h : (x+(H:Cycle H)).val < 4*H
    · simp only [h,ite_true]
      change |(theta-rough z) (root H J x)| ≤ _ ∧ |mob z (root H J x)+w (root H J x)| ≤ _ ∧
        |(theta-rough z) (root H J x) - (mob z (root H J x)+w (root H J x))| ≤ _
      refine ⟨htc.trans (by linarith),
        (abs_add_le ..).trans (by linarith only [hmc,hcor,hu]),?_⟩
      rw [abs_sub_comm,show mob z (root H J x)+w (root H J x)-(theta-rough z) (root H J x)=
        powers (root H J x)+w (root H J x) by rw [←remove_power z];ring]
      exact (abs_add_le ..).trans (add_le_add (abs_le.mpr ⟨by linarith [power_pos (root H J x)],le_rfl⟩) hcor)
    simp only [h,ite_false,sub_zero,abs_zero]
    exact ⟨by positivity,by positivity,add_nonneg (power_pos _) hd⟩
  refine ⟨fun x => (hb x).1,fun x => (hb x).2.1,?_⟩
  refine (sum_le_sum (s:=univ) (fun x _ => (hb x).2.2)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact add_le_add_left (root_sum hx hw hj hl) _

#print axioms local_bounds
end
end Barycenter.Transfer
