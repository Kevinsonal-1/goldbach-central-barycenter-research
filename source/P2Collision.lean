import P2Square
import AvoidAbundant

namespace Barycenter.P2
open Finset Real Filter Triple Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
variable {t n p e y m : ℕ}

open AvoidTwo
variable {q u d : ℕ} {S : Finset ℕ}

def modulus (m y : ℕ) := m*y*(2*m-y)*Nat.dist m y
def collisions (m y : ℕ) := (modulus m y).primeFactors

lemma modulus_pos (hy : 0<y) (hy' : y<2*m) (hne : y≠m) : 0 < modulus m y := by
  unfold modulus Nat.dist
  have hm : 0 < m := by omega
  have hh : 0 < m-y+(y-m) := by omega
  have h₀ : 0<2*m-y := by omega
  positivity

lemma collision_size (ht : 40 ≤ t) (hm : m ≤ 20*t) (hy : 0<y) (hy' : y<2*m) (hne : y≠m) :
    ((collisions m y).card:ℝ) ≤ 16*log t := by
  have hd := modulus_pos hy hy' hne
  have h₀ : 40*t ≤ t^2 := by nlinarith
  have he : modulus m y ≤ t^8 := by
    rw [show 8=2+2+2+2 from rfl]
    simp only [pow_add]
    unfold modulus Nat.dist
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  have hf : 2^(collisions m y).card ≤ t^8 := by
    refine le_trans ?_ ((Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd _)).trans he)
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hl := log_le_log (by positivity)
    (show (2:ℝ)^(collisions m y).card ≤ (t:ℝ)^8 by exact_mod_cast hf)
  rw [log_pow,log_pow,Nat.cast_ofNat] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] :
    (1:ℝ)/2 ≤ log 2) (Nat.cast_nonneg (α:=ℝ) (collisions m y).card)]

lemma collision_budget : ∀ᶠ t : ℕ in atTop,
    ∀ m y : ℕ, m ≤ 20*t → 0<y → y<2*m → y≠m →
    ∀ S : Finset ℕ, S.card^13 ≤ t → abundanceBudget t (S ∪ collisions m y) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [budget_automatic (2000000000000*17) (by norm_num) 5,
      hg.eventually_ge_atTop 1,eventually_ge_atTop (40:ℕ)] with t h hl ht m y hm hy hy' hne S hS
  change 1 ≤ log t at hl
  have hu : ((S ∪ collisions m y).card:ℝ) ≤ (S.card:ℝ)+(collisions m y).card :=
    by exact_mod_cast card_union_le _ _
  have hc := collision_size ht hm hy hy' hne
  have hd : ((S ∪ collisions m y).card:ℝ)+1 ≤ (S.card+1:ℝ)*(17*log t) := by
    linarith only [hu,hc,hl,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) S.card),
      Nat.cast_nonneg (α:=ℝ) S.card]
  have hs := h S hS
  unfold abundanceBudget budget
  refine le_trans (b:=(((S.card:ℝ)+1)*(256*(2000000000000*17*(log t)^5)))^12) ?_ hs
  apply pow_le_pow_left₀ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ (log t)^4 by positivity)]

#print axioms collision_budget
end
end Barycenter.P2
