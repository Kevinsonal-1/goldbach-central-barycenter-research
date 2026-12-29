import BiasGap
namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}


def nTruth (t e : ℕ) (x : ℕ × ℕ) :=
  ((trueSet t (2*x.1+2*e) (4*x.2+2*e)).card:ℝ)
def primeTotal (t e : ℕ) := ∑ x∈Triple.actual t,nTruth t e x
def signedTotal (t e : ℕ) := ∑ x∈Triple.actual t,S t (2*x.1+2*e) (4*x.2+2*e)
def delta := amount/(2*coeff*(Sextet.major+40))

lemma positive : 0 < delta := by
  have h₁ := coeff_pos
  have h₂ := amount_pos
  have h₃ := Sextet.major_pos
  unfold delta
  positivity

lemma sum_identity (t e : ℕ) :
    2*primeTotal t e = Sextet.total t e 3 - signedTotal t e := by
  unfold primeTotal Sextet.total signedTotal
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold nTruth Sextet.choices
  rw [show 4*x.2+2*e+2*3-6=4*x.2+2*e by omega]
  exact Parity.identity t _ _

theorem lower : ∀ᶠ t : ℕ in atTop, ∀ e : ℕ, e ≤ 1 →
    amount*(t:ℝ)^3 ≤ 4*coeff*primeTotal t e*(log t)^6 := by
  filter_upwards [cells_many,eventually_ge_atTop (32768:ℕ)] with t hh ht e he
  have hs : ∑ _∈cells t, amount*t ≤ ∑ x∈cells t, 4*nTruth t e x*(log t)^4 :=
    sum_le_sum (fun x hx => (cell_data ht hx).2.2 e he)
  rw [sum_const,nsmul_eq_mul,←sum_mul,←mul_sum] at hs
  have hv : ∑ x∈cells t,nTruth t e x ≤ primeTotal t e :=
    sum_le_sum_of_subset_of_nonneg (fun x hx => (cell_data ht hx).1)
      (fun x _ _ => Nat.cast_nonneg _)
  have hc : ((cells t).card:ℝ)*(amount*t) ≤ 4*primeTotal t e*(log t)^4 :=
    hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
  have h₁ := amount_pos
  have h₂ := coeff_pos
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ amount*t by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ coeff*(log t)^2 by positivity)]

theorem aggregate : ∀ᶠ t : ℕ in atTop, ∀ e : ℕ, e ≤ 1 →
    signedTotal t e ≤ (1-delta)*Sextet.total t e 3 ∧
    amount*(t:ℝ)^3 ≤ 4*coeff*primeTotal t e*(log t)^6 := by
  filter_upwards [lower,Sextet.total_upper,eventually_ge_atTop (2:ℕ)] with t hl hu ht e he
  have hc := coeff_pos
  have ha := amount_pos
  have hm := Sextet.major_pos
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hd : delta * Sextet.total t e 3 ≤ 2*primeTotal t e := by
    unfold delta
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (log t)^6 by positivity)
    linarith only [mul_le_mul_of_nonneg_left (hu e 3 he) ha.le,
      mul_le_mul_of_nonneg_right (hl e he) (show 0 ≤ Sextet.major+40 by positivity)]
  exact ⟨by linarith only [hd,sum_identity t e],hl e he⟩

#print axioms positive
#print axioms aggregate
end
end Barycenter.Bias
