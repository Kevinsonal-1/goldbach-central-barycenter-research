import RowLocal
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable [Fact p.Prime]

lemma center_square (hp : 18 ≤ p) (m : ℕ) :
    ∑ x : Vec p,(∑ i : Label,center m i x)^2 =
      (4:ℝ) * ((p:ℝ)^3 * (width m p/(p:ℝ)-(width m p/(p:ℝ))^2)) := by
  have h (i : Label) (_ : i∈univ) :
      ∑ j : Label,∑ x : Vec p, center m i x*center m j x =
      (p:ℝ)^3 * (width m p/(p:ℝ)-(width m p/(p:ℝ))^2) := by
    rw [sum_eq_single i]
    · exact center_diag hp i m
    · intro j _ hj
      exact center_off hp hj.symm m
    simp
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_univ,label_card]
  norm_num [sq]

def sampler (m : ℕ) : Local := fun p x => (∑ i : Label,center m i x)/cost m p

theorem sampler_centered (m : ℕ) : Centered m (sampler m) := by
  constructor
  · intro p hp _ v
    let _ : Fact p.Prime := ⟨hp⟩
    have hc := (cost_bounds m p).1
    rw [sampler,abs_div,abs_of_pos hc,div_le_iff₀ hc]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => center_le m i v).trans
      (by rw [sum_const,nsmul_eq_mul,card_univ,label_card]; unfold cost width;split <;> norm_num))
  · intro p _ hp
    simp only [sampler,← sum_div]
    rw [sum_comm]
    simp only [center_mean hp,sum_const_zero,zero_div]
  intro p _ hp
  simp only [sampler,div_pow,← sum_div]
  rw [center_square hp,variance,cost]
  have hw : 0 < width m p := by unfold width;split <;> norm_num
  have hp' : 0 < p := by omega
  field_simp

#print axioms sampler_centered
end
end Barycenter.RowEight
