import RowJoint
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {y : ℕ}
def ample (m d : ℕ) := (strip m d).filter fun y =>
    ((labels m).card:ℝ)^2 ≤ 6 * m * count m y

lemma ample_part (h : y∈ample m d) : y∈strip m d := (mem_filter.mp h).1
lemma ample_size (h : y∈ample m d) :
    ((labels m).card:ℝ)^2 ≤ 6 * m * count m y := (mem_filter.mp h).2

lemma ample_mass (hd : 0 < d) (hm : d ≤ m) :
    ((labels m).card:ℝ)^2 ≤ 2*d * ∑ y∈ample m d,count m y := by
  let Z := ((labels m).card:ℝ)^2
  have h (y : ℕ) (_ : y∈strip m d) :
      6*(m:ℝ) * count m y ≤
        Z + 6*m * (if Z ≤ 6*m * count m y then count m y else 0) := by
    have hz : 0 ≤ Z := sq_nonneg _
    split <;> linarith
  have he := sum_le_sum h
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_filter] at he
  change 6*(m:ℝ) * ∑ y∈strip m d,count m y ≤
    (strip m d).card * Z + 6*m * ∑ y∈ample m d,count m y at he
  have hl : (d:ℝ) * (strip m d).card ≤ 3*m := by exact_mod_cast strip_size hm
  have hv : 0 < (m:ℝ) := by exact_mod_cast hd.trans_le hm
  have hu : Z ≤ (d:ℝ) * ∑ y∈strip m d,count m y := mass_joint _ hd
  change Z ≤ _
  apply le_of_mul_le_mul_left _ hv
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ Z from sq_nonneg _),
    mul_le_mul_of_nonneg_left hu hv.le]

lemma ample_cauchy (hd : 0 < d) (hm : d ≤ m) :
    ((labels m).card:ℝ)^4 ≤ 4*d^2 * (ample m d).card * energy m := by
  have hc := sq_sum_le_card_mul_sum_sq (s:=ample m d) (f:=count m)
  have hsub : ample m d ⊆ scope m := (filter_subset _ _).trans (filter_subset _ _)
  have hs : (∑ y∈ample m d,count m y)^2 ≤ (ample m d).card * energy m :=
    hc.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) (by positivity))
  have he := pow_le_pow_left₀ (sq_nonneg _) (ample_mass hd hm) 2
  rw [mul_pow (2*(d:ℝ)),←pow_mul] at he
  exact (he.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))).trans_eq (by ring)

#print axioms ample_mass
#print axioms ample_cauchy
end
end Barycenter.RowEight
