import NineTest
import NineCut
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


variable [Fact p.Prime]

def meter (m : ℕ) (a : ℤ) : Local := fun p x =>
    ((∑ i : Label,center m i x)+cut a x)/cost m p

lemma crossed (m : ℕ) (a : ℤ) :
    ∑ x : Vec p,(∑ i : Label,center m i x)*cut a x = 0 := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp only [cut_off,sum_const_zero]

theorem meter_centered (m : ℕ) (a : ℤ) : Centered m (meter m a) := by
  constructor
  · intro p hp _ v
    let _ : Fact p.Prime := ⟨hp⟩
    have hc := (cost_bounds m p).1
    rw [meter,abs_div,abs_of_pos hc,div_le_iff₀ hc]
    have hl := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun i _ => center_le m i v)
    refine (abs_add_le _ _).trans ((add_le_add hl (cut_le a _)).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,label_card]
    unfold cost width
    split <;> norm_num
  · intro p _ hp
    simp only [meter,← sum_div]
    rw [sum_add_distrib,cut_mean,sum_comm]
    simp only [center_mean hp,sum_const_zero,zero_add,zero_div]
  intro p _ hp
  simp only [meter,div_pow,← sum_div,add_sq,sum_add_distrib,mul_assoc (2:ℝ),←mul_sum]
  rw [center_square hp,crossed,cut_sq,variance,mul_zero,add_zero]
  unfold Barycenter.RowEight.width cost width
  have hp' : 0 < p := by omega
  split <;> field_simp
  ring

#print axioms meter_centered
end
end Barycenter.RowEight.Nine
