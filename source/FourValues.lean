import FourForms
import FourTest
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable [Fact p.Prime]

lemma bump_diag (hp : 18 ≤ p) (i : Label) (e : ℕ) :
    ∑ x : Vec p,bump e i x * bump e i x = (p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2) := by
  have h (x : Vec p) : bump e i x * bump e i x =
      (2/(p:ℝ)-1)*bump e i x + (1/(p:ℝ)-(1/(p:ℝ))^2) := by
    unfold bump
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,bump_mean hp,mul_zero,zero_add,sum_const,nsmul_eq_mul,
    card_univ,vec_card,Nat.cast_pow]

lemma bump_square (hp : 18 ≤ p) (e : ℕ) :
    ∑ x : Vec p,(∑ i : Label,bump e i x)^2 =
      (4:ℝ) * ((p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2)) := by
  have h (i : Label) (_ : i∈univ) :
      ∑ j : Label,∑ x : Vec p, bump e i x*bump e j x =
      (p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2) := by
    rw [sum_eq_single i]
    · exact bump_diag hp i e
    · intro j _ hj
      exact bump_off hp hj.symm e
    simp
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_univ,label_card]
  norm_num [sq]

def sampler (e : ℕ) : Local := fun _ x => (∑ i : Label,bump e i x)/4

theorem sampler_centered (e : ℕ) : Centered (sampler e) := by
  constructor
  · intro p hp _ v
    let _ : Fact p.Prime := ⟨hp⟩
    rw [sampler,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num)]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => bump_le e i v).trans
      (by rw [sum_const,nsmul_eq_mul,card_univ,label_card];norm_num))
  · intro p _ hp
    simp only [sampler,← sum_div]
    rw [sum_comm]
    simp only [bump_mean hp,sum_const_zero,zero_div]
  intro p _ hp
  simp only [sampler,div_pow,← sum_div]
  rw [bump_square hp,variance]
  field_simp

#print axioms sampler_centered
end
end Barycenter.Quartet
