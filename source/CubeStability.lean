import ShiftedCorrelation
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {f g : G → ℝ}

def deviation (f g : G → ℝ) := ∑ x:G,|f x-g x|

omit [Fintype G] in
lemma diff_cap (hf : Uniform.cap f L) (u : G) :
    Uniform.cap (Uniform.diff f u) (L^2) := by
  intro x
  rw [Uniform.diff,abs_mul,sq]
  exact mul_le_mul (hf x) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hf x))

lemma diff_dev (hf : Uniform.cap f L) (hg : Uniform.cap g L) (u : G) :
    deviation (Uniform.diff f u) (Uniform.diff g u) ≤ 2*L*deviation f g := by
  unfold deviation
  have h : ∑ x:G,|f (x+u)-g (x+u)| = ∑ x:G,|f x-g x| :=
    Equiv.sum_comp (Equiv.addRight u) (fun x => |f x-g x|)
  refine (sum_le_sum (g:=fun x => |f x-g x| *L+L* |f (x+u)-g (x+u)|)
    (fun x _ => ?_)).trans ?_
  · rw [Uniform.diff,Uniform.diff,
      show f x*f (x+u)-g x*g (x+u)=(f x-g x)*f (x+u)+g x*(f (x+u)-g (x+u)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _))
  · rw [sum_add_distrib,←sum_mul,←mul_sum,h]
    exact le_of_eq (by ring)

lemma three_dev (hf : Uniform.cap f L) (hg : Uniform.cap g L) (u v w : G) :
    deviation (Uniform.diff (box4 f u v) w) (Uniform.diff (box4 g u v) w)
      ≤ 8*L^7*deviation f g := by
  have h₁ := diff_dev hf hg u
  have h₂ := diff_dev (diff_cap hf u) (diff_cap hg u) v
  have h₃ := diff_dev (diff_cap (diff_cap hf u) v) (diff_cap (diff_cap hg u) v) w
  refine h₃.trans ?_
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem cube_dev (hf : Uniform.cap f L) (hg : Uniform.cap g L) :
    Uniform.cube f ≤ Uniform.cube g + (Fintype.card G:ℝ)^3 * (8*L^7*deviation f g) := by
  rw [←sub_le_iff_le_add']
  unfold Uniform.cube
  simp only [←sum_sub_distrib]
  refine (sum_le_sum (g:=fun _ => ∑ _:G, ∑ _:G,8*L^7*deviation f g) ?_).trans ?_
  · intro u _
    apply sum_le_sum
    intro v _
    rw [sum_comm]
    apply sum_le_sum
    intro w _
    exact (sum_le_sum (fun _ _ => le_abs_self _)).trans (three_dev hf hg u v w)
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)

#print axioms cube_dev
end
end Barycenter.Transfer
