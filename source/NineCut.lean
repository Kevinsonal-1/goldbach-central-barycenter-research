import RowSampler
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


variable [Fact p.Prime]

def cut (a : ℤ) {p : ℕ} (v : Vec p) : ℝ :=
  1/(p:ℝ) - if v 0 = a then 1 else 0

lemma cut_le (a : ℤ) (v : Vec p) : |cut a v| ≤ 1 := by
  have h : p.Prime := Fact.out
  have hp : (1:ℝ) ≤ p := by exact_mod_cast h.pos
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp
  have ht : 0 ≤ 1/(p:ℝ) := by positivity
  unfold cut
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma cut_mean (a : ℤ) : ∑ x : Vec p,cut a x = 0 := by
  let v : Vec p := ![1,0,0]
  have he (u : ZMod p) (_ : u∈univ) :
      ∑ x : Vec p,cut a (x+u • v) = ∑ x : Vec p,cut a x :=
    Equiv.sum_comp (Equiv.addRight (u • v)) (cut a)
  have hh := sum_congr rfl he
  rw [sum_comm,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  have hp := (Fact.out : p.Prime).pos
  have hl (x : Vec p) (_ : x∈univ) : ∑ u : ZMod p,cut a (x+u • v) = 0 := by
    have hf (u : ZMod p) : (x+u • v) 0 = a ↔ u = (a:ZMod p) - x 0 := by
      change x 0 + u*1 = a ↔ _
      rw [mul_one,eq_sub_iff_add_eq,add_comm]
    simp only [cut,hf,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
      card_univ,ZMod.card,nsmul_eq_mul]
    field_simp
    ring
  rw [sum_congr rfl hl,sum_const_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)

lemma cut_sq (a : ℤ) :
    ∑ x : Vec p,(cut a x)^2 =
      (p:ℝ)^3 * (1/(p:ℝ)-(1/(p:ℝ))^2) := by
  let u := 1/(p:ℝ)
  have h (x : Vec p) : (cut a x)^2 = (2*u-1)*cut a x + (u-u^2) := by
    unfold cut u
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,cut_mean,mul_zero,zero_add,sum_const,nsmul_eq_mul,
    card_univ,vec_card,Nat.cast_pow]

lemma cut_off (a : ℤ) (m : ℕ) (i : Label) :
    ∑ x : Vec p,center m i x * cut a x = 0 := by
  let v : Vec p := ![0,1,1]
  have hv : slope i v ≠ 0 := by
    rcases i with ⟨b,c⟩
    cases b <;> cases c <;> simp [slope,owner,v]
  have he (x : Vec p) (u : ZMod p) : cut a (x+u • v) = cut a x := by
    simp [cut,v]
  have hh (e : ℕ) := bump_zero e hv (cut a) he
  simp_rw [center_bumps m i,add_mul]
  rw [sum_add_distrib,hh,zero_add]
  by_cases hd : p∣m
  · simp [hd]
  simpa only [ite_eq_right hd] using hh m

#print axioms cut_sq
#print axioms cut_off
end
end Barycenter.RowEight.Nine
