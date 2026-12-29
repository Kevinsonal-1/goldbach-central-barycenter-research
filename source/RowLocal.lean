import RowTest
import RowForms
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable [Fact p.Prime] {i j : Label}

def center (m : ℕ) (i : Label) {p : ℕ} (x : Vec p) : ℝ :=
  width m p / (p:ℝ) - if slope i x = 0 ∨ slope i x = m then 1 else 0

lemma center_le (m : ℕ) (i : Label) (x : Vec p) : |center m i x| ≤ 1 := by
  have h : p.Prime := Fact.out
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have hw : 0 ≤ width m p / (p:ℝ) ∧ width m p / (p:ℝ) ≤ 1 := by
    unfold width
    split <;> constructor
    all_goals first | positivity | exact (div_le_one (by linarith)).mpr (by linarith)
  unfold center
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma center_bumps (m : ℕ) (i : Label) (x : Vec p) :
    center m i x = bump 0 i x + if p∣m then 0 else bump m i x := by
  unfold center bump form width
  simp only [Nat.cast_zero,sub_zero,sub_eq_zero]
  by_cases h : p∣m
  · have h' := (ZMod.natCast_eq_zero_iff m p).mpr h
    simp [h,h']
  have h' := mt (ZMod.natCast_eq_zero_iff m p).mp h
  simp only [ite_eq_right h]
  by_cases h₀ : slope i x=0
  · have h₁ : slope i x ≠ m := h₀.trans_ne (Ne.symm h')
    rw [ite_eq_left (Or.inl h₀ : slope i x=0 ∨ slope i x=m),ite_eq_left h₀,ite_eq_right h₁]
    ring
  simp only [h₀,false_or,ite_false]
  ring

lemma center_mean (hp : 18 ≤ p) (i : Label) (m : ℕ) :
    ∑ x : Vec p,center m i x = 0 := by
  simp_rw [center_bumps m i]
  rw [sum_add_distrib,bump_mean hp,zero_add]
  by_cases h : p∣m
  · simp [h]
  simpa only [ite_eq_right h] using bump_mean hp i m

lemma center_off (hp : 18 ≤ p) (h : i≠j) (m : ℕ) :
    ∑ x : Vec p,center m i x * center m j x = 0 := by
  obtain ⟨v,hv,hw⟩ := independent hp h
  have he (x : Vec p) (u : ZMod p) : center m j (x+u • v)=center m j x := by
    simp [center,slope_add,hw]
  have hh (e : ℕ) := bump_zero e hv (center m j) he
  simp_rw [center_bumps m i,add_mul]
  rw [sum_add_distrib,hh,zero_add]
  by_cases hd : p∣m
  · simp [hd]
  simpa only [ite_eq_right hd] using hh m

lemma center_diag (hp : 18 ≤ p) (i : Label) (m : ℕ) :
    ∑ x : Vec p,center m i x * center m i x =
      (p:ℝ)^3 * (width m p/(p:ℝ)-(width m p/(p:ℝ))^2) := by
  let u := width m p/(p:ℝ)
  have h (x : Vec p) : center m i x * center m i x =
      (2*u-1)*center m i x + (u-u^2) := by
    unfold center u
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,center_mean hp,mul_zero,zero_add,sum_const,nsmul_eq_mul,
    card_univ,vec_card,Nat.cast_pow]

#print axioms center_off
#print axioms center_diag

end
end Barycenter.RowEight
