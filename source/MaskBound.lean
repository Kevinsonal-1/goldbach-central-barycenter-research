import MaskComplete
namespace Barycenter.ShiftMatrix
open Finset Real Barycenter.Uniform
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
variable {N t n r p q h v : ℕ} [NeZero N] {Q : ℕ → Prop} {f : ZMod N → ℝ}

lemma one_pair (Q : ℕ → Prop) (f : ZMod N → ℝ) (t n r : ℕ) :
    ∑ x,(inner Q f t n r x)^2 ≤
    ∑ p∈columns t,∑ q∈columns t,|face f (du n r) (dv p q)| := by
  simp_rw [inner,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  rw [sum_comm]
  exact sum_le_sum fun q _ => face_factor Q f n r p q

lemma all_pairs (Q : ℕ → Prop) (f : ZMod N → ℝ) (hN : 100*t<N) (n : ℕ) :
    ∑ r∈rows t,∑ x,(inner Q f t n r x)^2 ≤
      (columns t).card*((N:ℝ)*Real.sqrt (Uniform.cube f)) := by
  refine (sum_le_sum (s:=rows t) fun r _ => one_pair Q f t n r).trans ?_
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun p _ => sub_faces hN f n p

omit [NeZero N] in
lemma by_shift (Q : ℕ → Prop) (t v h : ℕ) :
    rowCost Q t v h ^ 2 ≤ ((rows t).card:ℝ)^2 *
      ∑ n∈rows t,∑ r∈rows t,‖corr Q t v h n r‖^2 := by
  unfold rowCost
  refine (finite_square (rows t) _).trans ?_
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun n _ => finite_square (rows t) _

lemma total_squares (Q : ℕ → Prop) (hN : 100*t<N) (ha : agrees f v t) :
    ∑ h∈shifts t,∑ n∈rows t,∑ r∈rows t,‖corr Q t v h n r‖^2 ≤
      (rows t).card*((columns t).card*((N:ℝ)*Real.sqrt (Uniform.cube f))) := by
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun n hn => ?_
  rw [sum_comm]
  exact le_trans (sum_le_sum fun r hr => complete hN ha hn hr) (all_pairs Q f hN n)

theorem cube_score (Q : ℕ → Prop) (ht : 1≤t) (hN : 100*t<N) (ha : agrees f v t) :
    (score Q t v)^2 ≤ 96*(t:ℝ)^5*N*Real.sqrt (Uniform.cube f) := by
  have hh : ((shifts t).card:ℝ) ≤ 4*t := by
    exact_mod_cast (show (shifts t).card ≤ 4*t by rw [shifts,Nat.card_Icc];omega)
  have hn : ((rows t).card:ℝ) ≤ 2*t := by
    exact_mod_cast (show (rows t).card ≤ 2*t by rw [rows,Nat.card_Icc];omega)
  have hp : ((columns t).card:ℝ) ≤ 3*t := by
    exact_mod_cast (show (columns t).card ≤ 3*t by rw [columns,Nat.card_Icc];omega)
  have h₁ := sum_le_sum (s:=shifts t) fun h _ => by_shift Q t v h
  rw [←mul_sum] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (total_squares Q hN ha) (sq_nonneg _))
  have h₃ := (finite_square (shifts t) (rowCost Q t v)).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  refine h₃.trans ?_
  calc
    _ ≤ 4*t*((2*(t:ℝ))^2*(2*t*(3*t*((N:ℝ)*Real.sqrt (Uniform.cube f))))) := by gcongr
    _ = _ := by ring

#print axioms one_pair
#print axioms cube_score
end
end Barycenter.ShiftMatrix
