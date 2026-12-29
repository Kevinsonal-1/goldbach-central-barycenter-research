import MaskSlice
namespace Barycenter.ShiftMatrix
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

lemma slice_square (ht : 16 ≤ t) (hM : M ⊆ rows t) (hP : P ⊆ columns t)
    (he : e ≤ 1) (hj : j ≤ 6) (hq : q∈Triple.segment t (11*t)) (Q : ℕ → Prop) (z v : ℕ) :
    ‖∑ x∈cells Q M P e j, fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖^2 ≤
      3*(t:ℝ)*(4*log t)^6 * rowCost Q t v (offset j q) := by
  have hh := mem_Ioc.mp hq
  have hw := psmall ht z q (mem_Icc.mpr (by omega))
  have hl : 0 ≤ 4*log t := (norm_nonneg _).trans hw
  have hx : ∀ n∈rows t, ‖xx M z e q n‖ ≤ 4*log t := by
    intro n hn
    have := mem_Icc.mp hn
    by_cases hm : n∈M
    · simp only [xx,ite_eq_left hm]
      exact psmall ht z _ (mem_Icc.mpr (by omega))
    · simpa only [xx,ite_eq_right hm,norm_zero] using hl
  have hy : ∀ p∈columns t, ‖yy P z e j q p‖ ≤ 4*log t := by
    intro p hp
    have := mem_Icc.mp hp
    by_cases hm : p∈P
    · simp only [yy,ite_eq_left hm,RowsPrime.goal]
      exact psmall ht z _ (mem_Icc.mpr (by omega))
    · simpa only [yy,ite_eq_right hm,norm_zero] using hl
  rw [slice_eq ht hM hP hj hq,norm_mul,mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    (bill_bound (by omega) hx hy Q v (offset j q)) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

lemma shift_budget (ht : 16 ≤ t) (hj : j ≤ 6) (Q : ℕ → Prop) (v : ℕ) :
    ∑ q∈Triple.segment t (11*t),rowCost Q t v (offset j q) ≤ score Q t v := by
  have hi : Set.InjOn (offset j) (Triple.segment t (11*t) : Set ℕ) := by
    intro q hq r hr h
    have := mem_Ioc.mp hq
    have := mem_Ioc.mp hr
    unfold offset at h
    omega
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => rowCost_nonneg _ _ _ _)
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  have := mem_Ioc.mp hq
  unfold shifts offset
  exact mem_Icc.mpr (by omega)

lemma shift_cost (ht : 16 ≤ t) (hM : M ⊆ rows t) (hP : P ⊆ columns t)
    (he : e ≤ 1) (hj : j ≤ 6)
    (h : score Q t v ≤ (t:ℝ)^2 * (scaleD t b)^2) (z : ℕ) :
    ‖∑ x∈cells Q M P e j,∑ q∈Triple.segment t (11*t),
      fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤ hitPrice t b := by
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  rw [sum_comm]
  apply le_of_sq_le_sq _ (by unfold hitPrice scaleD; positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s:=Triple.segment t (11*t)) (f:=fun q =>
    ‖∑ x∈cells Q M P e j,fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖)).trans ?_
  rw [show (Triple.segment t (11*t)).card=t by simp [Triple.segment]]
  have hb := sum_le_sum (fun q hq => slice_square ht hM hP he hj hq Q z v)
  rw [←mul_sum] at hb
  refine (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_left ((shift_budget ht hj Q v).trans h) (by positivity)))
    (Nat.cast_nonneg t)).trans ?_
  unfold hitPrice
  linarith only [show 0 ≤ (t:ℝ)^4*(log t)^6*(scaleD t b)^2 by positivity]

#print axioms shift_cost
end
end Barycenter.ShiftMatrix
