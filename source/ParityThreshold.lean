-- Reduces a fixed relative prime count to a bound on distinct-label collisions.
import ParityHarmonic
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


/-- The only hypothesis in the implication below that is still missing. -/
def sparse (t m y : ℕ) := 20*collision t m y ≤ 11*(T t m y)^2

lemma log_six : log 6 ≤ 1.7918 := by
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_lt_d9,Real.log_three_lt_d9]

lemma harmonic_small : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, m ≤ 20*t →
    harmonic t m ≤ 1.792 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop (5000 * drift),eventually_ge_atTop (2:ℕ)] with t h ht m hm
  change 5000 * drift ≤ log t at h
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hx : drift / log t ≤ 0.0002 := (div_le_iff₀ hp).mpr (by linarith only [h])
  exact (harmonic_budget ht hm).trans (by linarith only [hx,log_six])

lemma diagonal_cost : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, m ≤ 20*t →
    2000000000000000*(m.sqrt:ℝ)*(log t)^4 ≤ t := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Twin.slow 10,hg.eventually_ge_atTop 10000000000000000] with t h ht m hm
  change 10000000000000000 ≤ log t at ht
  have hp := log_natCast_nonneg t
  have h₁ : 20*2000000000000000^2 ≤ (log t)^2 := by
    exact le_trans (by norm_num : (20:ℝ)*2000000000000000^2 ≤ 10000000000000000^2)
      (pow_le_pow_left₀ (by positivity) ht 2)
  have h₂ : 20*2000000000000000^2*(log t)^8 ≤ (t:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_
    rw [←pow_add]
    exact h
  have h₃ : (m.sqrt:ℝ)^2 ≤ 20*t := by exact_mod_cast (Nat.sqrt_le' m).trans hm
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow,mul_pow,←pow_mul (log t) 4 2]
  calc
    _ ≤ 2000000000000000^2*(20*t)*(log t)^8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)
    _ = 20*2000000000000000^2*(log t)^8*t := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) t)).trans_eq (sq _).symm

theorem sparse_criterion (hh : harmonic t m ≤ 1.792)
    (hd : 1000*(m.sqrt:ℝ) ≤ T t m y) (h : sparse t m y) :
    T t m y ≤ 200*((trueSet t m y).card:ℝ) := by
  have ht : 0 ≤ T t m y := Nat.cast_nonneg _
  have he : 0 ≤ collision t m y := sum_nonneg fun _ _ => by positivity
  have hr := mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ collision t m y + m.sqrt*T t m y)
  have hu := mul_le_mul_of_nonneg_right hd ht
  unfold sparse at h
  have hv : control t m y ≤ ((1-1/200)*T t m y)^2 := by
    unfold control
    linarith only [h,hu,hr,sq_nonneg (T t m y)]
  linarith only [count_of_collision (δ:=1/200) (by norm_num) hv]

theorem conditional_many (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉AbundantTwo.excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
      ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
      let m := 2*n+2*e
      let y := 4*p+2*e+2*j-6
      sparse t m y → T t m y ≤ 200*((trueSet t m y).card:ℝ) ∧
        (t:ℝ) < 400000000000000*((trueSet t m y).card:ℝ)*(log t)^4 ∧ Child n e p := by
  filter_upwards [many_two A,harmonic_small,diagonal_cost,eventually_ge_atTop (2:ℕ)]
    with t ha hb hc ht
  refine ⟨ha.1,ha.2.1,fun n p hn hn' hp hE e j he hj hg => ?_⟩
  let m := 2*n+2*e
  let y := 4*p+2*e+2*j-6
  change sparse t m y → T t m y ≤ 200*((trueSet t m y).card:ℝ) ∧
      (t:ℝ) < 400000000000000*((trueSet t m y).card:ℝ)*(log t)^4 ∧ Child n e p
  intro hs
  have hm : m ≤ 20*t := by unfold m;omega
  have hh : (t:ℝ) < 2000000000000*T t m y*(log t)^4 := ha.2.2 n p hn hn' hp hE e j he hj hg
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hd : 1000*(m.sqrt:ℝ) ≤ T t m y := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (log t)^4)
    linarith only [hc m hm,hh]
  have hv := sparse_criterion (hb m hm) hd hs
  have hr : (t:ℝ) < 400000000000000*((trueSet t m y).card:ℝ)*(log t)^4 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (log t)^4)]
  refine ⟨hv,hr,child_of_gap (t:=t) (y:=y) ?_ (by unfold Nat.dist y;omega)⟩
  rw [gap_set]
  by_contra heq
  change ¬(trueSet t m y).Nonempty at heq
  rw [not_nonempty_iff_eq_empty.mp heq,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hr
  exact hr.not_ge (Nat.cast_nonneg _)

#print axioms harmonic_small
#print axioms diagonal_cost
#print axioms sparse_criterion
#print axioms conditional_many
end
end Barycenter.Parity
