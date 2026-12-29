import NineCost
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {D : ℕ}
def whole (m : ℕ) (P : SetP) := ∑ S∈P.powerset,charge m S
def expense (m : ℕ) (P : SetP) := ∑ S∈P.powerset,charge m S * log (level S)
def meanLog (P : SetP) := ∑ p∈P,log p / p

lemma whole_product (m : ℕ) (P : SetP) :
    whole m P = ∏ p∈P,(1+cost m p/(p:ℝ)) := by rw [prod_one_add];rfl
lemma whole_pos (m : ℕ) (P : SetP) : 0 < whole m P := by
  rw [whole_product]
  exact prod_pos fun p _ => add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (cost_bounds m p).1.le (by positivity))
lemma meanLog_pos (P : SetP) : 0 ≤ meanLog P :=
  sum_nonneg fun _ _ => div_nonneg (log_natCast_nonneg _) (by positivity)

lemma expense_bound (m : ℕ) (hp : valid P) :
    expense m P ≤ whole m P * (9 * meanLog P) := by
  induction P using Finset.induction_on with
  | empty => simp [expense,level,meanLog]
  | @insert p P h ih =>
    have hs := hp.sub (subset_insert _ _)
    have hh := (hp p (mem_insert_self _ _)).1.pos
    have ht (S : SetP) (hS : S∈P.powerset) :
        charge m (insert p S)*log (level (insert p S)) =
        cost m p/(p:ℝ) * (log p * charge m S + charge m S * log (level S)) := by
      have hn : p∉S := fun h₁ => h (mem_powerset.mp hS h₁)
      have hl := level_pos (hs.sub (mem_powerset.mp hS))
      have he : level (insert p S) = p*level S := prod_insert hn
      rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity),charge,prod_insert hn]
      unfold charge
      ring
    have he : expense m (insert p P) =
        (1+cost m p/(p:ℝ))*expense m P + cost m p/(p:ℝ) * (log p * whole m P) := by
      rw [expense,sum_powerset_insert h,sum_congr rfl ht,← mul_sum,sum_add_distrib,← mul_sum]
      unfold expense whole
      ring
    have hm : meanLog (insert p P) = log p/p + meanLog P := sum_insert h
    have hw : whole m (insert p P) = (1+cost m p/(p:ℝ))*whole m P := by
      rw [whole_product,prod_insert h,whole_product]
    have hc := (cost_bounds m p).1
    have hx := mul_le_mul_of_nonneg_left (ih hs) (show 0 ≤ 1+cost m p/(p:ℝ) by positivity)
    rw [he,hm,hw]
    have hw' := whole_pos m P
    have hl := log_natCast_nonneg p
    have hv : 0 ≤ cost m p/(p:ℝ)*(9/(p:ℝ))*(log p*whole m P) := by positivity
    have hw₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (cost_bounds m p).2
      (Nat.cast_nonneg (α:=ℝ) p)) (show 0 ≤ log p*whole m P by positivity)
    simp only [div_eq_mul_inv] at hx hv hw₁ ⊢
    linarith only [hx,hv,hw₁]

lemma clip_gain (m : ℕ) (hp : valid P) (hd : 1 < D)
    (h : 18*meanLog P ≤ log D) : whole m P ≤ 2 * gain m P D := by
  have hh (S : SetP) (_ : S∈P.powerset) :
      charge m S * log D ≤ (if level S ≤ D then charge m S else 0) * log D +
        charge m S * log (level S) := by
    by_cases hl : level S ≤ D
    · rw [ite_eq_left hl]
      exact le_add_of_nonneg_right (mul_nonneg (charge_pos m _) (log_natCast_nonneg _))
    rw [ite_eq_right hl,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr (le_of_not_ge hl))) (charge_pos m _)
  have he := sum_le_sum hh
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_filter] at he
  change whole m P * log D ≤ gain m P D * log D + expense m P at he
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hd : (1:ℝ)<D))
  linarith only [he,expense_bound m hp,mul_le_mul_of_nonneg_left h (whole_pos m P).le]

#print axioms clip_gain

end
end Barycenter.RowEight.Nine
