-- A sufficient weighted collision estimate with explicit constants.
import ParityWeight
import ParityThreshold
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


def balanced (t m y : ℕ) := 100*weightedPairs t m y (cofactorWeight m) ≤ 41*(T t m y)^2

lemma count_occupied (t m y : ℕ) : (occupied t m y).card ≤ m.sqrt := by
  have h : occupied t m y ⊆ Ioc 0 m.sqrt := by
    intro l hl
    have h₀ := small_info (mem_filter.mp hl).1
    exact mem_Ioc.mpr ⟨h₀.1.pos,h₀.2.1⟩
  simpa using card_le_card h

lemma inverse_le (ht : 2 ≤ t) (hl : t ≤ m) (hu : m ≤ 20*t) (y : ℕ) (k : ℕ → ℕ) :
    inverseMass t m y k (cofactorWeight m) ≤ cofactorMass t m :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ hh _ => div_nonneg zero_le_one (weight_info ht hl hu hh).1.le)

theorem weighted_criterion (ht : 2 ≤ t) (hl : t ≤ m) (hu : m ≤ 20*t)
    (hh : cofactorMass t m ≤ 2.4) (hd : 1000*(m.sqrt:ℝ) ≤ T t m y)
    (hb : balanced t m y) :
    T t m y ≤ 200*((trueSet t m y).card:ℝ) := by
  have h₀ : 0 ≤ T t m y := Nat.cast_nonneg _
  have hw : ∀ l∈smallPrimes t m,0 < cofactorWeight m l := fun _ h => (weight_info ht hl hu h).1
  have hp : paid t m y (fun _ => 1) ≤ (m.sqrt:ℝ) := by
    rw [paid_one]
    exact Nat.cast_le.mpr (count_occupied _ _ _)
  have hs : 0 ≤ weightedPairs t m y (cofactorWeight m) :=
    sum_nonneg fun l h => mul_nonneg (hw l h).le (Nat.cast_nonneg _)
  have hx := mul_le_mul_of_nonneg_right ((inverse_le ht hl hu y (fun _ => 1)).trans hh) hs
  have hv : inverseMass t m y (fun _ => 1) (cofactorWeight m) * weightedPairs t m y (cofactorWeight m)
      ≤ (0.992*T t m y)^2 := by
    unfold balanced at hb
    linarith only [hx,hb,sq_nonneg (T t m y)]
  have hr := capacity_lower hw (fun _ _ => le_rfl) hp (by positivity : 0 ≤ 0.992*T t m y) hv
  linarith only [hd,hr,h₀]

theorem many_balanced (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉AbundantTwo.excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
      ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
      let m := 2*n+2*e
      let y := 4*p+2*e+2*j-6
      balanced t m y → T t m y ≤ 200*((trueSet t m y).card:ℝ) ∧
        (t:ℝ) < 400000000000000*((trueSet t m y).card:ℝ)*(log t)^4 ∧ Child n e p := by
  filter_upwards [many_two A,cofactor_small,diagonal_cost,eventually_ge_atTop (2:ℕ)]
    with t ha hb hc ht
  refine ⟨ha.1,ha.2.1,fun n p hn hn' hp hE e j he hj hg => ?_⟩
  let m := 2*n+2*e
  let y := 4*p+2*e+2*j-6
  change balanced t m y → T t m y ≤ 200*((trueSet t m y).card:ℝ) ∧
      (t:ℝ) < 400000000000000*((trueSet t m y).card:ℝ)*(log t)^4 ∧ Child n e p
  intro hs
  have hm : m ≤ 20*t := by unfold m;omega
  have hm' : t ≤ m := by unfold m;omega
  have hh : (t:ℝ) < 2000000000000*T t m y*(log t)^4 := ha.2.2 n p hn hn' hp hE e j he hj hg
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hd : 1000*(m.sqrt:ℝ) ≤ T t m y := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (log t)^4)
    linarith only [hc m hm,hh]
  have hv := weighted_criterion ht hm' hm (hb m hm' hm) hd hs
  have hr : (t:ℝ) < 400000000000000*((trueSet t m y).card:ℝ)*(log t)^4 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (log t)^4)]
  refine ⟨hv,hr,child_of_gap (t:=t) (y:=y) ?_ (by unfold Nat.dist y;omega)⟩
  rw [gap_set]
  by_contra heq
  change ¬(trueSet t m y).Nonempty at heq
  rw [not_nonempty_iff_eq_empty.mp heq,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hr
  exact hr.not_ge (Nat.cast_nonneg _)

#print axioms weighted_criterion
#print axioms many_balanced
end
end Barycenter.Parity
