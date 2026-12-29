import FullRows
namespace Barycenter.DoubleRows
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Overlap Quartet
variable {X : ℕ}

def rowBill := 64*Quartet.major*c1^2
lemma rowBill_pos : 0 < rowBill := mul_pos (mul_pos (by norm_num) major_pos) (pow_pos c1_pos _)

lemma cs_active (X : ℕ) :
    (goodSum X)^2 ≤ (active X).card * rowEnergy X := by
  have hs := sq_sum_le_card_mul_sum_sq (s:=active X)
    (f:=fun n => ((success X n).card:ℝ))
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hu : active X ⊆ Icc (2*X) (4*X) := filter_subset _ _
  refine (sum_le_sum (s:=active X) (g:=fun n => ((row X n).card:ℝ)^2) ?_).trans
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _))
  intro n _
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (success_le X n))) _

theorem many_active : ∀ᶠ X : ℕ in atTop,
    (X:ℝ) ≤ rowBill * (active X).card := by
  filter_upwards [active_weight,row_square,eventually_ge_atTop (1:ℕ)] with X hs he hx
  have hc := cs_active X
  have hw := pow_le_pow_left₀ (sq_nonneg _) hs 2
  unfold wgt at hw
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ)^3)
  calc
    _ = ((X:ℝ)^2)^2 := by ring
    _ ≤ _ := hw
    _ = 4*c1^2*(log X)^4*(goodSum X)^2 := by ring
    _ ≤ 4*c1^2*(log X)^4*((active X).card * rowEnergy X) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4*c1^2*(active X).card*(rowEnergy X * (log X)^4) := by ring
    _ ≤ 4*c1^2*(active X).card*(16*Quartet.major*(X:ℝ)^3) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by unfold rowBill;ring

lemma active_row (hx : 1 < X) (hn : n∈active X) :
    2*X ≤ n ∧ n ≤ 4*X ∧ Even n ∧
    (X:ℝ) ≤ 8*c1*((success X n).card:ℝ)*(log X)^2 ∧
    rate*(row X n).card ≤ 8*((success X n).card:ℝ) := by
  obtain ⟨hs,he⟩ := mem_filter.mp hn
  obtain ⟨ha,hb⟩ := mem_Icc.mp hs
  have hw := wgt_pos hx
  have hr := rate_pos
  have hp : (X:ℝ) ≤ 8*((success X n).card:ℝ)*wgt X :=
    (le_add_of_nonneg_right (by positivity)).trans he
  have hv : 0 < (success X n).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero,zero_mul] at hp
    exact (by positivity : (0:ℝ)<X).not_ge hp
  obtain ⟨p,hh⟩ := card_pos.mp hv
  have heven := (winner_child (by omega : 0 < X) c0_pos (mem_filter.mp hh).2).1
  refine ⟨ha,hb,heven,?_,?_⟩
  · unfold wgt at hp
    linarith only [hp]
  apply le_of_mul_le_mul_right _ hw
  exact (le_add_of_nonneg_left (by positivity)).trans he

#print axioms rowBill_pos
#print axioms many_active
#print axioms active_row
end
end Barycenter.DoubleRows
