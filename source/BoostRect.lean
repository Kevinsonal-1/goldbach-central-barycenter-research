import BoostLocal
import BoostTail
import BoostLevels
namespace Barycenter.RowEight.Boost
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
variable {a v u y : ℕ} {M Y : Finset ℕ}

def power (m : ℕ) := max 1 ((inflation m)^2 / allowance)
def volume (M Y : Finset ℕ) := ∑ x∈M ×ˢ Y,power x.1

lemma power_one (m : ℕ) : 1 ≤ power m := le_max_left _ _
lemma power_pos (m : ℕ) : 0 < power m := zero_lt_one.trans_le (power_one _)
lemma allowance_pos : 0 < allowance := zero_lt_one.trans_le allowance_one
lemma power_floor (m : ℕ) : (inflation m)^2 ≤ power m * allowance :=
  (div_le_iff₀ allowance_pos).mp (le_max_right _ _)

lemma volume_bound (M Y : Finset ℕ) :
    ((M ×ˢ Y).card:ℝ) ≤ volume M Y := by
  have h := sum_le_sum (s:=M ×ˢ Y) (fun x _ => power_one x.1)
  simpa only [volume,sum_const,nsmul_eq_mul,mul_one] using h

lemma power_cap (ht : 20 ≤ t) (hz : 16 ≤ z) (hl : log t ≤ (z:ℝ))
    (h : Triple.box t u m y) : power m ≤ boost z m := by
  unfold Triple.box at h
  have hm : 0 < m := by omega
  have hm' : (m:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast (show m ≤ t^2 by nlinarith [h.2.2.1])
  have hu := log_le_log (by positivity) hm'
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  refine max_le (boost_one _ _) ((div_le_iff₀ allowance_pos).mpr ?_)
  rw [mul_comm]
  exact row_compare hm hz (by linarith only [hu,hl])

lemma rect_lower (h : Levels t a z v) (ht : 20 ≤ t) (hl : log t ≤ (z:ℝ))
    (hb : Board t u (M ×ˢ Y)) (hu : t ≤ u) (hu' : u ≤ 12*t) :
    volume M Y * lossMain t z ≤
    (∑ x∈M ×ˢ Y,(trueMass u t x.1 x.2 z).val v.primesLE ∅) + toler t a := by
  have h₀ := sum_le_sum (s:=M ×ˢ Y) fun x hx =>
    boosted_true (hb x hx).1 (hb x hx).2 h.hz.2.2.1 h.hc (Nat.primesLE_mono h.hi)
      (by have := h.hv.2.2.1;omega : 2 ≤ v) (Subset.refl _) le_rfl
  rw [← sum_div,← sum_mul,sum_add_distrib] at h₀
  refine le_trans ?_ (h₀.trans (add_le_add_right
    ((total_budget h.hz hu hu' h.he _ hb.in_grid).trans (budget_low h h.big)) _))
  unfold lossMain volume
  rw [←mul_div_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  exact sum_le_sum (fun x hx => power_cap ht h.hz.2.2.1 hl (hb x hx).1)

theorem rect_power (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ M Y : Finset ℕ, Board t u (M ×ˢ Y) →
      (t:ℝ)^2 ≤ ((M ×ˢ Y).card:ℝ)*(log t)^a →
      volume M Y * t ≤ 2000000000*(log t)^4*total t u M Y := by
  filter_upwards [high_levels a,eventually_ge_atTop (20:ℕ)] with t h ht' u hu hu' M Y hb hf
  obtain ⟨z,v,hlog,h⟩ := h
  have ht := h.hz.1
  have hl : 0 < log t := by linarith only [h.big.h₁]
  have hn : 0 < ((M ×ˢ Y).card:ℝ) :=
    pos_of_mul_pos_left ((by positivity : 0 < (t:ℝ)^2).trans_le hf) (by positivity)
  obtain ⟨x,hxx⟩ := card_pos.mp (by exact_mod_cast hn : 0 < (M ×ˢ Y).card)
  have hx : M.Nonempty := ⟨x.1,(mem_product.mp hxx).1⟩
  have hy : Y.Nonempty := ⟨x.2,(mem_product.mp hxx).2⟩
  have hz := h.hz.2.2.1
  have hz₀ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hz' : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) _).trans h.hz.2.2.2.1
  have hz₁ := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hz' : (z:ℝ) ≤ t)
  have hh : toler t a ≤ ((M ×ˢ Y).card:ℝ)*t/(log t)^12 := by
    unfold toler
    rw [pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (t:ℝ)*(log t)^12)]
  have hv := volume_bound M Y
  have hh' := hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg t)) (by positivity))
  refine sharp_economy h.big.h₁ h.big.h₄ hz₀ hz₁ (hn.le.trans hv) ?_
  refine (rect_lower h.toLevels ht' hlog hb hu hu').trans (add_le_add
    ((upper_sharp h hb hx hy).trans (add_le_add hh' ?_)) hh')
  exact mul_le_mul_of_nonneg_right (add_le_add_right hv _) (by positivity)

#print axioms power_cap
#print axioms rect_power
end
end Barycenter.RowEight.Boost
