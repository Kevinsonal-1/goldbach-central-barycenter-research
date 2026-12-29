import BoostDensity
namespace Barycenter.RowEight.Boost
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


lemma factors_card (hm : 0 < m) :
    (m.primeFactors.card:ℝ) ≤ 2*log m := by
  have hp (p : ℕ) (h : p∈m.primeFactors) : 0 < (p:ℝ) :=
    by exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  have hr : ∏ p∈m.primeFactors,(p:ℝ) ≤ m := by
    rw [←Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hm m.prod_primeFactors_dvd)
  have hlog := log_le_log (prod_pos hp) hr
  rw [log_prod (fun p h => (hp p h).ne')] at hlog
  have hs (p : ℕ) (h : p∈m.primeFactors) : (1:ℝ)/2 ≤ log p := by
    have h₀ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp h).1.two_le
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (hp p h))
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (hp p h)]
    linarith
  have hh := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [hh,hlog]

def portion (z m : ℕ) := (chunk z).filter fun p => p∣m

lemma loss_cap (hm : 0 < m) (hz : 16 ≤ z) (hl : log m ≤ 2*z) :
    loss m ≤ startCost + (∑ p∈portion z m,(p:ℝ)⁻¹) + 4 := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  let L := m.primeFactors.filter fun p => p≤16
  let M := m.primeFactors.filter fun p => 16 < p ∧ p ≤ z
  have hL : L ⊆ (17:ℕ).primesLE := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,(Nat.mem_primeFactors.mp hp).1⟩
  have hM : M ⊆ portion z m := by
    intro p hp
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h₂,ha⟩,
      fun h => h₁.not_ge (Nat.mem_primesLE.mp h).1⟩,hb⟩
  have h₁ : ∑ p∈L,(p:ℝ)⁻¹ ≤ startCost :=
    sum_le_sum_of_subset_of_nonneg hL (fun _ _ _ => by positivity)
  have h₂ : ∑ p∈M,(p:ℝ)⁻¹ ≤ ∑ p∈portion z m,(p:ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hM (fun _ _ _ => by positivity)
  have h₃ : (m.primeFactors.card:ℝ) * (z:ℝ)⁻¹ ≤ 4 := by
    rw [←div_eq_mul_inv,div_le_iff₀ hz']
    linarith only [hl,factors_card hm]
  have h (p : ℕ) (_ : p∈m.primeFactors) :
      (p:ℝ)⁻¹ ≤ (if p≤16 then (p:ℝ)⁻¹ else 0) +
        (if 16 < p ∧ p ≤ z then (p:ℝ)⁻¹ else 0) + (z:ℝ)⁻¹ := by
    by_cases ha : p≤16
    · rw [ite_eq_left ha]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> positivity)) (by positivity)
    rw [ite_eq_right ha,zero_add]
    split
    · exact le_add_of_nonneg_right (by positivity)
    rw [zero_add]
    exact inv_anti₀ hz' (by exact_mod_cast (show z ≤ p by omega))
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,sum_const,nsmul_eq_mul] at hs
  exact hs.trans (add_le_add (add_le_add h₁ h₂) h₃)

def allowance := exp (2*(startCost+4))
lemma allowance_one : 1 ≤ allowance := one_le_exp_iff.mpr (by unfold startCost; positivity)

lemma row_compare (hm : 0 < m) (hz : 16 ≤ z) (hl : log m ≤ 2*z) :
    (inflation m)^2 ≤ allowance * boost z m := by
  have he : boost z m = exp (2*∑ p∈portion z m,(p:ℝ)⁻¹) := by
    rw [mul_sum,Real.exp_sum,portion,prod_filter]
    refine prod_congr rfl (fun p _ => ?_)
    unfold bonus
    rw [div_eq_mul_inv]
  rw [he,allowance,inflation,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [loss_cap hm hz hl]

#print axioms factors_card
#print axioms row_compare
end
end Barycenter.RowEight.Boost
