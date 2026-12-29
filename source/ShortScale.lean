import ShortInput
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum Correlation
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


lemma large_window (N : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y^2 → N ≤ Y := by
  filter_upwards [eventually_ge_atTop (N^2)] with X hx Y hy
  by_contra! h
  nlinarith

lemma exp_cost {c : ℝ} (hc : 0<c) (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X≤Y^2 → (log X)^b ≤ exp ((log Y)^c) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hw := (tendsto_const_nhds (x:=2*(b:ℝ))).mul
    (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((ht.eventually (hw.eventually (gt_mem_nhds (by simp : 2*(b:ℝ)*0<1)))).and
      (ht.eventually_ge_atTop 2))
  filter_upwards [large_window N,eventually_ge_atTop (1:ℕ)] with X hh hx Y hy
  obtain ⟨h₁,h₂⟩ := hN Y (hh _ hy)
  change 2*(b:ℝ)*(log (log Y)/(log Y)^c)<1 at h₁
  change 2 ≤ log Y at h₂
  have hp : 0 < log Y := by linarith
  rw [←mul_div_assoc,div_lt_one (by positivity)] at h₁
  have h : log X ≤ (log Y)^2 := by
    have hl := log_le_log (by positivity : 0<(X:ℝ))
      (show (X:ℝ) ≤ (Y:ℝ)^2 by exact_mod_cast hy)
    rw [Real.log_pow,Nat.cast_ofNat] at hl
    nlinarith
  refine (pow_le_pow_left₀ (log_natCast_nonneg X) h b).trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  linarith only [h₁]

lemma cutoff (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 16≤z ∧ (z:ℝ) ≤ (log X)^((r+1)*32+1) ∧
      (z:ℝ)^(-(1/32:ℝ)) ≤ 1/(log X)^(r+1) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 16] with X hx
  change 16 ≤ log X at hx
  have hp : 0 < log X := by linarith
  let y := (log X)^(r+1)
  have hy : 16 ≤ y^32 := by
    unfold y
    rw [←pow_mul]
    have hh := pow_le_pow_right₀ (by linarith : 1 ≤ log X) (show 1 ≤ (r+1)*32 by omega)
    rw [pow_one] at hh
    exact hx.trans hh
  let z : ℕ := ⌈y^32⌉₊
  have hz : y^32 ≤ (z:ℝ) := Nat.le_ceil _
  have hl : 16 ≤ z := by exact_mod_cast (hy.trans hz)
  have hpos : 0<y := by unfold y;positivity
  refine ⟨z,hl,?_,?_⟩
  · rw [pow_succ,pow_mul]
    have hu : (z:ℝ) < y^32+1 := Nat.ceil_lt_add_one (by positivity)
    change (z:ℝ) ≤ y^32 * log X
    nlinarith
  · rw [Real.rpow_neg (by positivity),←one_div]
    apply one_div_le_one_div_of_le hpos
    refine le_trans (b:=(y^32)^((1/32):ℝ)) ?_ (Real.rpow_le_rpow (by positivity) hz (by norm_num))
    rw [←Real.rpow_natCast_mul hpos.le]
    norm_num

#print axioms exp_cost
#print axioms cutoff
end
end Barycenter.Transfer
