import RowDensity
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

-- Transfer through the scale cover of Barycenter.Twin.
open Twin
def defects (X : ℕ) := boxes.biUnion fun i => weakRows (scale X i)

lemma outside_defects {X : ℕ} (hx : 256 ≤ X) (hl : X ≤ 2*m) (hu : 2*m ≤ 3*X)
    (he : Even m) (hd : m∉defects X) : Rich m := by
  obtain ⟨i,hi,ha,hb⟩ := locating hx hl hu
  by_contra hh
  apply hd
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,he,ha,hb,hh⟩⟩

theorem defects_bound (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((defects m).card:ℝ)*(log m)^A ≤ m := by
  obtain ⟨C,hC⟩ := thin_power (A+1)
  let K := max C 1
  have hp : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨a,ha⟩ := eventually_atTop.1 hC
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (256:ℕ),eventually_ge_atTop (4*a),
    hl.eventually_ge_atTop (boxes.card*(2:ℝ)^(A+1)*K)] with m hm hw hlarge
  have hlog : 0 < log m := Real.log_pos (by exact_mod_cast (show 1< m by omega))
  have bound (i : ℕ) (hi : i∈boxes) :
      ((weakRows (scale m i)).card:ℝ)*(log m)^(A+1) ≤ 2^(A+1)*K*m := by
    let N := scale m i
    obtain ⟨hb,hb'⟩ := scale_bounds hm hi
    have hn : (1:ℝ)<N := by unfold N; exact_mod_cast (show 1 < scale m i by omega)
    have h := ha N (by unfold N; omega)
    have hu : (N:ℝ)≤ m := by unfold N; exact_mod_cast hb'
    have hs : (m:ℝ) ≤ (N:ℝ)^2 := by
      have hh : m ≤ 4*N := hb
      exact_mod_cast (show m≤N^2 by nlinarith)
    have h₂ := Real.log_le_log (by positivity) hs
    rw [Real.log_pow,Nat.cast_ofNat] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le h₂ (A+1))
      (Nat.cast_nonneg (α:=ℝ) (weakRows N).card)
    rw [mul_pow,← mul_assoc,mul_right_comm] at h₃
    have h₄ := (h.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hu hp.le)
    exact h₃.trans ((mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq (by ring))
  have hs := sum_le_sum bound
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hs
  have ht : ((defects m).card:ℝ) ≤ ∑ i∈boxes, ((weakRows (scale m i)).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=boxes) (t:=fun i => weakRows (scale m i)))
  change (boxes.card:ℝ)*2^(A+1)*K ≤ log m at hlarge
  apply le_of_mul_le_mul_right _ hlog
  rw [mul_assoc,← pow_succ]
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans
    (hs.trans (by linarith [mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α:=ℝ) m)]))


#print axioms outside_defects
#print axioms defects_bound
end
end Barycenter.RowEight
