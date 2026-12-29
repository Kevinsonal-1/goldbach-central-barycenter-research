import RowRaw
import RowPrime
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal AnalyticNumberTheory.AdditiveNumberTheory

def Rich (m : ℕ) : Prop := inflation m * m ≤ 64 * ((labels m).card:ℝ)*(log m)^2

def weakRows (N : ℕ) := (Ioc N (N+N)).filter fun m =>
  Even m ∧ 4*N ≤ 3*m ∧ 2*m ≤ 3*N ∧ ¬Rich m

lemma weak_estimate (hN : 2 ≤ N)
    (hpw : 6*Real.sqrt N * (log N)^2 ≤ (N:ℝ)/8) :
    (weakRows N).card * ((N:ℝ)/16) ≤ meanError goldbachBinarySingularSeries N := by
  have h (m : ℕ) (hm : m ∈ weakRows N) :
      (N:ℝ)/16 ≤ |weight N m - goldbachBinarySingularSeries m*(N+N+1-m:ℕ)| := by
    obtain ⟨hl,he,ha,hhi,thin⟩ := mem_filter.mp hm
    have hu := mass_any (by omega) hl
    obtain ⟨hlo,hup⟩ := mem_Ioc.mp hl
    have hpos := series_floor he (by omega)
    have hi := inflation_pos m
    have hlen : (N:ℝ) ≤ 2*((N+N+1-m:ℕ):ℝ) := by
      exact_mod_cast (show N ≤ 2*(N+N+1-m) by omega)
    have hd : ((heads N m).card:ℝ) ≤ (labels m).card :=
      Nat.cast_le.mpr (card_le_card (heads_labels hlo ha))
    have hd' : ((heads N m).card:ℝ)*(log N)^2 ≤ (labels m).card*(log m)^2 :=
      mul_le_mul hd (pow_le_pow_left₀ (log_natCast_nonneg _)
        (log_le_log (by exact_mod_cast (show 0 < N by omega)) (Nat.cast_le.mpr hlo.le)) 2)
          (sq_nonneg _) (Nat.cast_nonneg _)
    unfold Rich at thin
    have hs := lt_of_not_ge thin
    have hmn : (m:ℝ) ≤ 2*N := by exact_mod_cast (show m ≤ 2*N by omega)
    apply le_trans _ (neg_le_abs (weight N m - goldbachBinarySingularSeries m*(N+N+1-m:ℕ)))
    linarith only [hu,hpw,hd',hs,
      mul_le_mul_of_nonneg_left hlen hi.le, mul_le_mul_of_nonneg_left hmn hi.le,
      mul_le_mul_of_nonneg_right (one_le_inflation m) (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg (α:=ℝ) (N+N+1-m))]
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg
    (show weakRows N ⊆ Ioc N (N+N) from filter_subset _ _) (fun _ _ _ => abs_nonneg _))

theorem thin_power (A : ℕ) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ((weakRows N).card:ℝ)*(log N)^A ≤ C*N := by
  have mean : meanError goldbachBinarySingularSeries =O[atTop]
      (fun N : ℕ => (N:ℝ)^2/(log N)^A) := Window.goldbachBinaryWeighted_mean_isBigO A
  obtain ⟨D,_,hD⟩ := mean.exists_pos
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hslow : ∀ᶠ N : ℕ in atTop, (48)*(log N)^2 ≤ Real.sqrt N := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    have ht := ((tendsto_const_nhds (x:=48)).mul ho).eventually
      (gt_mem_nhds (by simp : (48:ℝ)*0<1))
    filter_upwards [hcast.eventually ht,eventually_ge_atTop (1:ℕ)] with N h hN
    change 48*((Real.log N)^(2:ℝ)/(N:ℝ)^(1/2:ℝ))<1 at h
    rw [Real.rpow_two,← Real.sqrt_eq_rpow,← mul_div_assoc,
      div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hN))] at h
    exact h.le
  refine ⟨16*D,?_⟩
  filter_upwards [hD,hslow,eventually_ge_atTop (2:ℕ)] with N hd hs hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1<N by omega))

  have hpw : 6*Real.sqrt N * (log N)^2 ≤ (N:ℝ)/8 := by
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    rw [← sq,Real.sq_sqrt hn.le] at h
    linarith
  have h := weak_estimate hN hpw
  rw [Real.norm_of_nonneg (by unfold meanError; positivity),Real.norm_of_nonneg (by positivity)] at hd
  have h' := h.trans hd

  rw [← mul_div_assoc D,le_div_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_right _ hn
  linarith




#print axioms thin_power
end
end Barycenter.RowEight
