import TwoPrimes
namespace Barycenter.RowEight.Ten
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped ArithmeticFunction.vonMangoldt

-- Refine the thin-row argument in TwoPrimes using the singular series itself.
-- The prime-power estimate adapts GoldbachBinaryPrimePowers from ANT (Apache 2.0).
def Thin (N m : ℕ) := 16*((heads N m).card:ℝ)*(log N)^2 < goldbachBinarySingularSeries m * N

def scarce (N : ℕ) := (Ioc N (N+N)).filter fun m =>
  Even m ∧ 4*N ≤ 3*m ∧ 2*m ≤ 3*N ∧ Thin N m

lemma mass_bound (hN : 1 ≤ N)
    (he : m ∈ scarce N) :
    weight N m ≤ (6 * Real.sqrt N + 2*(heads N m).card) * (log N)^2 := by
  obtain ⟨hm,_,_,_,_⟩ := mem_filter.mp he
  obtain ⟨hlo,_⟩ := mem_Ioc.mp hm
  let A := Icc (m-N) N
  let U := Icc 0 N
  let L := log N
  let R (i : ℕ) := (if i.Prime then 0 else Λ i) + (if i=m/2 then L else 0) + if i∈heads N m then L else 0
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := log_nonneg h1
  have pos (i : ℕ) : 0 ≤ R i := by unfold R; split_ifs <;> positivity
  have hR : ∑ i ∈ A, R i ≤ 3 * Real.sqrt N * L + (heads N m).card*L := by
    have sub : A ⊆ U := Icc_subset_Icc (Nat.zero_le _) le_rfl
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)) ?_
    unfold R
    have hsub : U.filter (fun i => i∈heads N m) = heads N m :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr ((filter_subset _ _).trans sub))
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',← sum_filter,hsub,sum_const,nsmul_eq_mul]
    apply add_le_add_left
    have eq : (∑ i ∈ U, if i.Prime then 0 else Λ i) = Chebyshev.psi N - Chebyshev.theta N := by
      rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter,
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hp : i.Prime <;> simp [hp,ArithmeticFunction.vonMangoldt_apply_prime]
    rw [eq]
    have hh : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr h1
    have hψ := Chebyshev.psi_sub_theta_le h1
    change _ ≤ 2*Real.sqrt N*L at hψ
    split <;> nlinarith
  have reflect (i : ℕ) (hi : i∈A) : m-i∈A := by
    have := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have eq : ∑ i ∈ A, R (m-i) = ∑ i ∈ A, R i := by
    refine sum_bij (fun i _ => m-i) reflect ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      omega
    intro i hi
    exact ⟨m-i,reflect i hi,by have := mem_Icc.mp hi; omega⟩
  have log_le (i : ℕ) (hi : i∈A) : Λ i ≤ L := by
    have := mem_Icc.mp hi
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast this.2))

  have covered (i : ℕ) (hi : i∈A) : Λ i ≤ R i ∨ Λ (m-i) ≤ R (m-i) := by
    have hmem := mem_Icc.mp hi
    have large (j : ℕ) (hj : j∈heads N m) (ha : j ∈ A) : Λ j ≤ R j := by
      apply le_trans (log_le j ha)
      unfold R
      rw [ite_eq_left hj]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    by_cases hp : i.Prime
    · by_cases hq : (m-i).Prime
      · rcases lt_trichotomy m (2*i) with h|h|h
        · exact Or.inl (large _ (mem_filter.mpr ⟨hi,h,hp,hq⟩) hi)
        · left
          apply le_trans (log_le i hi)
          have eqi : i=m/2 := by omega
          unfold R
          rw [ite_eq_left hp,ite_eq_left eqi,zero_add]
          exact le_add_of_nonneg_right (by split <;> positivity)
        · right
          apply large _ _ (reflect i hi)
          exact mem_filter.mpr ⟨reflect i hi,by omega,hq,by rwa [show m-(m-i)=i by omega]⟩
      right
      unfold R
      rw [ite_eq_right hq]
      split_ifs <;> linarith
    left
    unfold R
    rw [ite_eq_right hp]
    split_ifs <;> linarith
  rw [weight_interval hlo]
  calc
    _ ≤ ∑ i ∈ A, (R i + R (m-i))*L := by
      apply sum_le_sum
      intro i hi
      rcases covered i hi with h|h
      · exact mul_le_mul (by linarith [pos (m-i)]) (log_le _ (reflect i hi))
          ArithmeticFunction.vonMangoldt_nonneg (add_nonneg (pos _) (pos _))
      rw [mul_comm (Λ i)]
      exact mul_le_mul (by linarith [pos i]) (log_le i hi)
        ArithmeticFunction.vonMangoldt_nonneg (add_nonneg (pos _) (pos _))
    _ = ((∑ i ∈ A, R i)+(∑ i ∈ A, R i))*L := by rw [← sum_mul,sum_add_distrib,eq]
    _ ≤ _ := by
      change _ ≤ (6 * Real.sqrt N + 2*(heads N m).card) * L^2
      linarith [mul_le_mul_of_nonneg_right hR hL]


lemma scarce_estimate (hN : 2 ≤ N)
    (hpw : 6*Real.sqrt N * (log N)^2 ≤ (N:ℝ)/8) :
    (scarce N).card * ((N:ℝ)/4) ≤ meanError goldbachBinarySingularSeries N := by
  have h (m : ℕ) (hm : m ∈ scarce N) :
      (N:ℝ)/4 ≤ |weight N m - goldbachBinarySingularSeries m*(N+N+1-m:ℕ)| := by
    have hu := mass_bound (by omega) hm
    obtain ⟨hl,he,_,hhi,thin⟩ := mem_filter.mp hm
    unfold Thin at thin
    have := mem_Ioc.mp hl
    have hpos := one_le_goldbachBinarySingularSeries_of_even he (by omega)
    have hlen : (N:ℝ) ≤ 2*((N+N+1-m:ℕ):ℝ) := by
      exact_mod_cast (show N ≤ 2*(N+N+1-m) by omega)
    apply le_trans _ (neg_le_abs (weight N m - goldbachBinarySingularSeries m*(N+N+1-m:ℕ)))
    linarith only [hu,hpw,thin,mul_le_mul_of_nonneg_left hlen (zero_le_one.trans hpos),
      mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg (α:=ℝ) N)]
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg
    (show scarce N ⊆ Ioc N (N+N) from filter_subset _ _) (fun _ _ _ => abs_nonneg _))

theorem regular_power (A : ℕ)  :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ((scarce N).card:ℝ)*(log N)^A ≤ C*N := by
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
  refine ⟨4*D,?_⟩
  filter_upwards [hD,hslow,eventually_ge_atTop (2:ℕ)] with N hd hs hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1<N by omega))

  have hpw : 6*Real.sqrt N * (log N)^2 ≤ (N:ℝ)/8 := by
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    rw [← sq,Real.sq_sqrt hn.le] at h
    linarith
  have h := scarce_estimate hN hpw
  rw [Real.norm_of_nonneg (by unfold meanError; positivity),Real.norm_of_nonneg (by positivity)] at hd
  have h' := h.trans hd

  rw [← mul_div_assoc D,le_div_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_right _ hn
  linarith




#print axioms mass_bound
#print axioms regular_power
end
end Barycenter.RowEight.Ten
