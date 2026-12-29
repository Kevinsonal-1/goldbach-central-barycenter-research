import RowCount
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

-- The same prime-power estimate as Barycenter.Diagonal.mass_bound, with its
-- unused scarcity requirement removed. See TwoPrimes and ANT (Apache 2.0).
open Diagonal
open scoped ArithmeticFunction.vonMangoldt
lemma mass_any {N m : ℕ} (hN : 1 ≤ N)
    (hm : m ∈ Ioc N (N+N)) :
    weight N m ≤ (6 * Real.sqrt N + 2*(heads N m).card) * (log N)^2 := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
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



lemma heads_labels (hm : N < m) (hnear : 4*N ≤ 3*m) :
    heads N m ⊆ labels m := by
  intro q hq
  obtain ⟨hr,_,hq,hs⟩ := mem_filter.mp hq
  obtain ⟨hr,ht⟩ := mem_Icc.mp hr
  exact in_labels.mpr ⟨⟨by omega,hq,hs⟩,by unfold Mid; omega⟩

#print axioms mass_any
#print axioms heads_labels
end
end Barycenter.RowEight
