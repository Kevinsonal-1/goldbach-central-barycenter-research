import DualWitness
namespace Barycenter.DoubleRows
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Overlap Quartet

/-- A positive fraction of the even rows contain a positive fraction of
    central prime-pair labels that work at the exact center in both branches. -/
theorem positive_rows : ∀ᶠ X : ℕ in atTop,
    ∃ R ⊆ Icc (2*X) (4*X), (X:ℝ) ≤ rowBill * R.card ∧
      ∀ n∈R, 262144 ≤ n ∧ Even n ∧
        ∃ D ⊆ row X n, (X:ℝ) ≤ 8*c1*D.card*(log X)^2 ∧
          rate*(row X n).card ≤ 8*(D.card:ℝ) ∧
          ∀ p∈D, Pair n p ∧ Mid n p ∧ p ≠ n-p ∧
            ∀ e : ℕ, e ≤ 1 → Child n e p ∧
              c0*X ≤ 2 * (rigid n p e).card * (log X)^4 := by
  filter_upwards [many_active,rigid_scale,eventually_ge_atTop (131072:ℕ)] with X h hs hx
  refine ⟨active X,filter_subset _ _,h,?_⟩
  intro n hn
  obtain ⟨ha,_,he,hc,hd⟩ := active_row (by omega) hn
  exact ⟨by omega,he,success X n,success_le X n,hc,hd,
    fun _ hp => frequent_rigid (by omega) hs hp⟩

#print axioms Barycenter.Overlap.c0_pos
#print axioms Barycenter.Overlap.c1_pos
#print axioms Barycenter.Overlap.rate_pos
#print axioms rowBill_pos
#print axioms rigid_info
#print axioms positive_rows
end
end Barycenter.DoubleRows
