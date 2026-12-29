import DenseFraction
namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

def fixed (t n j p : ℕ) := Pair n p ∧ Mid n p ∧ n<2*p ∧
    ∀ e : ℕ, e ≤ 1 → Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j

theorem common_rows (hs : Transfer.IntervalEstimate) (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((fractionLoss t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉fractionLoss t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧
      ∃ D ⊆ RowEight.labels n, (RowEight.labels n).card ≤ 1344*D.card ∧
        primary n * t ≤ 96*D.card*(log t)^2 ∧ ∀ p∈D, fixed t n j p := by
  filter_upwards [fraction_rows hs A] with t h
  refine ⟨h.1,?_⟩
  intro n ha hb he hn
  obtain ⟨E,hE,hr,hc,hp⟩ := h.2 n ha hb he hn
  let D := fun j => E.filter (fixed t n j)
  have hsub : E ⊆ (Icc 2 4).biUnion D := by
    intro p hh
    obtain ⟨h₁,h₂,h₃,j,hj,hj',hv⟩ := hp p hh
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hj,hj'⟩,mem_filter.mpr ⟨hh,h₁,h₂,h₃,hv⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image (Icc 2 4) (fun i => (D i).card)
    ⟨2,mem_Icc.mpr (by decide)⟩
  have hu : E.card ≤ 3*(D j).card := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hmax).trans_eq ?_))
    rw [sum_const,smul_eq_mul,show (Icc (2:ℕ) 4).card=3 by decide]
  refine ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,D j,(filter_subset _ _).trans hE,
    by omega,hc.trans ?_,fun _ hh => (mem_filter.mp hh).2⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show 32*E.card ≤ 96*(D j).card by omega)

#print axioms common_rows
end
end Barycenter.ShiftMatrix.Dense
