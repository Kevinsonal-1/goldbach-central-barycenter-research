import DenseResult
import TenUpper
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

open Diagonal (heads)

def fractionLoss (t : ℕ) := exceptional t 1 ∪ ratioExceptions t

lemma fraction_bound (hs : Transfer.IntervalEstimate) (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((fractionLoss t).card:ℝ)*(log t)^A ≤ t := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [exceptional_bound hs (A+1) 1,ratio_bound (A+1),
    interval_rectangles hs (A+1+5),hg.eventually_ge_atTop 2] with t h h' hR hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hc : ((fractionLoss t).card:ℝ) ≤ ((exceptional t 1).card:ℝ)+(ratioExceptions t).card :=
    by exact_mod_cast (card_union_le _ _)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,←pow_succ]
  linarith only [h,h' (hR Nat.Prime),mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le (A+1)),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg t)]

theorem fraction_rows (hs : Transfer.IntervalEstimate) (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((fractionLoss t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉fractionLoss t →
      ∃ D ⊆ RowEight.labels n, (RowEight.labels n).card ≤ 448*D.card ∧
        primary n * t ≤ 32*D.card*(log t)^2 ∧
        ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
          ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
            Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [fraction_bound hs A,simultaneous_rows hs A 1,
    hg.eventually_ge_atTop 2,eventually_ge_atTop (32:ℕ)] with t hb hh hl ht
  change 2 ≤ log t at hl
  refine ⟨hb,?_⟩
  intro n h₁ h₂ he hx
  have hn : strip t n := ⟨h₁,h₂,he⟩
  have hf : n∉ratioExceptions t := fun h => hx (mem_union_right _ h)
  have ho : n∉overfull (7*t) := fun h => hf (mem_union_right _ h)
  have hw : n∉RowEight.Ten.scarce (6*t) := fun h => hf (mem_union_left _ (mem_union_left _ h))
  obtain ⟨_,T,hT,hs',hp⟩ := hh.2 n h₁ h₂ he (fun h => hx (mem_union_left _ h))
  let D := heads (6*t) n \ T
  have hd : 2*(T.card:ℝ) ≤ (heads (6*t) n).card := by
    rw [pow_one] at hs'
    linarith only [hs',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) T.card)]
  have hD : ((heads (6*t) n).card:ℝ) ≤ 2*D.card := by
    have hu := card_le_card hT
    unfold D
    rw [card_sdiff_of_subset hT,Nat.cast_sub hu]
    linarith only [hd]
  have hw' : primary n * t ≤ 32*D.card*(log t)^2 := by
    refine (weighted_heads ht hn hw).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg (log t))]
  refine ⟨D,?_,?_,hw',fun p ht' => hp p (mem_sdiff.mp ht').1 (mem_sdiff.mp ht').2⟩
  · intro p h
    have hi := hp p (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    exact RowEight.in_labels.mpr ⟨hi.1,hi.2.1⟩
  have hlog : 0 < log t := by linarith
  have hv : ((RowEight.labels n).card:ℝ) ≤ 448*D.card := by
    apply le_of_mul_le_mul_right _ (pow_pos hlog 2)
    linarith only [whole_row ht hn ho,hw']
  exact_mod_cast hv

#print axioms fraction_bound
#print axioms fraction_rows
end
end Barycenter.ShiftMatrix.Dense
