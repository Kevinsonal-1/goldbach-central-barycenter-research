import MaskIncoming
namespace Barycenter.ShiftMatrix
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open RowsPrime RowEight Parity
open RowEight.Boost (power power_one)

/-- Cardinality, displacement, distinctness, and the signed parity gap for one label. -/
def Evidence (t n p e j : ℕ) : Prop :=
  let m := 2*n+2*e
  let y := goal e j p
  m < y ∧ Nat.dist y (4*p+2*e) ≤ 2 ∧ (full m y).Nonempty ∧
  power m * t ≤ 8000000000 * (full m y).card * (log t)^4 ∧
  power m * t ≤ 4000000000 * (T t m y-S t m y) * (log t)^4

theorem choice_info : ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop, ∀ n : ℕ, strip t n →
    ∀ r e : ℕ, e ≤ 1 → ∀ p∈choices Q t n r e,
      p<n ∧ p.Prime ∧ Q (n-p) ∧ Mid n p ∧ n<2*p ∧
      Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e (lane (n%3) r) := by
  filter_upwards [Nine.threshold_large,eventually_ge_atTop (32:ℕ)]
    with t hL ht Q n hn r e he p hp
  obtain ⟨hb,hy⟩ := mem_filter.mp hp
  obtain ⟨hi,hh⟩ := mem_filter.mp hy
  obtain ⟨_,_,hlt,hm,hpr,hQ,hl,hp',hd,_⟩ := block_info ht hn hb he
  let j := lane (n%3) r
  let m := 2*n+2*e
  let y := goal e j p
  have hc : power m * (t:ℝ) ≤ 4000000000*(log t)^4*count m y :=
    hh.trans (mul_le_mul_of_nonneg_left (incoming_hit ht hn he hi) (by positivity))
  have h₀ := hL m y ((le_mul_of_one_le_left (Nat.cast_nonneg _) (power_one m)).trans hc)
  have h₁ := four_bound hlt.ne' h₀
  have h₂ : 4*t < m := by have := hn.1;unfold m;omega
  have h₃ := full_gap (y:=y) h₂
  have hf : (full m y).Nonempty := by
    have hx : (work m y).card ≤ (full m y).card + 3 := work_to_full hlt.ne'
    exact card_pos.mp (by omega)
  have hj : j ≤ 6 := ((lane_bounds _ _).2.trans (by decide))
  have hw : Child n e p := Nine.shifted_child hj hf
  refine ⟨hp',hpr,hQ,hm,hl,hw,child_flip hp'.le hw,hlt,hd,hf,?_,?_⟩
  · change power m * (t:ℝ) ≤ 8000000000 * (full m y).card * (log t)^4
    linarith only [hc,mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((log t)^2))]
  change power m * (t:ℝ) ≤ 4000000000 * (T t m y-S t m y) * (log t)^4
  linarith only [hc,mul_le_mul_of_nonneg_right (h₁.trans h₃) (show 0 ≤ (log t)^4 by positivity)]

#print axioms choice_info
end
end Barycenter.ShiftMatrix
