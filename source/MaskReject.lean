import MaskBase
import MaskSum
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

def reject (Q : ℕ → Prop) (t u r e : ℕ) :=
  (rows t).filter fun n => strip t n ∧ n%3=u ∧
    (t:ℝ) ≤ 64 * (block Q t n r).card * (log t)^2 ∧
    2000000000*(log t)^4*totalHits Q t n r e (lane u r) <
      ((block Q t n r).card:ℝ)*RowEight.Boost.power (2*n+2*e)*t

lemma reject_sparse (ht : 32 ≤ t) (h : Rectangles Q t a) (he : e ≤ 1) (u r : ℕ) :
    let M := reject Q t u r e
    (∑ n∈M,((block Q t n r).card:ℝ))*(log t)^a ≤ (t:ℝ)^2 := by
  intro M
  have hM : M ⊆ rows t := filter_subset _ _
  have hP : columnsAt t r ⊆ columns t := filter_subset _ _
  have hb : ∀ n∈M, strip t n ∧ n%3=u := by
    intro n hn
    have hh := (mem_filter.mp hn).2
    exact ⟨hh.1,hh.2.1⟩
  have ht' : 16 ≤ t := by omega
  by_cases hn : M.Nonempty
  · by_contra! hh
    have hc := h M hM _ hP e he (lane u r)
      ((lane_bounds u r).2.trans (by decide)) (block_board ht he hb Q r)
    rw [cells_size ht',cells_hits ht',cells_weight ht'] at hc
    have hv : ∀ n∈M, 2000000000*(log t)^4*totalHits Q t n r e (lane u r) <
      ((block Q t n r).card:ℝ)*RowEight.Boost.power (2*n+2*e)*t := fun n hx => (mem_filter.mp hx).2.2.2.2
    have ha := sum_lt_sum_of_nonempty hn hv
    rw [←mul_sum,←sum_mul] at ha
    exact ha.not_ge (hc hh.le)
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,zero_mul]
    positivity

lemma reject_bound (ht : 32 ≤ t) (h : Rectangles Q t (a+2)) (he : e ≤ 1) (u r : ℕ) :
    ((reject Q t u r e).card:ℝ)*(log t)^a ≤ 64*t := by
  let M := reject Q t u r e
  have hb : ∀ n∈M, (t:ℝ) ≤ 64 * (block Q t n r).card * (log t)^2 :=
    fun _ hn => (mem_filter.mp hn).2.2.2.1
  have hh := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul,←sum_mul,←mul_sum] at hh
  have hc := reject_sparse ht h he u r
  dsimp only at hc
  rw [pow_add] at hc
  have hl := log_natCast_nonneg t
  apply le_of_mul_le_mul_right _ (by exact_mod_cast (show 0<t by omega) : 0 < (t:ℝ))
  unfold M at hh
  linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hl a),hc]

def classes := range 3 ×ˢ range 3 ×ˢ range 2
def denials (Q : ℕ → Prop) (t : ℕ) (b : ℕ × ℕ × ℕ) :=
  reject Q t b.1 b.2.1 b.2.2

def obstacles (Q : ℕ → Prop) (t : ℕ) :=
  Twin.holes (18*t) ∪ classes.biUnion (denials Q t)

lemma obstacle_bound (A : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop,
    Rectangles Q t (A+1+2) →
    ((obstacles Q t).card:ℝ)*(log t)^A ≤ t := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [binary_holes (A+1),hg.eventually_ge_atTop (18+classes.card*(64:ℝ)),
    eventually_ge_atTop (32:ℕ)] with t hb hl ht Q h
  change 18+(classes.card:ℝ)*64 ≤ log t at hl
  have hh : ∀ b∈classes, ((denials Q t b).card:ℝ)*(log t)^(A+1) ≤ 64*t := by
    intro b hbc
    have := mem_range.mp (mem_product.mp (mem_product.mp hbc).2).2
    exact reject_bound ht h (show b.2.2 ≤ 1 by omega) _ _
  have hs := sum_le_sum hh
  rw [←sum_mul,sum_const,nsmul_eq_mul] at hs
  have hc : ((obstacles Q t).card:ℝ) ≤ ((Twin.holes (18*t)).card:ℝ) +
      ∑ b∈classes,((denials Q t b).card:ℝ) := by
    exact_mod_cast ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le (s:=classes) (t:=denials Q t)) _))
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,←pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le (A+1)),hb,hs,
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg t)]

#print axioms reject_sparse
#print axioms obstacle_bound
end
end Barycenter.ShiftMatrix
