import MaskLane
import MaskRect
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

open RowsPrime

def incoming (Q : ℕ → Prop) (t n r e j : ℕ) :=
  (block Q t n r).image (goal e j)

lemma goal_inj (ht : 16 ≤ t) (Q : ℕ → Prop) (n r e j : ℕ) :
    Set.InjOn (goal e j) (block Q t n r : Set ℕ) := by
  intro p hp s hs h
  have : 4*t ≤ p := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have : 4*t ≤ s := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hs).1).1).1
  unfold goal at h
  omega

lemma incoming_card (ht : 16 ≤ t) (Q : ℕ → Prop) (n r e j : ℕ) :
    (incoming Q t n r e j).card = (block Q t n r).card :=
  card_image_of_injOn (goal_inj ht Q n r e j)

lemma cells_sum (ht : 16 ≤ t) (Q : ℕ → Prop) (M : Finset ℕ) (r e j : ℕ)
    (f : ℕ × ℕ → ℝ) :
    (∑ x∈cells Q M (columnsAt t r) e j, f x) =
    ∑ n∈M,∑ y∈incoming Q t n r e j, f (2*n+2*e,y) := by
  have hp : columnsAt t r ⊆ columns t := filter_subset _ _
  rw [cells,sum_image (inj_project ht hp Q M e j),edges,sum_filter,sum_product]
  refine sum_congr rfl fun n _ => ?_
  rw [incoming,sum_image (goal_inj ht Q n r e j),block,sum_filter]
  rfl

lemma cells_size (ht : 16 ≤ t) (Q : ℕ → Prop) (M : Finset ℕ) (r e j : ℕ) :
    ((cells Q M (columnsAt t r) e j).card:ℝ) =
    ∑ n∈M,((block Q t n r).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,incoming_card ht]
    using cells_sum ht Q M r e j (fun _ => 1)

lemma cells_weight (ht : 16 ≤ t) (Q : ℕ → Prop) (M : Finset ℕ) (r e j : ℕ) :
    weight (cells Q M (columnsAt t r) e j) =
    ∑ n∈M,((block Q t n r).card:ℝ)*RowEight.Boost.power (2*n+2*e) := by
  simpa only [weight,sum_const,nsmul_eq_mul,incoming_card ht]
    using cells_sum ht Q M r e j (fun x => RowEight.Boost.power x.1)

def totalHits (Q : ℕ → Prop) (t n r e j : ℕ) :=
  ∑ y∈incoming Q t n r e j,hits t (11*t) (2*n+2*e) y

lemma cells_hits (ht : 16 ≤ t) (Q : ℕ → Prop) (M : Finset ℕ) (r e j : ℕ) :
    picked (cells Q M (columnsAt t r) e j) t (11*t) =
    ∑ n∈M,totalHits Q t n r e j :=
  cells_sum ht Q M r e j (fun x => hits t (11*t) x.1 x.2)

#print axioms cells_size
#print axioms cells_hits
end
end Barycenter.ShiftMatrix
