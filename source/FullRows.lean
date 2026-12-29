-- Uses the consolidated JointOverlap module.
-- Adapted from barycenter-overlap/FourDensity.lean. The second moment is
-- Barycenter.Quartet.row_square from FourRows; the mass input is MeetProportion.
import FourRows
import JointOverlap
namespace Barycenter.DoubleRows
open Finset Filter Real Barycenter.Overlap Barycenter.Quartet
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}
variable {X : ℕ}


def line (X n : ℕ) (S : Finset (ℕ × ℕ)) := (range (4*X)).filter fun p => (n,p)∈S
def success (X n : ℕ) := line X n (winners X c0)
def wgt (X : ℕ) := c1*(log X)^2
def active (X : ℕ) : Finset ℕ :=
  (Icc (2*X) (4*X)).filter fun n => (X:ℝ)+rate*(row X n).card*wgt X ≤
    8 * ((success X n).card:ℝ)*wgt X

lemma wgt_pos (hx : 1<X) : 0<wgt X :=
  mul_pos c1_pos (sq_pos_of_pos <| log_pos (by exact_mod_cast hx))

lemma line_mass {S : Finset (ℕ × ℕ)} (h : S ⊆ band X) :
    (∑ n∈Icc (2*X) (4*X), ((line X n S).card:ℝ)) = S.card := by
  have hs : S ⊆ Icc (2*X) (4*X) ×ˢ range (4*X) := h.trans (filter_subset _ _)
  have hh : ((Icc (2*X) (4*X) ×ˢ range (4*X)).filter fun y => y∈S) = S :=
    Finset.ext fun _ => mem_filter.trans (and_iff_right_of_imp fun hy => hs hy)
  exact_mod_cast (show ∑ n∈Icc (2*X) (4*X), (line X n S).card = S.card by
    conv => rhs;rw [← hh]
    simp only [line,card_filter,sum_product])

lemma success_le (X n : ℕ) : success X n ⊆ row X n :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp (mem_filter.mp hp).2).1⟩

lemma inactive (X n : ℕ) (hn : n∈Icc (2*X) (4*X)) :
    8 * ((success X n).card:ℝ)*wgt X ≤
      (X:ℝ)+rate*(row X n).card*wgt X +
        (if n ∈ active X then 8 * ((success X n).card:ℝ)*wgt X else 0) := by
  have hr := rate_pos
  have hw : 0 ≤ wgt X := mul_nonneg c1_pos.le (sq_nonneg _)
  split
  · exact le_add_of_nonneg_left (by positivity)
  next h =>
    rw [add_zero]
    exact le_of_not_ge (fun he => h (mem_filter.mpr ⟨hn,he⟩))

def goodSum (X : ℕ) := ∑ n∈active X, ((success X n).card:ℝ)

theorem active_weight : ∀ᶠ X : ℕ in atTop,
    (X:ℝ)^2 ≤ 2 * goodSum X * wgt X := by
  filter_upwards [winners_lower,winners_frequent,eventually_ge_atTop (2:ℕ)] with X h₁ h₂ hx
  have ha := sum_le_sum (inactive X)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter] at ha
  have he : ((Icc (2*X) (4*X)).filter fun n => n ∈ active X) = active X :=
    Finset.ext fun _ => mem_filter.trans (and_iff_right_of_imp fun hy => (mem_filter.mp hy).1)
  rw [he,← sum_mul,← sum_mul,← sum_mul,← mul_sum,← mul_sum,← mul_sum,
      show (∑ n∈Icc (2*X) (4*X),((success X n).card:ℝ)) = (winners X c0).card from
        line_mass (filter_subset _ _),
      show (∑ n∈Icc (2*X) (4*X),((row X n).card:ℝ)) = (band X).card from
        line_mass (Subset.refl _),sum_const,nsmul_eq_mul] at ha
  have hb : ((Icc (2*X) (4*X)).card:ℝ) ≤ 3*X := by
    exact_mod_cast (show (Icc (2*X) (4*X)).card ≤ 3*X by rw [Nat.card_Icc];omega)
  have hw := mul_le_mul_of_nonneg_right h₂ (wgt_pos (X:=X) (by omega)).le
  unfold goodSum
  unfold wgt at *
  linarith only [ha,h₁,hw,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) X)]

#print axioms active_weight
end
end Barycenter.DoubleRows

