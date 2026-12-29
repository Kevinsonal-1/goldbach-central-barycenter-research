import RowRich
import RowDistinct
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {y : ℕ}
def Strong (m y : ℕ) : Prop :=
  y ≠ m ∧ (full m y).Nonempty ∧
    (inflation m)^2 * (m:ℝ) ≤ 49152 * (full m y).card * (log m)^4

def winners (m d : ℕ) := (ample m d).erase m

lemma win_congr (hy : y∈winners m d) : y ≡ m [MOD d] :=
  (mem_filter.mp (ample_part (mem_erase.mp hy).2)).2

theorem winners_many : ∀ᶠ m : ℕ in atTop, Rich m → ∀ d : ℕ, 0 < d → d ≤ m →
    (m:ℝ) ≤ toll * d^2 * ((winners m d).card + 1:ℝ) ∧
    ∀ y∈winners m d, Strong m y := by
  filter_upwards [ample_many,ample_large] with m hm hl hr d hd hd'
  have hm' := hd.trans_le hd'
  constructor
  · have hs : (ample m d).card ≤ (winners m d).card + 1 := by
      by_cases h : m∈ample m d
      · exact (card_erase_add_one h).symm.le
      unfold winners
      rw [erase_eq_of_notMem h]
      omega
    exact (hm hr d hd hd').trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs)
      (mul_nonneg toll_pos.le (sq_nonneg _)))
  intro y hy
  obtain ⟨hne,ha⟩ := mem_erase.mp hy
  have hc := hl hr d y ha
  have hh := four_bound hne hc
  have hf := work_to_full hne
  refine ⟨hne,card_pos.mp (by omega),?_⟩
  refine (ample_point hm' hr ha).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hh]

#print axioms win_congr
#print axioms winners_many
end
end Barycenter.RowEight
