import PrimeAlignment
import ExactFlowRoots
namespace Barycenter.Forest
open Finset Real Filter Shadow P2Rows Barycenter.Alignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {D : SetN} {t i j k r a b c d v : ℕ} {σ τ : Bits} {M : Mask}

/-- Surviving endpoints, checking both the root and the last level. -/
def reach (D : SetN) (t i : ℕ) : ℕ → Finset ℕ
  | 0 => if i∈D t then ∅ else {i}
  | k+1 => if i∈D t then ∅ else
    reach D (2*t) (2*i) k ∪ reach D (2*t) (2*i+1) k

lemma inside : reach D t i k ⊆ descendants i k := by
  induction k generalizing t i with
  | zero =>
    rw [reach]
    split
    · exact empty_subset _
    · simp [descendants]
  | succ k ih =>
    rw [reach]
    split
    · exact empty_subset _
    intro j hj
    unfold descendants at *
    rw [mem_Ico,pow_succ]
    rcases mem_union.mp hj with h|h <;>
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (ih h) <;>
      constructor <;> nlinarith [show 0 < 2^k by positivity]

lemma apart (D : SetN) (t i k : ℕ) :
    Disjoint (reach D t (2*i) k) (reach D t (2*i+1) k) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact ((mem_Ico.mp (inside hj)).2).not_ge (mem_Ico.mp (inside hj')).1

lemma estimate (D : SetN) (a k : ℕ) (ht : 1≤t) (i : ℕ) :
    ((2:ℝ)^k - (reach D t i k).card)*(log t)^a ≤
      2^k * potential D a t i (k+1) := by
  induction k generalizing t i with
  | zero =>
    by_cases h : i∈D t <;> simp [reach,potential,charge,h]
  | succ k ih =>
    rw [potential,reach,pow_succ]
    by_cases hi : i∈D t
    · rw [ite_eq_left hi,card_empty,Nat.cast_zero,sub_zero,charge,ite_eq_left hi]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_add_of_nonneg_right (div_nonneg (add_nonneg (potential_nonneg ..)
        (potential_nonneg ..)) (by norm_num))
    rw [ite_eq_right hi,card_union_of_disjoint (apart ..),Nat.cast_add,
      charge,ite_eq_right hi,zero_add]
    have h₁ := ih (t:=2*t) (by omega) (2*i)
    have h₂ := ih (t:=2*t) (by omega) (2*i+1)
    have hl := pow_le_pow_left₀ (log_natCast_nonneg t)
      (log_le_log (by positivity) (show (t:ℝ) ≤ (↑(2*t:ℕ):ℝ) by exact_mod_cast (show t ≤ 2*t by omega))) a
    by_cases hh : 0 ≤ (2:ℝ)^k*2-((reach D (2*t) (2*i) k).card+(reach D (2*t) (2*i+1) k).card:ℝ)
    · exact (mul_le_mul_of_nonneg_left hl hh).trans (by linarith only [h₁,h₂])
    · apply le_trans (b:=0)
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (by positivity)
      · exact mul_nonneg (by positivity) (div_nonneg
          (add_nonneg (potential_nonneg ..) (potential_nonneg ..)) (by norm_num))

theorem mass (ht : 1≤t) (hi : i∈block t) (hv : i∉fence D a t) (k : ℕ) :
    2*((2:ℝ)^k - (reach D t i k).card)*(log t)^a ≤ 2^k := by
  have hp := light_start hi hv (k+1)
  rw [load,sum_singleton,card_singleton,Nat.cast_one] at hp
  linarith only [estimate D a k ht i,mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ (2:ℝ)^k)]

#print axioms inside
#print axioms mass
end
end Barycenter.Forest
