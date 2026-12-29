import PrimeRows
import Pad
namespace Barycenter.Routes
open Finset Real Filter Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t n m p q i j k e b c d a v u y z : ℕ} {σ τ : Bits} {M : Mask}


def retained (t i z : ℕ) :=
  ∃ Q : Finset ℕ, Q ⊆ labels (2*t) i ∧
    (t:ℝ) ≤ 4000000000*(log t)^4*Q.card ∧
    ∀ q∈Q, ∃ r : ℕ, Pair (2*i) q ∧ Pair (2*i) r ∧ q ≠ r ∧ Mid (2*i) q ∧ q+r=z

lemma keep (ht : 2 ≤ t) (hi : i < 10*t) (hu : 80000000000 ≤ log t)
    (hr : ample (parents (2*i)) (labels (2*t) i) (2*t) 2 5)
    (hk : RowsPrime.Many t (2*i) z) :
    retained t i z := by
  obtain ⟨Q,hQ,hq⟩ := hk
  have hh := hr.2.1
  have hL : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hm : log t ≤ log ↑(2*t:ℕ) :=
    log_le_log (by positivity) (by exact_mod_cast (show t ≤ 2*t by omega))
  have hn : ((parents (2*i)).card:ℝ) ≤ 20*t := by
    exact_mod_cast (show (parents (2*i)).card ≤ 20*t from
      (card_filter_le _ _).trans (by rw [card_range];omega))
  let V := parents (2*i) \ labels (2*t) i
  have hv : (V.card:ℝ)*(log t)^5 ≤ 20*t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hm 5)
      (Nat.cast_nonneg _)).trans (hh.trans hn)
  have hq₁ : 4000000000*(V.card:ℝ)*(log t)^4 ≤ t := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hv,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) t)]
  let W := Q ∩ labels (2*t) i
  have hs : Q ⊆ W ∪ V := by
    intro q hq'
    by_cases ha : q∈labels (2*t) i
    · exact mem_union_left _ (mem_inter.mpr ⟨hq',ha⟩)
    obtain ⟨_,h₀,_,_,h₁,_⟩ := hq q hq'
    exact mem_union_right _ (mem_sdiff.mpr ⟨parent_mem.mpr ⟨h₀,h₁⟩,ha⟩)
  have hd : (Q.card:ℝ) ≤ W.card+(V.card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  refine ⟨W,inter_subset_right,?_,fun q h => hq q (mem_inter.mp h).1⟩
  linarith only [hq₁,hQ,mul_le_mul_of_nonneg_right hd (show 0 ≤ (log t)^4 by positivity)]

def blocked (v t : ℕ) := guarded t ∪ (RowsPrime.failed t v).image (fun n => n/2)
lemma sparse_blocked (v : ℕ) : Sparse 1 (blocked v) := by
  have h : Sparse 1 (fun t => RowsPrime.failed t v) := by
    intro a
    simpa only [pow_one] using RowsPrime.both_bad a v
  exact sparse_guarded.union (h.map (fun n => n/2))

def excluded (v b c d : ℕ) := fence (layers c (blocked v) (d+2)) b
lemma excluded_sparse (v b c d : ℕ) : Sparse 1 (excluded v b c d) :=
  sparse_fence (sparse_layers (sparse_blocked v) c _) b

#print axioms keep
#print axioms excluded_sparse
end
end Barycenter.Routes
