import BiasPartners
import Pad
namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}

variable {i b y : ℕ} {c : ℝ}

def actualNext (t i y : ℕ) :=
  trueSet t (2*i) y ∩ Shadow.labels (2*t) i

lemma true_parent : trueSet t (2*i) y ⊆ P2Rows.parents (2*i) := by
  intro q h
  obtain ⟨hq,_,_,_,hm,_⟩ := ticket_info (mem_filter.mp h).1
  exact P2Rows.parent_mem.mpr ⟨hq,hm⟩

lemma log_gate (hc : 0<c) : ∀ᶠ t : ℕ in atTop, 160 ≤ c * log t := by
  filter_upwards [P2Rows.log_event (160/c)] with t h
  rwa [mul_comm,← div_le_iff₀ hc]

lemma retains (ht : 2 ≤ t) (hi : i < 10*t) (hu : 160 ≤ c * log t)
    (hr : Shadow.resilient b (2*t) i)
    (hk : c*t ≤ 4*((trueSet t (2*i) y).card:ℝ)*(log t)^4) :
    c*t ≤ 8*((actualNext t i y).card:ℝ)*(log t)^4 := by
  have hh := hr.2.1.2.1
  have hL : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hm : log t ≤ log ↑(2*t:ℕ) :=
    log_le_log (by positivity) (by exact_mod_cast (show t ≤ 2*t by omega))
  have hn : ((P2Rows.parents (2*i)).card:ℝ) ≤ 20*t := by
    exact_mod_cast (show (P2Rows.parents (2*i)).card ≤ 20*t from
      (card_filter_le _ _).trans (by rw [card_range];omega))
  let V := P2Rows.parents (2*i) \ Shadow.labels (2*t) i
  have hv : (V.card:ℝ)*(log t)^5 ≤ 20*t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hm 5)
      (Nat.cast_nonneg _)).trans (hh.trans hn)
  have hq : 8*(V.card:ℝ)*(log t)^4 ≤ c*t := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hv,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) t)]
  have hs : trueSet t (2*i) y ⊆ actualNext t i y ∪ V := by
    intro q hq'
    by_cases ha : q∈Shadow.labels (2*t) i
    · exact mem_union_left _ (mem_inter.mpr ⟨hq',ha⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨true_parent hq',ha⟩)
  have hd : ((trueSet t (2*i) y).card:ℝ) ≤ (actualNext t i y).card+(V.card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  linarith only [hq,hk,mul_le_mul_of_nonneg_right hd (show 0 ≤ (log t)^4 by positivity)]

#print axioms retains
end
end Barycenter.Bias
