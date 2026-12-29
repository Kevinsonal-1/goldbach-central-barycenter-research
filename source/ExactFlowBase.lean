import Quantitative
import Pad
namespace Barycenter.ExactFlow
open Finset Real Filter Spectrum BaryAverage Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
variable {t X m n p q i j k e a b c d v : ℕ} {σ τ : Bits} {M : Mask}


def holes (t : ℕ) := (discard (4*t) 5).image fun n => n/2
def live (t i : ℕ) := BaryAverage.parents (2*i) \ misses (4*t) (2*i)

lemma sparse_holes' (u : DyadicUniformity) : Sparse 1 holes := by
  have hs : Sparse 1 (fun t => discard (4*t) 5) := by
    intro a
    obtain ⟨D,hD,hd⟩ := discard_bound u 5 (a+1)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hd
    filter_upwards [eventually_ge_atTop (N+2),P2Rows.log_event (4*D)] with t ht hl
    have h₀ := hN (4*t) (by omega)
    have h₁ : log t ≤ log ↑(4*t:ℕ) :=
      log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show t ≤ 4*t by omega))
    rw [pow_one]
    apply le_of_mul_le_mul_right _ (show 0 < 4*D by positivity)
    have h₂ := mul_le_mul (pow_le_pow_left₀ (log_natCast_nonneg t) h₁ a)
      (hl.trans h₁) (by positivity) (by positivity)
    rw [pow_succ] at h₀
    push_cast at h₀ h₂
    linarith only [h₀,mul_le_mul_of_nonneg_left h₂
      (Nat.cast_nonneg (α:=ℝ) (discard (4*t) 5).card)]
  exact hs.map (fun n => n/2)

def full (t i : ℕ) := ((misses (4*t) (2*i)).card:ℝ)*(log ↑(4*t:ℕ))^5 ≤
    (BaryAverage.parents (2*i)).card ∧
    (t:ℝ) ≤ 4*((live t i).card:ℝ)*(log ↑(4*t:ℕ))^2

lemma full_event : ∀ᶠ t : ℕ in atTop,
    ∀ i∈Shadow.block t, i∉holes t → full t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp PairWindow.Mean.large_eventually
  filter_upwards [eventually_ge_atTop (N+128)] with t ht i hi he
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  have hn : 2*i∉discard (4*t) 5 := fun h => he (mem_image.mpr ⟨_,h,by omega⟩)
  have hl := hN (4*t) (by omega)
  obtain ⟨ha,hb,_⟩ := row_outside hl (by omega) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (even_two_mul _) hn
  have hL : 2 ≤ log ↑(4*t:ℕ) := by linarith only [hl.huge]
  let S := BaryAverage.parents (2*i)
  let V := misses (4*t) (2*i)
  have hm : (S.card:ℝ) ≤ (live t i).card+(V.card:ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s:=S) (t:=V)
  have hx : 2 ≤ (log ↑(4*t:ℕ))^5 := hL.trans (le_self_pow₀ (by linarith) (by decide))
  have hp : (S.card:ℝ) ≤ 2*(live t i).card := by
    change (V.card:ℝ)*(log ↑(4*t:ℕ))^5 ≤ S.card at hb
    linarith only [hb,hm,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) V.card)]
  refine ⟨hb,?_⟩
  change ((4*t:ℕ):ℝ) ≤ 8*(S.card:ℝ)*(log ↑(4*t:ℕ))^2 at ha
  have h4 : ((4*t:ℕ):ℝ) = 4*t := by norm_cast
  linarith only [ha,h4,mul_le_mul_of_nonneg_right hp (sq_nonneg (log ↑(4*t:ℕ)))]

lemma live_info (hp : p∈live t i) :
    Pair (2*i) p ∧ Mid (2*i) p ∧
    AllBands (4*t/64) 4 (2*log ↑(4*t:ℕ)) p (2*i-p) := by
  obtain ⟨hh,hb⟩ := mem_sdiff.mp hp
  obtain ⟨ha,hc⟩ := mem_filter.mp hh
  exact ⟨label_mem.mp ha,hc,by_contra fun h => hb (mem_filter.mpr ⟨hh,h⟩)⟩

#print axioms sparse_holes'
#print axioms full_event
#print axioms live_info
end
end Barycenter.ExactFlow
