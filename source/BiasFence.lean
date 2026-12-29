import BiasContinue
namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}

variable {b C D : ℕ} {δ : ℝ}

def obstruct (b C D t p e : ℕ) :=
  (pool t).filter fun s => p+s+e ∈ Shadow.avoid b C D (2*t)

lemma obstruct_bound (b C D : ℕ) (hd : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, ∀ p e : ℕ, ((obstruct b C D t p e).card:ℝ) ≤ δ/4*(pool t).card := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp slice_scale
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Shadow.block_changes 2 b C D)
  filter_upwards [eventually_ge_atTop (4*M+L+4),P2Rows.log_event (128/δ)] with t ht hl p e
  have hu : 128 ≤ δ * log t := by rwa [mul_comm,← div_le_iff₀ hd]
  have ha : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hq : (t:ℝ) ≤ 16*(pool t).card*log t := by
    have hz : 0<scale t := by unfold scale;omega
    have hk : (scale t:ℝ) ≤ 4*(pool t).card * log (scale t) := hM _ (by unfold scale;omega)
    have hx := log_le_log (by positivity) (show (scale t:ℝ) ≤ t from
      Nat.cast_le.mpr (by unfold scale;omega))
    have hv : (t:ℝ) ≤ 4*scale t := by
      exact_mod_cast (show t ≤ 4*scale t by unfold scale;omega)
    linarith only [hv,hk,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) (pool t).card)]
  have hs : (obstruct b C D t p e).card ≤ (Shadow.avoid b C D (2*t)).card :=
    card_le_card_of_injOn (fun s => p+s+e) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => by dsimp at h;omega)
  have hm : log t ≤ log ↑(2*t:ℕ) :=
    log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show t ≤ 2*t by omega))
  have hh := (mul_le_mul (Nat.cast_le.mpr hs) (pow_le_pow_left₀ ha.le hm 2)
    (by positivity) (by positivity)).trans (hL (2*t) (by omega)).1
  push_cast at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  linarith only [hh,hq,mul_le_mul_of_nonneg_right hu
    (show 0 ≤ ((pool t).card:ℝ)*log t by positivity)]

open Shadow in
lemma has_continuation {i : ℕ} (ht : 4 ≤ log t) (h : changeable 2 C D t i) :
    resilient 2 t i := by
  have hx : ∀ M : Mask, allowed M 2 t → ∃ x : Bits, binary x ∧
      ∀ σ : Bits, follows M x σ → healthy t i σ ∧ ∀ p∈labels t i, track t i p σ := by
    intro M hm
    obtain ⟨x,hx,hx'⟩ := h M hm
    refine ⟨x,hx,fun σ hs => ?_⟩
    have hv := hx' σ hs σ (fun k => (hs k).1) (changes.same D σ) i
      (by rw [Nat.dist_self,Nat.cast_zero];exact pow_nonneg (log_natCast_nonneg _) _)
    exact hv.1.2
  obtain ⟨x,hx',hx''⟩ := hx powers (spaced_allowed powers_spaced ht)
  have hh := (hx'' x (fun k => ⟨hx' k,fun _ => rfl⟩)).1 0
  simp only [Shadow.scale,branch,pow_zero,one_mul] at hh
  exact ⟨hh.2.2.2.1,hh.2.2.2.2.1,hx⟩

#print axioms obstruct_bound
#print axioms has_continuation
end
end Barycenter.Bias
