import BiasGap
namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}

variable {ε δ : ℝ} {E : Finset (ℕ × ℕ)}

def pool (t : ℕ) := Diagonal.slice (scale t)
def loss (t : ℕ) (E : Finset (ℕ × ℕ)) (p : ℕ) :=
  (pool t).filter fun s => (p+s,p)∈E
def bad (t : ℕ) (E : Finset (ℕ × ℕ)) (δ : ℝ) :=
  (pool t).filter fun p => δ*(pool t).card < ((loss t E p).card:ℝ)

lemma loss_sum (U : Finset ℕ) :
    (∑ p∈U,((loss t E p).card:ℝ)) ≤ E.card := by
  have h : ((U ×ˢ pool t).filter fun y => Overlap.join y ∈ E).card ≤ E.card :=
    card_le_card_of_injOn Overlap.join (fun _ hh => (mem_filter.mp hh).2) join_inj.injOn
  rw [Finset.card_filter,Finset.sum_product] at h
  simp only [Overlap.join] at h
  exact_mod_cast (show ∑ p∈U,(loss t E p).card ≤ E.card by
    simp only [loss,card_filter];exact h)

def volume := 256 * upper
lemma volume_pos : 0 < volume := mul_pos (by norm_num) upper_pos

lemma compare : ∀ᶠ t : ℕ in atTop,
    0 < (pool t).card ∧ ((Triple.actual t).card:ℝ) ≤ volume*((pool t).card:ℝ)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp slice_scale
  filter_upwards [eventually_ge_atTop (4*M+4)] with t ht
  have hm : M ≤ scale t := by unfold scale;omega
  have hz : 0 < scale t := by unfold scale;omega
  have hl := log_pos (show (1:ℝ)<t by exact_mod_cast (show 1<t by omega))
  have hk : (scale t:ℝ) ≤ 4*(pool t).card * log (scale t) := hM _ hm
  have hq : (t:ℝ) ≤ 4*scale t := by
    exact_mod_cast (show t ≤ 4*scale t by unfold scale;omega)
  have hx := log_le_log (by positivity) (show (scale t:ℝ) ≤ t from
    Nat.cast_le.mpr (by unfold scale;omega))
  have he : (t:ℝ) ≤ 16*(pool t).card*log t := by
    linarith only [hq,hk,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) (pool t).card)]
  constructor
  · by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,mul_zero,zero_mul] at he
    exact he.not_gt (Nat.cast_pos.mpr (by omega))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  unfold volume
  linarith only [parent_ceiling (by omega : 4≤t),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t) he 2) upper_pos.le]

lemma bad_bound (hd : 0 < δ) (hv : 0 < ε) (hn : 0 < (pool t).card)
    (ha : ((Triple.actual t).card:ℝ) ≤ volume*((pool t).card:ℝ)^2)
    (he : (E.card:ℝ) ≤ ε*δ/volume*(Triple.actual t).card) :
    ((bad t E δ).card:ℝ) ≤ ε*(pool t).card := by
  have hm : ∑ _∈bad t E δ,δ*(pool t).card ≤ (E.card:ℝ) :=
    (sum_le_sum (fun _ h => (mem_filter.mp h).2.le)).trans (loss_sum _)
  rw [sum_const,nsmul_eq_mul] at hm
  have h₁ := volume_pos
  have h₂ := he.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < δ*(pool t).card by positivity)
  exact hm.trans (h₂.trans_eq (by field_simp))

#print axioms compare
#print axioms bad_bound
end
end Barycenter.Bias
