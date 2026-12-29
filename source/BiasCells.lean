import JointOverlap
import ParityCore

namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}


def scale (t : ℕ) := t/4+1
def amount := quota (bound 8)
def cells (t : ℕ) := (truePairs (scale t) amount).image Overlap.join

lemma amount_pos : 0 < amount := quota_pos (bound_one 8)

lemma in_band (ht : 32768 ≤ t) (hp : p∈Diagonal.slice (scale t))
    (hs : s∈Diagonal.slice (scale t)) : (p+s,p)∈Triple.actual t := by
  have ha := mem_Ioc.mp (mem_filter.mp hp).1
  have hb := mem_Ioc.mp (mem_filter.mp hs).1
  obtain ⟨_,he,hp',hm⟩ := Overlap.actual (by unfold scale;omega) hp hs
  unfold scale at ha hb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ico.mpr ⟨by dsimp;omega,by dsimp;omega⟩,mem_range.mpr (by dsimp;omega)⟩,hm⟩,he,hp'⟩

lemma all_exact (_ht : 32768 ≤ t) (hp : p∈Diagonal.slice (scale t))
    (hs : s∈Diagonal.slice (scale t)) (e : ℕ) :
    exactLabels (p+s) p e ⊆ trueSet t (2*(p+s)+2*e) (4*p+2*e) := by
  have ha := mem_Ioc.mp (mem_filter.mp hp).1
  have hb := mem_Ioc.mp (mem_filter.mp hs).1
  unfold scale at ha hb
  intro q hq
  obtain ⟨h,hc,r,hr,hd,hy⟩ := exact_ok hq
  have hv : (4*p+2*e)-q=r := by omega
  have hl : t < 2*(p+s)+2*e-r := by unfold Mid at hc;omega
  have hx := strict_prime hr.2.2 (hl.trans_le (Nat.le_self_pow (by decide : (12:ℕ)≠0) _))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h.1,r,h,hr.1,hr.2.1,hd,hc,hy,hx⟩,?_⟩
  unfold Parity.fourth
  rw [hv]
  exact hr.2.2

lemma cell_data (ht : 32768 ≤ t) {x : ℕ × ℕ} (h : x∈cells t) :
    x∈Triple.actual t ∧ x.2≠x.1-x.2 ∧ ∀ e : ℕ, e≤1 →
      amount*t ≤ 4*((trueSet t (2*x.1+2*e) (4*x.2+2*e)).card:ℝ)*(log t)^4 := by
  obtain ⟨⟨p,s⟩,hh,rfl⟩ := mem_image.mp h
  obtain ⟨hy,hg⟩ := mem_filter.mp hh
  obtain ⟨hp,hs⟩ := mem_product.mp hy
  have hp' := source_slice _ hp
  have hs' := source_slice _ hs
  refine ⟨in_band ht hp' hs',?_,fun e he => ?_⟩
  · change p≠p+s-p
    rw [Nat.add_sub_cancel_left]
    exact hg.1
  have hk := good_exact hp' hs' hg e he
  have hm : scale t ≤ t := by unfold scale;omega
  have hx : (t:ℝ) ≤ 4*scale t := by
    exact_mod_cast (show t ≤ 4*scale t by unfold scale;omega)
  have hz : 0<scale t := by unfold scale;omega
  have hh' := log_le_log (by positivity) (Nat.cast_le.mpr hm : (scale t:ℝ) ≤ t)
  have hv := hk.trans (mul_le_mul (Nat.cast_le.mpr (card_le_card (all_exact ht hp' hs' e)))
    (pow_le_pow_left₀ (log_natCast_nonneg _) hh' 4) (by positivity) (by positivity))
  change amount*t ≤ 4*((trueSet t (2*(p+s)+2*e) (4*p+2*e)).card:ℝ)*(log t)^4
  linarith only [hv,mul_le_mul_of_nonneg_left hx amount_pos.le]

#print axioms cell_data
end
end Barycenter.Bias
