import TenSeries
import TenBinary
import MaskReject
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

open RowEight (inflation inflation_pos)
open AnalyticNumberTheory.AdditiveNumberTheory

def extraRows (t : ℕ) := RowEight.Ten.scarce (6*t) ∪ obstacles Nat.Prime t

lemma weighted_heads (ht : 32 ≤ t) (hn : strip t n)
    (h : n∉RowEight.Ten.scarce (6*t)) :
    goldbachBinarySingularSeries n * t ≤
      16 * (Diagonal.heads (6*t) n).card * (log t)^2 := by
  obtain ⟨h₁,h₂,he⟩ := hn
  have hb : ¬RowEight.Ten.Thin (6*t) n := by
    intro hd
    exact h (mem_filter.mpr ⟨mem_Ioc.mpr (by omega),he,by omega,by omega,hd⟩)
  unfold RowEight.Ten.Thin at hb
  have ha := le_of_not_gt hb
  have hc : ((6*t:ℕ):ℝ) ≤ (t:ℝ)^2 := by
    exact_mod_cast (show 6*t ≤ t^2 by nlinarith)
  have hl := log_le_log (by positivity) hc
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg (6*t)) hl 2)
    (by positivity : 0 ≤ 16*((Diagonal.heads (6*t) n).card:ℝ))
  push_cast at ha hh
  have hp := one_le_goldbachBinarySingularSeries_of_even he (by omega)
  linarith only [ha,hh,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) t),
    Nat.cast_nonneg (α:=ℝ) t]

lemma weighted_block (ht : 32 ≤ t) (hn : strip t n)
    (h : n∉extraRows t) :
    ∃ r∈range 3, (t:ℝ) ≤ 64 * (block Nat.Prime t n r).card * (log t)^2 ∧
      inflation n * t ≤ 64 * inflation 2 * (block Nat.Prime t n r).card * (log t)^2 := by
  have hf : n∉RowEight.Ten.scarce (6*t) := fun hh => h (mem_union_left _ hh)
  obtain ⟨r,hr,hc⟩ := max_block (Q:=Nat.Prime) (fun _ hp => hp) hn
  have hx : goldbachBinarySingularSeries n * t ≤ 64 * (block Nat.Prime t n r).card * (log t)^2 := by
    refine (weighted_heads ht hn hf).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast (show 16*(Diagonal.heads (6*t) n).card ≤ 64*(block Nat.Prime t n r).card by omega)
  have h₂ : 2 ≤ n := by have := hn.1;omega
  have hp := one_le_goldbachBinarySingularSeries_of_even hn.2.2 h₂
  have hs := RowEight.Ten.series_strength h₂ hn.2.2
  refine ⟨r,hr,(le_mul_of_one_le_left (Nat.cast_nonneg _) hp).trans hx,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left hx (inflation_pos 2).le]

lemma extra_bound (A : ℕ) : ∀ᶠ t : ℕ in atTop, Rectangles Nat.Prime t (A+4) →
    ((extraRows t).card:ℝ)*(log t)^A ≤ t := by
  obtain ⟨C,hC⟩ := RowEight.Ten.regular_power (A+1)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hC
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [obstacle_bound (A+1),eventually_ge_atTop (k+2),
    hg.eventually_ge_atTop (6*C+1)] with t hb ht hl h
  have hh := hk (6*t) (by omega)
  have hc := log_le_log (by exact_mod_cast (show 0<t by omega) : 0 < (t:ℝ))
    (by exact_mod_cast (show t ≤ 6*t by omega) : (t:ℝ) ≤ ((6*t:ℕ):ℝ))
  have hs := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg t) hc (A+1))
    (Nat.cast_nonneg _)).trans hh
  have ha : ((extraRows t).card:ℝ) ≤ ((RowEight.Ten.scarce (6*t)).card:ℝ)+
      (obstacles Nat.Prime t).card := by exact_mod_cast (card_union_le _ _)
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  change 6*C+1 ≤ log t at hl
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,←pow_succ]
  rw [Nat.cast_mul,Nat.cast_ofNat] at hs
  linarith only [hb Nat.Prime h,hs,mul_le_mul_of_nonneg_right ha (pow_nonneg hp.le (A+1)),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg t)]

#print axioms weighted_block
#print axioms extra_bound
end
end Barycenter.ShiftMatrix
