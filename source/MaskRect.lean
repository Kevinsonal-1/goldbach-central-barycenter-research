import MaskLevels
import MaskShift
import RankPrime
import BoostRect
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

variable {F : Finset (ℕ × ℕ)}

lemma mask_upper (h : Sharp t a z v) (hb : Board t u F)
    (hd : ‖∑ x∈F,∑ q∈Triple.segment t u,
      fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤ hitPrice t (B a)) :
    ∑ x∈F,(trueMass u t x.1 x.2 z).val v.primesLE ∅ ≤
      toler t a + (picked F t u + (F.card:ℝ))*(600*(4*log t)^4/(log z)^4) := by
  let W (f : ℕ → ℂ) := ∑ x∈F,∑ q∈Triple.segment t u, fourW z x.1 x.2 q f
  have hh : ((∑ x∈F,(trueMass u t x.1 x.2 z).val v.primesLE ∅ : ℝ):ℂ) =
      W (rwgt v.primesLE - pwgt v) + W (pwgt v) := by
    unfold W
    rw [Complex.ofReal_sum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [rough_eq (hb x hx).1,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [fourW,Pi.sub_apply,mul_sub,sub_add_cancel]
  have hs := norm_add_le (W (rwgt v.primesLE - pwgt v)) (W (pwgt v))
  rw [← hh,Complex.norm_real,Real.norm_eq_abs] at hs
  refine (le_abs_self _).trans (hs.trans (add_le_add (hd.trans (budget_high h.big)) ?_))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx => hits_sharp (hb x hx).1 h).trans_eq ?_)
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl

open RowEight.Boost

def weight (F : Finset (ℕ × ℕ)) := ∑ x∈F,power x.1

lemma weight_bound (F : Finset (ℕ × ℕ)) :
    (F.card:ℝ) ≤ weight F := by
  have h := sum_le_sum (s:=F) (fun x _ => power_one x.1)
  simpa only [weight,sum_const,nsmul_eq_mul,mul_one] using h

lemma mask_lower (h : Levels t a z v) (ht : 20 ≤ t) (hl : log t ≤ (z:ℝ))
    (hb : Board t u F) (hu : t ≤ u) (hu' : u ≤ 12*t) :
    weight F * lossMain t z ≤
    (∑ x∈F,(trueMass u t x.1 x.2 z).val v.primesLE ∅) + toler t a := by
  have h₀ := sum_le_sum (s:=F) fun x hx =>
    boosted_true (hb x hx).1 (hb x hx).2 h.hz.2.2.1 h.hc (Nat.primesLE_mono h.hi)
      (by have := h.hv.2.2.1;omega : 2 ≤ v) (Subset.refl _) le_rfl
  rw [← sum_div,← sum_mul,sum_add_distrib] at h₀
  refine le_trans ?_ (h₀.trans (add_le_add_right
    ((total_budget h.hz hu hu' h.he _ hb.in_grid).trans (budget_low h h.big)) _))
  unfold lossMain weight
  rw [←mul_div_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  exact sum_le_sum (fun x hx => power_cap ht h.hz.2.2.1 hl (hb x hx).1)


lemma mask_total (ht : 20 ≤ t) (hlog : log t ≤ (z:ℝ)) (h : Sharp t a z v) (hb : Board t (11*t) F)
    (hd : ‖∑ x∈F,∑ q∈Triple.segment t (11*t),
      fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤ hitPrice t (B a))
    (hf : (t:ℝ)^2 ≤ (F.card:ℝ)*(log t)^a) :
    weight F*t ≤ 2000000000*(log t)^4*picked F t (11*t) := by
  have hl : 0 < log t := by linarith only [h.big.h₁]
  have hz := h.hz.2.2.1
  have hz₀ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hz' : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) _).trans h.hz.2.2.2.1
  have hz₁ := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hz' : (z:ℝ) ≤ t)
  have hh : toler t a ≤ (F.card:ℝ)*t/(log t)^12 := by
    unfold toler
    rw [pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (t:ℝ)*(log t)^12)]
  have hv := weight_bound F
  have hh' := hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg t)) (by positivity))
  refine sharp_economy h.big.h₁ h.big.h₄ hz₀ hz₁ ((Nat.cast_nonneg _).trans hv) ?_
  refine (mask_lower h.toLevels ht hlog hb (by omega) (by omega)).trans (add_le_add
    ((mask_upper h hb hd).trans (add_le_add hh' ?_)) hh')
  exact mul_le_mul_of_nonneg_right (add_le_add_right hv _) (by positivity)

def Rectangles (Q : ℕ → Prop) (t a : ℕ) : Prop :=
  ∀ M ⊆ rows t, ∀ P ⊆ columns t, ∀ e : ℕ, e ≤ 1 → ∀ j : ℕ, j ≤ 6 →
    Board t (11*t) (cells Q M P e j) →
    (t:ℝ)^2 ≤ ((cells Q M P e j).card:ℝ)*(log t)^a →
    weight (cells Q M P e j)*t ≤
      2000000000*(log t)^4*picked (cells Q M P e j) t (11*t)

theorem masked_rectangles (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop, Forecast Q t a → Rectangles Q t a := by
  filter_upwards [window_levels a,eventually_ge_atTop (20:ℕ)] with t hh ht Q h M hM P hP e he j hj hb hf
  obtain ⟨z,v,h₁,h₂,hlog,hv⟩ := hh
  exact mask_total ht hlog hv hb (shift_cost hv.hz.1 hM hP he hj (h v h₁ h₂) z) hf

#print axioms mask_total
#print axioms masked_rectangles
end
end Barycenter.ShiftMatrix
