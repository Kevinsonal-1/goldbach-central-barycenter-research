import MaskWide
import MaskThreshold
import MaskRect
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
lemma bridge_upper (h : Sharp t b z v) (hb : Board t u F)
    (hd : ‖∑ x∈F,∑ q∈Triple.segment t u,
      fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤ hitPrice t (a+16)) :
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
  refine (le_abs_self _).trans (hs.trans (add_le_add (hd.trans (residual_price h.big le_rfl)) ?_))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx => hits_sharp (hb x hx).1 h).trans_eq ?_)
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl


lemma bridge_total (hab : a ≤ b) (ht : 20 ≤ t) (hlog : log t ≤ (z:ℝ)) (h : Sharp t b z v) (hb : Board t (11*t) F)
    (hd : ‖∑ x∈F,∑ q∈Triple.segment t (11*t),
      fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤ hitPrice t (a+16))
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
    ((bridge_upper h hb hd).trans (add_le_add hh' ?_)) ((lower_tolerance h.big hab).trans hh'))
  exact mul_le_mul_of_nonneg_right (add_le_add_right hv _) (by positivity)


/-- Large sieve parameter b and small density exponent a can be chosen independently. -/
lemma wide_rectangles (a b : ℕ) (hab : a ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop,
    (∀ v k : ℕ, Level (8192*t) v k (8*b+400) →
      score Q t v ≤ (t:ℝ)^2 * (scaleD t (a+16))^2) →
    Rectangles Q t a := by
  filter_upwards [wide_sharp b,eventually_ge_atTop (20:ℕ)]
    with t hh ht Q h M hM P hP e he j hj hb hf
  obtain ⟨z,v,k,hv,hlog,hs⟩ := hh
  exact bridge_total hab ht hlog hs hb (shift_cost hs.hz.1 hM hP he hj (h v k hv) z) hf

def CubeData (Q : ℕ → Prop) (t v d : ℕ) : Prop :=
    ∃ (N : ℕ) (X : ℝ), N ≤ 512*t ∧ X ≤ (1/(log t)^d)^8*(N:ℝ)^4 ∧
      score Q t v ^ 2 ≤ 96*(t:ℝ)^5*N*Real.sqrt X

theorem cube_rectangles (a b : ℕ) (hab : a ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop,
    (∀ v k : ℕ, Level (8192*t) v k (8*b+400) → CubeData Q t v (a+16)) →
    Rectangles Q t a := by
  filter_upwards [wide_rectangles a b hab,eventually_ge_atTop (2:ℕ)] with t h ht Q hQ
  refine h Q ?_
  intro v k hk
  obtain ⟨N,X,hN,hX,hS⟩ := hQ v k hk
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  exact small_score ht hN (by positivity : 0 ≤ 1/(log t)^(a+16))
    (div_mul_cancel₀ _ (by positivity)).le hX hS

#print axioms bridge_total
#print axioms wide_rectangles
#print axioms cube_rectangles
end
end Barycenter.ShiftMatrix
