import BiasDensity
import ExactOrder
namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}


def epsilon := fraction/2
def ratio := amount/(2*Sextet.markov epsilon)
lemma eps_pos : 0 < epsilon := div_pos fraction_pos (by norm_num)
lemma mark_pos : 0 < Sextet.markov epsilon := by
  have h := Sextet.major_pos
  have he := eps_pos
  unfold Sextet.markov
  positivity
lemma ratio_pos : 0 < ratio := div_pos amount_pos (mul_pos (by norm_num) mark_pos)

lemma bound_algebra {a b v l x z : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hq : a*v ≤ 4*x*l) (hu : z*l ≤ b*v) :
    (a/(2*b))*z ≤ 2*x := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hl
  linarith only [mul_le_mul_of_nonneg_left hu ha.le, mul_le_mul_of_nonneg_left hq hb.le]

def gap (t n p e : ℕ) :=
  let m := 2*n+2*e
  let y := 4*p+2*e
  S t m y ≤ (1-ratio)*T t m y ∧
  amount*t ≤ 4*((trueSet t m y).card:ℝ)*(log t)^4

theorem bias : ∀ᶠ t : ℕ in atTop, ∃ D ⊆ Triple.actual t,
    epsilon*(Triple.actual t).card ≤ (D.card:ℝ) ∧
    ∀ x∈D, x.2 ≠ x.1-x.2 ∧ ∀ e : ℕ, e≤1 → gap t x.1 x.2 e := by
  filter_upwards [cells_fraction,Sextet.typical eps_pos,eventually_ge_atTop (32768:ℕ)]
    with t hc hh ht
  obtain ⟨E,he,hE⟩ := hh
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have ha : (cells t) ⊆ Triple.actual t := fun x h => (cell_data ht h).1
  refine ⟨cells t \ E,(sdiff_subset).trans ha,?_,fun x hx => ?_⟩
  · have h₀ : ((cells t).card:ℝ) ≤ ((cells t \ E).card:ℝ)+E.card := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=cells t) (t:=E)
    unfold epsilon at *
    linarith only [hc,he,h₀]
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  obtain ⟨h₃,h₄,h₅⟩ := cell_data ht h₁
  refine ⟨h₄,fun e he' => ?_⟩
  let m := 2*x.1+2*e
  let y := 4*x.2+2*e
  have hu : T t m y*(log t)^4 ≤ Sextet.markov epsilon*t := by
    have h := (hE x h₃ h₂ e 3 he' (by decide)).1
    unfold Sextet.choices at h
    rw [show 4*x.2+2*e+2*3-6=4*x.2+2*e by omega] at h
    exact h
  have hq : amount*t ≤ 4*((trueSet t m y).card:ℝ)*(log t)^4 := h₅ e he'
  have hh' := bound_algebra amount_pos mark_pos (by positivity) hq hu
  change ratio*T t m y ≤ 2*((trueSet t m y).card:ℝ) at hh'
  refine ⟨?_,hq⟩
  change S t m y ≤ (1-ratio)*T t m y
  linarith only [hh',Parity.identity t m y]

#print axioms eps_pos
#print axioms ratio_pos
#print axioms bias
end
end Barycenter.Bias
