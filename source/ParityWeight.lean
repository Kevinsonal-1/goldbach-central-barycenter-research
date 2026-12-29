-- The reciprocal load of the fourth-cofactor weight is bounded by log 11 + O(1/log t).
import ParityAbel
import ParityCapacity
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


def cofactorWeight (m l : ℕ) := (l:ℝ) * ((log m-log l) / log m)
def cofactorMass (t m : ℕ) := ∑ l∈smallPrimes t m,1/cofactorWeight m l
def cofactorDrift := drift + log 20 + 2*tailCost

lemma cofactorDrift_pos : 0 < cofactorDrift := by
  have h := drift_positive
  have h₁ := tailCost_pos
  have h₂ : 0 < log 20 := log_pos (by norm_num)
  unfold cofactorDrift
  positivity

lemma cofactor_window (ht : 2 ≤ t) (hl : t ≤ m) (hu : m ≤ 20*t) :
    window (smallPrimes t m) ((log m-log 20)/12) (log m/2) := by
  have h₀ : 0 < t := by omega
  have h₁ : 0 < m := by omega
  have hm := log_le_log (by positivity : 0 < (m:ℝ)) (by exact_mod_cast hu : (m:ℝ) ≤ 20*t)
  rw [log_mul (by positivity) (by positivity)] at hm
  intro l hh
  obtain ⟨hp,hb,ha⟩ := small_info hh
  have h₂ := hp.pos
  have hx := log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast ha.le : (t:ℝ) ≤ (l:ℝ)^12)
  have hy := log_le_log (by positivity : 0 < (l:ℝ)^2)
    (by exact_mod_cast Nat.le_sqrt'.mp hb : (l:ℝ)^2 ≤ m)
  rw [log_pow,Nat.cast_ofNat] at hx hy
  exact ⟨hp,by linarith only [hx,hm],by linarith only [hy]⟩

lemma weight_info {l : ℕ} (ht : 2 ≤ t) (hl : t ≤ m) (hu : m ≤ 20*t)
    (h : l∈smallPrimes t m) :
    0 < cofactorWeight m l ∧ cofactorWeight m l ≤ m.sqrt ∧
      1/cofactorWeight m l = 1/(l:ℝ) + charge l * slope (log m) (log l) := by
  obtain ⟨hp,_,h₁⟩ := cofactor_window ht hl hu _ h
  have h₂ : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have h₃ : 0 < log m-log l := by linarith only [h₁,h₂]
  have h₄ := hp.pos
  unfold cofactorWeight charge slope
  refine ⟨by positivity,?_,?_⟩
  · exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      ((div_le_one h₂).mpr (sub_le_self _ (log_natCast_nonneg _)))).trans
      (Nat.cast_le.mpr (small_info h).2.1)
  field_simp
  ring

lemma cofactor_integral {L : ℝ} (hp : 0 < L) :
    log (L-(L-log 20)/12)-log (L-L/2) ≤ log (11/6) + (log 20)/L := by
  have hx : 0 < log 20 := log_pos (by norm_num)
  have ha : 0 < L-(L-log 20)/12 := by linarith
  have hb : 0 < L-L/2 := by linarith
  have hh := log_le_sub_one_of_pos (by positivity :
    0 < (L-(L-log 20)/12)/(L-L/2)/(11/6))
  rw [log_div (by positivity) (by positivity),log_div ha.ne' hb.ne'] at hh
  have he : (L-(L-log 20)/12)/(L-L/2)/(11/6) - 1 = (log 20)/L/11 := by
    field_simp
    ring
  linarith only [hh,he,div_pos hx hp]

theorem cofactor_budget (ht : 2 ≤ t) (hl : t ≤ m) (hu : m ≤ 20*t) :
    cofactorMass t m ≤ log 11 + cofactorDrift / log t := by
  have ha : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have h₀ : 0 < t := by omega
  have hb := log_le_log (by positivity : 0 < (t:ℝ)) (Nat.cast_le.mpr hl)
  have hp := ha.trans_le hb
  have hx : 0 < log 20 := log_pos (by norm_num)
  have h₁ := abel_window (smallPrimes t m) (cofactor_window ht hl hu)
    (by linarith only [hp,hx]) (show log m/2 < log m by linarith only [hp])
  have he : cofactorMass t m = harmonic t m +
      ∑ l∈smallPrimes t m,charge l * slope (log m) (log l) := by
    rw [cofactorMass,harmonic,←sum_add_distrib]
    exact sum_congr rfl (fun _ h => (weight_info ht hl hu h).2.2)
  have h₂ : tailCost/(log m-log m/2) = 2*tailCost/log m := by
    have hh : 0 < log m-log m/2 := by linarith
    field_simp
    ring
  have h₃ := div_le_div_of_nonneg_left hx.le ha hb
  have h₄ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) tailCost_pos.le) ha hb
  have h₅ : log (11/6) = log 11 - log 6 := log_div (by norm_num) (by norm_num)
  rw [he,cofactorDrift,add_div,add_div]
  linarith only [h₁,h₂,h₃,h₄,h₅,cofactor_integral hp,harmonic_budget ht hu]

lemma log_eleven : log 11 ≤ 2.399 := by
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33/32)
  rw [show (33:ℝ)/32=11*3/2^5 by norm_num,log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat] at hh
  linarith only [hh,Real.log_two_lt_d9,Real.log_three_gt_d9]

theorem cofactor_small : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, t ≤ m → m ≤ 20*t →
    cofactorMass t m ≤ 2.4 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop (1000 * cofactorDrift),eventually_ge_atTop (2:ℕ)]
    with t h ht m hl hm
  change 1000 * cofactorDrift ≤ log t at h
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hx : cofactorDrift / log t ≤ 0.001 := (div_le_iff₀ hp).mpr (by linarith only [h])
  exact (cofactor_budget ht hl hm).trans (by linarith only [hx,log_eleven])

#print axioms cofactor_window
#print axioms weight_info
#print axioms cofactor_integral
#print axioms cofactor_budget
#print axioms cofactor_small
end
end Barycenter.Parity
