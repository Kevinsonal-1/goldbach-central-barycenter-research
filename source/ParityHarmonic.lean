-- Uniform upper bound on the possible reciprocal factor mass.
import ParityEnergy
import AnalyticNumberTheory.PrimeDistribution.Chebyshev
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


open AnalyticNumberTheory.PrimeDistribution

def drift := 12*(1 + 4*mertensOneBound) + log 20

lemma drift_positive : 0 < drift := by
  have h := mertensOneBound_pos
  have hp : 0 < log 20 := log_pos (by norm_num)
  unfold drift
  positivity

lemma support_interval {a b : ℕ} (ha : a.Prime) (hab : a ≤ b)
    (hl : ∀ l∈smallPrimes t m,a ≤ l ∧ l ≤ b) :
    harmonic t m ≤ (1/(a:ℝ)) +
      ((log (log b) - log (log a)) + 4*mertensOneBound / log a) := by
  have h₁ : smallPrimes t m ⊆ insert a (b.primesLE \ a.primesLE) := by
    intro l h
    obtain ⟨hx,hy⟩ := hl l h
    have hp := (small_info h).1
    by_cases he : l=a
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hy,hp⟩,
      fun hh => he (le_antisymm (Nat.mem_primesLE.mp hh).1 hx)⟩))
  have he : a ∉ b.primesLE \ a.primesLE :=
    fun h => (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨le_rfl,ha⟩)
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=fun l : ℕ => (l:ℝ)⁻¹) h₁
    (fun _ _ _ => by positivity)
  rw [sum_insert he,sum_sdiff_eq_sub (Nat.primesLE_mono hab)] at h₂
  have h₃ := (abs_le.mp (abs_mertens_two_sub_le
    (by exact_mod_cast ha.two_le : (2:ℝ) ≤ a))).1
  have h₄ := (abs_le.mp (abs_mertens_two_sub_le
    (by exact_mod_cast ha.two_le.trans hab : (2:ℝ) ≤ b))).2
  rw [Nat.floor_natCast] at h₃ h₄
  have hm := mertensOneBound_pos
  have hp := ha.pos
  have hl₀ := Real.log_pos (show (1:ℝ)<a by exact_mod_cast ha.one_lt)
  have h₅ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*mertensOneBound) hl₀
    (log_le_log (by positivity) (Nat.cast_le.mpr hab))
  simp only [harmonic,one_div]
  refine h₂.trans ?_
  rw [show 4*mertensOneBound/log a = 2*(2*mertensOneBound/log a) by ring]
  linarith only [h₃,h₄,h₅]

lemma logarithm_band {a b : ℕ} (ht : 2 ≤ t) (ha : a.Prime) (hb : b.Prime)
    (ha' : t < a^12) (hb' : b*b ≤ 20*t) :
    log (log b) - log (log a) ≤ log 6 + log 20/log t := by
  have h₁ : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have h₂ : 0 < log a := log_pos (by exact_mod_cast ha.one_lt)
  have h₃ : 0 < log b := log_pos (by exact_mod_cast hb.one_lt)
  have ht' : 0 < t := by omega
  have hp := log_pos (show (1:ℝ)<20 by norm_num)
  have hx := log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast ha'.le : (t:ℝ) ≤ (a:ℝ)^12)
  have hbp := hb.pos
  have hy := log_le_log (by positivity : 0 < (b:ℝ)*(b:ℝ))
    (by exact_mod_cast hb' : (b:ℝ)*b ≤ 20*t)
  rw [log_pow,Nat.cast_ofNat] at hx
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hy
  have h₄ : log b/(6*log a) - 1 ≤ log 20/log t := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,one_mul]
    have hv := mul_le_mul_of_nonneg_left hx (show 0 ≤ log 20 / log t by positivity)
    rw [div_mul_cancel₀ _ h₁.ne'] at hv
    linarith only [hx,hy,hv]
  have h₅ := (log_le_sub_one_of_pos (by positivity : 0 < log b/(6*log a))).trans h₄
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h₅
  linarith only [h₅]

theorem harmonic_budget (ht : 2 ≤ t) (hm : m ≤ 20*t) :
    harmonic t m ≤ log 6 + drift / log t := by
  have h₁ : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have h₂ : 0 < log 6 := log_pos (by norm_num)
  have h₃ := drift_positive
  rcases (smallPrimes t m).eq_empty_or_nonempty with h₀|h₀
  · rw [harmonic,h₀,sum_empty]
    positivity
  let a := (smallPrimes t m).min' h₀
  let b := (smallPrimes t m).max' h₀
  have ha : a∈smallPrimes t m := min'_mem _ _
  have hb : b∈smallPrimes t m := max'_mem _ _
  have h := support_interval (small_info ha).1 (le_max' _ _ ha)
    (fun l hl => ⟨min'_le _ _ hl,le_max' _ _ hl⟩)
  obtain ⟨hpa,_,ha'⟩ := small_info ha
  obtain ⟨hpb,hb',_⟩ := small_info hb
  have h₄ := logarithm_band ht hpa hpb ha' ((Nat.le_sqrt.mp hb').trans hm)
  have ht' : 0 < t := by omega
  have hx := log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast ha'.le : (t:ℝ) ≤ (a:ℝ)^12)
  rw [log_pow,Nat.cast_ofNat] at hx
  have h₅ : 0 < log a := log_pos (by exact_mod_cast hpa.one_lt)
  have hv : 1/(a:ℝ) ≤ 1/log a := by
    have ha₀ := hpa.pos
    exact one_div_le_one_div_of_le h₅ ((log_le_sub_one_of_pos (by positivity : 0<(a:ℝ))).trans
      (sub_le_self _ zero_le_one))
  have hM := mertensOneBound_pos
  have h₆ : (1+4*mertensOneBound)/log a ≤ 12*(1+4*mertensOneBound)/log t := by
    rw [div_le_div_iff₀ h₅ h₁]
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+4*mertensOneBound)]
  rw [add_div] at h₆
  unfold drift
  rw [add_div]
  linarith only [h,h₄,hv,h₆]

#print axioms harmonic_budget
end
end Barycenter.Parity
