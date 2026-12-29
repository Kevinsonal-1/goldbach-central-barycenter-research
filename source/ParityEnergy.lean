-- Off-diagonal criterion. No bound on this energy is postulated as an axiom.
import ParityClasses
import ParityPoint
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


/-- The reciprocal mass of possible smaller prime factors of a composite fourth entry. -/
def harmonic (t m : ℕ) := ∑ l∈smallPrimes t m,1/(l:ℝ)

/-- Weighted number of ordered pairs of distinct labels in a shared congruence class. -/
def collision (t m y : ℕ) := ∑ l∈smallPrimes t m,
  (l:ℝ)*((bucket t m y l).offDiag.card:ℝ)

def control (t m y : ℕ) :=
  harmonic t m * (collision t m y + (m.sqrt:ℝ) * T t m y)

lemma semis_nonneg (t m y : ℕ) : 0 ≤ semis t m y :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma semis_le (t m y : ℕ) : semis t m y ≤ T t m y := by
  rw [←prime_plus_semi t m y]
  exact le_add_of_nonneg_left (by positivity)

lemma exact_quadratic (t m y : ℕ) :
    (semis t m y)^2 ≤ harmonic t m *
      ∑ l∈smallPrimes t m,(l:ℝ)*(hits t m y l)^2 := by
  unfold semis harmonic
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => by positivity) (fun l _ => by positivity)
  intro l hl
  have hp : 0 < (l:ℝ) := by exact_mod_cast (small_info hl).1.pos
  rw [←mul_assoc,one_div,inv_mul_cancel₀ hp.ne',one_mul]

lemma offdiag_split (B : Finset ℕ) : (B.card:ℝ)^2 = B.offDiag.card + (B.card:ℝ) := by
  have h : B.card ≤ B.card * B.card := Nat.le_mul_self _
  rw [offDiag_card,Nat.cast_sub h,Nat.cast_mul,sq,sub_add_cancel]

lemma offdiag_bound (t m y : ℕ) :
    (∑ l∈smallPrimes t m,(l:ℝ)*(hits t m y l)^2) ≤
      collision t m y + (m.sqrt:ℝ) * T t m y := by
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left (semis_le t m y) (Nat.cast_nonneg (α:=ℝ) m.sqrt))
      (collision t m y))
  rw [collision,semis,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro l hl
  unfold hits
  rw [offdiag_split,mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small_info hl).2.1)
    (by positivity)) _

theorem offdiag_inequality (t m y : ℕ) :
    (T t m y - ((trueSet t m y).card:ℝ))^2 ≤ control t m y := by
  rw [←prime_plus_semi t m y,add_sub_cancel_left]
  exact (exact_quadratic t m y).trans (mul_le_mul_of_nonneg_left (offdiag_bound t m y)
    (sum_nonneg fun _ _ => by positivity))

theorem gap_of_collision (h : control t m y < (T t m y)^2) : S t m y < T t m y := by
  by_contra! hn
  have hh : ((trueSet t m y).card:ℝ) = 0 := by
    linarith only [hn,identity t m y,Nat.cast_nonneg (α:=ℝ) (trueSet t m y).card]
  have he := offdiag_inequality t m y
  rw [hh,sub_zero] at he
  exact h.not_ge he

theorem count_of_collision {δ : ℝ} (hδ : δ≤1)
    (h : control t m y ≤ ((1-δ)*T t m y)^2) :
    δ*T t m y ≤ ((trueSet t m y).card:ℝ) := by
  have hl : 0 ≤ (1-δ)*T t m y := mul_nonneg (sub_nonneg.mpr hδ) (Nat.cast_nonneg _)
  have hh := le_of_pow_le_pow_left₀ (by decide : 2≠(0:ℕ)) hl ((offdiag_inequality t m y).trans h)
  linarith only [hh]

theorem failure_obstruction (h : ¬Child n e p) (hd : Nat.dist y (4*p+2*e) ≤ 6) (t : ℕ) :
    (T t (2*n+2*e) y)^2 ≤ control t (2*n+2*e) y :=
  le_of_not_gt (fun hv => h (child_of_gap (gap_of_collision hv) hd))

#print axioms exact_quadratic
#print axioms offdiag_inequality
#print axioms gap_of_collision
#print axioms count_of_collision
#print axioms failure_obstruction
end
end Barycenter.Parity
