import PrimeParents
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

def rows (t : ℕ) := Icc (8*t) (9*t)
def columns (t : ℕ) := Icc (4*t) (6*t)
def shifts (t : ℕ) := Icc (10*t) (13*t)
def support (Q : ℕ → Prop) (n p : ℕ) := n < 2*p ∧ Q (n-p)

def K (Q : ℕ → Prop) (v h n p : ℕ) : ℂ :=
  if support Q n p then (rwgt v.primesLE - pwgt v) (2*n+h-4*p) else 0

def corr (Q : ℕ → Prop) (t v h n r : ℕ) :=
  ∑ p∈columns t, K Q v h n p * conj (K Q v h r p)
def rowCost (Q : ℕ → Prop) (t v h : ℕ) :=
  ∑ n∈rows t, ∑ r∈rows t, ‖corr Q t v h n r‖
def score (Q : ℕ → Prop) (t v : ℕ) := ∑ h∈shifts t,rowCost Q t v h

def lineSum (Q : ℕ → Prop) (t v h : ℕ) (F : ℕ → ℂ) (p : ℕ) :=
  ∑ n∈rows t,F n * K Q v h n p
def bill (Q : ℕ → Prop) (t v h : ℕ) (F G : ℕ → ℂ) :=
  ∑ p∈columns t,G p * lineSum Q t v h F p

lemma rowCost_nonneg (Q : ℕ → Prop) (t v h : ℕ) : 0 ≤ rowCost Q t v h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

lemma square_expand (Q : ℕ → Prop) (t v h : ℕ) (F : ℕ → ℂ) :
    ((∑ p∈columns t, ‖lineSum Q t v h F p‖^2:ℝ):ℂ) =
      ∑ n∈rows t,∑ r∈rows t,F n * conj (F r) * corr Q t v h n r := by
  rw [Complex.ofReal_sum]
  have hp (p : ℕ) :
      ((‖lineSum Q t v h F p‖^2:ℝ):ℂ) =
      ∑ n∈rows t,∑ r∈rows t,F n * conj (F r) *
        (K Q v h n p * conj (K Q v h r p)) := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    unfold lineSum
    rw [map_sum,sum_mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
    rw [map_mul]
    ring
  simp_rw [hp]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  simp only [corr,mul_sum]

lemma line_bound {F : ℕ → ℂ} {L : ℝ} (hF : ∀ n∈rows t, ‖F n‖ ≤ L)
    (Q : ℕ → Prop) (v h : ℕ) :
    ∑ p∈columns t, ‖lineSum Q t v h F p‖^2 ≤ L^2 * rowCost Q t v h := by
  have he := congrArg norm (square_expand Q t v h F)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
  rw [he,rowCost,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  rw [norm_mul,norm_mul,RCLike.norm_conj,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hF n hn) (hF r hr)
    (norm_nonneg _) ((norm_nonneg _).trans (hF n hn))) (norm_nonneg _)

lemma bill_bound {F G : ℕ → ℂ} {L : ℝ} (ht : 1 ≤ t)
    (hF : ∀ n∈rows t, ‖F n‖ ≤ L) (hG : ∀ p∈columns t, ‖G p‖ ≤ L)
    (Q : ℕ → Prop) (v h : ℕ) :
    ‖bill Q t v h F G‖^2 ≤ 3*(t:ℝ) * L^4 * rowCost Q t v h := by
  have hc : ((columns t).card:ℝ) ≤ 3*t :=
    by exact_mod_cast (show (columns t).card ≤ 3*t by rw [columns,Nat.card_Icc];omega)
  have hh : ∑ p∈columns t, ‖G p‖^2 ≤ 3*t*L^2 := by
    refine (sum_le_sum (fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hG p hp) 2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  unfold bill
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact (mul_le_mul hh (line_bound hF Q v h) (by positivity)
    (by positivity)).trans_eq (by ring)

#print axioms square_expand
#print axioms bill_bound
end
end Barycenter.ShiftMatrix
