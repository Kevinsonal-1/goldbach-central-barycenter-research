import MaskInterval

namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}




def support (Q : ℕ → ℕ → Prop) (n p : ℕ) := Q n p

def K (Q : ℕ → ℕ → Prop) (v h n p : ℕ) : ℂ :=
  if support Q n p then (rwgt v.primesLE - pwgt v) (2*n+h-4*p) else 0

def corr (Q : ℕ → ℕ → Prop) (t v h n r : ℕ) :=
  ∑ p∈columns t, K Q v h n p * conj (K Q v h r p)
def rowCost (Q : ℕ → ℕ → Prop) (t v h : ℕ) :=
  ∑ n∈rows t, ∑ r∈rows t, ‖corr Q t v h n r‖
def score (Q : ℕ → ℕ → Prop) (t v : ℕ) := ∑ h∈shifts t,rowCost Q t v h

def lineSum (Q : ℕ → ℕ → Prop) (t v h : ℕ) (F : ℕ → ℂ) (p : ℕ) :=
  ∑ n∈rows t,F n * K Q v h n p
def bill (Q : ℕ → ℕ → Prop) (t v h : ℕ) (F G : ℕ → ℂ) :=
  ∑ p∈columns t,G p * lineSum Q t v h F p

lemma rowCost_nonneg (Q : ℕ → ℕ → Prop) (t v h : ℕ) : 0 ≤ rowCost Q t v h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

lemma square_expand (Q : ℕ → ℕ → Prop) (t v h : ℕ) (F : ℕ → ℂ) :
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
    (Q : ℕ → ℕ → Prop) (v h : ℕ) :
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
    (Q : ℕ → ℕ → Prop) (v h : ℕ) :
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
end Barycenter.ShiftMatrix.Dense

namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open RowsPrime

def edges (Q : ℕ → ℕ → Prop) (M P : Finset ℕ) :=
  (M ×ˢ P).filter fun x => support Q x.1 x.2

def project (e j : ℕ) (x : ℕ × ℕ) := (2*x.1+2*e, goal e j x.2)

def cells (Q : ℕ → ℕ → Prop) (M P : Finset ℕ) (e j : ℕ) :=
  (edges Q M P).image (project e j)

lemma inj_project (ht : 16 ≤ t) (hP : P ⊆ columns t) (Q : ℕ → ℕ → Prop) (M : Finset ℕ)
    (e j : ℕ) : Set.InjOn (project e j) (edges Q M P : Set (ℕ × ℕ)) := by
  rintro ⟨n,p⟩ hx ⟨r,s⟩ hy h
  have hp : p∈Icc (4*t) (6*t) := hP (mem_product.mp (mem_filter.mp hx).1).2
  have hs : s∈Icc (4*t) (6*t) := hP (mem_product.mp (mem_filter.mp hy).1).2
  have := (mem_Icc.mp hp).1
  have := (mem_Icc.mp hs).1
  simp only [project,goal,Prod.mk.injEq] at h ⊢
  omega

def offset (j q : ℕ) := q+6-2*j

def xx (M : Finset ℕ) (z e q n : ℕ) : ℂ :=
  if n∈M then pwgt z (2*n+2*e-q) else 0

def yy (P : Finset ℕ) (z e j q p : ℕ) : ℂ :=
  if p∈P then pwgt z (goal e j p-q) else 0

lemma bill_eq (hM : M ⊆ rows t) (hP : P ⊆ columns t)
    (Q : ℕ → ℕ → Prop) (v z e j q : ℕ) :
    bill Q t v (offset j q) (xx M z e q) (yy P z e j q) =
      ∑ n∈M,∑ p∈P, pwgt z (goal e j p-q) *
        (pwgt z (2*n+2*e-q) * K Q v (offset j q) n p) := by
  unfold bill lineSum
  rw [sum_comm (s:=M)]
  symm
  apply Eq.trans _ (sum_subset hP (f:=fun p => yy P z e j q p *
    ∑ n∈rows t,xx M z e q n * K Q v (offset j q) n p)
    (fun p _ hp => by simp only [yy,ite_eq_right hp,zero_mul]))
  refine sum_congr rfl fun p hp => ?_
  simp only [yy,ite_eq_left hp,← mul_sum]
  congr 1
  exact (sum_congr rfl (fun n hn => by simp [xx,hn])).trans (sum_subset hM
    (f:=fun n => xx M z e q n * K Q v (offset j q) n p)
    (fun n _ hn => by simp [xx,hn]))

lemma slice_eq (ht : 16 ≤ t) (hM : M ⊆ rows t) (hP : P ⊆ columns t)
    (hj : j ≤ 6) (hq : q∈Triple.segment t (11*t)) (Q : ℕ → ℕ → Prop) (z v e : ℕ) :
    ∑ x∈cells Q M P e j, fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v) =
      pwgt z q * bill Q t v (offset j q) (xx M z e q) (yy P z e j q) := by
  rw [cells,sum_image (inj_project ht hP Q M e j),edges,sum_filter,sum_product,
    bill_eq hM hP,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp' : 4*t ≤ p := (mem_Icc.mp (hP hp)).1
  have hq' := mem_Ioc.mp hq
  have hh : 2*n + 2*e + q - goal e j p = 2*n + offset j q - 4*p := by
    unfold goal offset
    omega
  by_cases h : support Q n p
  · simp only [project,fourW,K,ite_eq_left h,hh]
    ring
  · simp only [K,ite_eq_right h,mul_zero]

#print axioms inj_project
#print axioms slice_eq
end
end Barycenter.ShiftMatrix.Dense

namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

lemma slice_square (ht : 16 ≤ t) (hM : M ⊆ rows t) (hP : P ⊆ columns t)
    (he : e ≤ 1) (hj : j ≤ 6) (hq : q∈Triple.segment t (11*t)) (Q : ℕ → ℕ → Prop) (z v : ℕ) :
    ‖∑ x∈cells Q M P e j, fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖^2 ≤
      3*(t:ℝ)*(4*log t)^6 * rowCost Q t v (offset j q) := by
  have hh := mem_Ioc.mp hq
  have hw := psmall ht z q (mem_Icc.mpr (by omega))
  have hl : 0 ≤ 4*log t := (norm_nonneg _).trans hw
  have hx : ∀ n∈rows t, ‖xx M z e q n‖ ≤ 4*log t := by
    intro n hn
    have := mem_Icc.mp hn
    by_cases hm : n∈M
    · simp only [xx,ite_eq_left hm]
      exact psmall ht z _ (mem_Icc.mpr (by omega))
    · simpa only [xx,ite_eq_right hm,norm_zero] using hl
  have hy : ∀ p∈columns t, ‖yy P z e j q p‖ ≤ 4*log t := by
    intro p hp
    have := mem_Icc.mp hp
    by_cases hm : p∈P
    · simp only [yy,ite_eq_left hm,RowsPrime.goal]
      exact psmall ht z _ (mem_Icc.mpr (by omega))
    · simpa only [yy,ite_eq_right hm,norm_zero] using hl
  rw [slice_eq ht hM hP hj hq,norm_mul,mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    (bill_bound (by omega) hx hy Q v (offset j q)) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

lemma shift_budget (ht : 16 ≤ t) (hj : j ≤ 6) (Q : ℕ → ℕ → Prop) (v : ℕ) :
    ∑ q∈Triple.segment t (11*t),rowCost Q t v (offset j q) ≤ score Q t v := by
  have hi : Set.InjOn (offset j) (Triple.segment t (11*t) : Set ℕ) := by
    intro q hq r hr h
    have := mem_Ioc.mp hq
    have := mem_Ioc.mp hr
    unfold offset at h
    omega
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => rowCost_nonneg _ _ _ _)
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  have := mem_Ioc.mp hq
  unfold shifts offset
  exact mem_Icc.mpr (by omega)

lemma shift_cost (ht : 16 ≤ t) (hM : M ⊆ rows t) (hP : P ⊆ columns t)
    (he : e ≤ 1) (hj : j ≤ 6)
    (h : score Q t v ≤ (t:ℝ)^2 * (scaleD t b)^2) (z : ℕ) :
    ‖∑ x∈cells Q M P e j,∑ q∈Triple.segment t (11*t),
      fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤ hitPrice t b := by
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  rw [sum_comm]
  apply le_of_sq_le_sq _ (by unfold hitPrice scaleD; positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s:=Triple.segment t (11*t)) (f:=fun q =>
    ‖∑ x∈cells Q M P e j,fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖)).trans ?_
  rw [show (Triple.segment t (11*t)).card=t by simp [Triple.segment]]
  have hb := sum_le_sum (fun q hq => slice_square ht hM hP he hj hq Q z v)
  rw [←mul_sum] at hb
  refine (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_left ((shift_budget ht hj Q v).trans h) (by positivity)))
    (Nat.cast_nonneg t)).trans ?_
  unfold hitPrice
  linarith only [show 0 ≤ (t:ℝ)^4*(log t)^6*(scaleD t b)^2 by positivity]

#print axioms shift_cost
end
end Barycenter.ShiftMatrix.Dense
