import MaskKernel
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

open RowsPrime

def edges (Q : ℕ → Prop) (M P : Finset ℕ) :=
  (M ×ˢ P).filter fun x => support Q x.1 x.2

def project (e j : ℕ) (x : ℕ × ℕ) := (2*x.1+2*e, goal e j x.2)

def cells (Q : ℕ → Prop) (M P : Finset ℕ) (e j : ℕ) :=
  (edges Q M P).image (project e j)

lemma inj_project (ht : 16 ≤ t) (hP : P ⊆ columns t) (Q : ℕ → Prop) (M : Finset ℕ)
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
    (Q : ℕ → Prop) (v z e j q : ℕ) :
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
    (hj : j ≤ 6) (hq : q∈Triple.segment t (11*t)) (Q : ℕ → Prop) (z v e : ℕ) :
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
end Barycenter.ShiftMatrix
