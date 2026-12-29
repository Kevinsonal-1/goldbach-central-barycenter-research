-- Pointwise equivalence for parity with no lower cutoff. This is a reduction only.
import ParityCore
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


lemma ticket_of_primes (hq : Pair m q) (hr : Pair m r) (hd : q ≠ r) (hc : Mid m q)
    (he : q+r=y) (ht : t < (m-r)^12) : q∈tickets t m y :=
  mem_filter.mpr ⟨mem_range.mpr hq.1,r,hq,hr.1,hr.2.1,hd,hc,he,strict_prime hr.2.2 ht⟩

lemma recover (h : q∈trueSet t m y) :
    Pair m q ∧ Pair m (y-q) ∧ q ≠ y-q ∧ Mid m q ∧ q+(y-q)=y := by
  obtain ⟨hh,hp⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := ticket_info hh
  exact ⟨h₁,⟨h₂,h₃,hp⟩,h₄,h₅,h₆⟩

lemma gap_set : S t m y < T t m y ↔ (trueSet t m y).Nonempty :=
  by rw [gap_iff];simp only [trueSet,Finset.Nonempty,mem_filter]

theorem child_of_gap (h : S t (2*n+2*e) y < T t (2*n+2*e) y)
    (hd : Nat.dist y (4*p+2*e) ≤ 6) : Child n e p := by
  obtain ⟨q,hq⟩ := gap_set.mp h
  obtain ⟨hh,hr,he,hc,hy⟩ := recover hq
  exact ⟨q,y-q,hh,hr,he,hc,by rwa [hy]⟩

def target (p e j : ℕ) := 4*p+2*e+2*j-6

def deficit (t n e p : ℕ) := ∑ j∈range 7,
  (T t (2*n+2*e) (target p e j) - S t (2*n+2*e) (target p e j))

theorem joint_identity (t n e p : ℕ) :
    deficit t n e p = 2 * ∑ j∈range 7,((trueSet t (2*n+2*e) (target p e j)).card:ℝ) := by
  rw [deficit,mul_sum]
  exact sum_congr rfl fun _ _ => (identity _ _ _).symm

lemma deficit_iff : 0 < deficit t n e p ↔
    ∃ j : ℕ, j≤6 ∧ S t (2*n+2*e) (target p e j) < T t (2*n+2*e) (target p e j) := by
  constructor
  · intro h
    by_contra! he
    exact h.not_ge (sum_nonpos fun j hj =>
      sub_nonpos.mpr (he j (by have := mem_range.mp hj;omega)))
  rintro ⟨j,hj,h⟩
  have hn (k : ℕ) (_ : k∈range 7) :
      0 ≤ T t (2*n+2*e) (target p e k) - S t (2*n+2*e) (target p e k) := by
    rw [←identity]
    positivity
  exact (sub_pos.mpr h).trans_le (single_le_sum hn (mem_range.mpr (by omega) : j∈range 7))

theorem child_of_deficit (h : 0 < deficit t n e p) : Child n e p := by
  obtain ⟨j,hj,h₁⟩ := deficit_iff.mp h
  exact child_of_gap h₁ (by unfold Nat.dist target;omega)

theorem child_iff_zero (hn : 262144 ≤ n) :
    Child n e p ↔ 0 < deficit 0 n e p := by
  refine ⟨?_,child_of_deficit⟩
  rintro ⟨q,r,hq,hr,hd,hc,he⟩
  obtain ⟨j,hj,hy⟩ := (shifts (p:=p) hn hq hr).mp he
  have hv : q+r=target p e j := by unfold target;omega
  refine deficit_iff.mpr ⟨j,hj,gap_iff.mpr ⟨q,
    ticket_of_primes hq hr hd hc hv (pow_pos hr.2.2.pos _),?_⟩⟩
  unfold fourth
  rw [show target p e j-q=r by omega]
  exact hr.2.2

theorem claim_of_parity (h : ∀ n : ℕ, 262144 ≤ n → Even n → ∀ e : ℕ, e≤1 →
    ∀ p : ℕ, Pair n p → Mid n p → ∃ t,0 < deficit t n e p) : Claim := by
  intro n hn h₁ e he p hp hc
  obtain ⟨_,ht⟩ := h n hn h₁ e he p hp hc
  exact child_of_deficit ht

theorem claim_iff_zero : Claim ↔
    ∀ n : ℕ, 262144 ≤ n → Even n → ∀ e : ℕ, e≤1 →
      ∀ p : ℕ, Pair n p → Mid n p → 0 < deficit 0 n e p :=
  ⟨fun h n hn h₁ e he p hp hc => (child_iff_zero hn).mp (h n hn h₁ e he p hp hc),
    fun h => claim_of_parity (fun n hn h₁ e he p hp hc => ⟨0,h n hn h₁ e he p hp hc⟩)⟩

#print axioms joint_identity
#print axioms child_of_deficit
#print axioms child_iff_zero
#print axioms claim_of_parity
#print axioms claim_iff_zero
end
end Barycenter.Parity
