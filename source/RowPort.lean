import RowDistinct
import ParityPoint
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Parity
variable {y q r : ℕ}

lemma full_true (ht : 4*t < m) : full m y ⊆ trueSet t m y := by
  intro q hq
  obtain ⟨r,h₁,h₂,h₃,h₄,he,_,h₅,_⟩ := full_mem.mp hq
  have hs : t < m-r := by unfold Mid at h₄;omega
  have hh := ticket_of_primes h₁ h₃ h₅ h₂ he
    (hs.trans_le (Nat.le_self_pow (by decide : 12 ≠ 0) _))
  refine mem_filter.mpr ⟨hh,?_⟩
  rw [fourth,show y-q=r by omega]
  exact h₃.2.2

lemma full_gap (ht : 4*t < m) :
    2 * ((full m y).card:ℝ) ≤ T t m y - S t m y := by
  rw [←Parity.identity]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (full_true ht))) (by norm_num)

lemma label_locate (hn : Even n) (he : e ≤ 1)
    (hlo : 2*n+2*e ≤ 2*y) (hhi : 2*y ≤ 3*(2*n+2*e))
    (hmod : y ≡ 2*n+2*e [MOD 4*k]) :
    ∃ p, Mid n p ∧ y=4*p+2*e ∧ p ≡ n/2 [MOD k] := by
  rw [Nat.even_iff] at hn
  have hv : y%4=(2*n+2*e)%4 := hmod.of_dvd (dvd_mul_right 4 k)
  let p := (y-2*e)/4
  have hy : y=4*p+2*e := by unfold p; omega
  refine ⟨p,by unfold Mid;omega,hy,?_⟩
  rw [hy,show 2*n+2*e=4*(n/2)+2*e by omega] at hmod
  exact Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0) (Nat.ModEq.add_right_cancel' (2*e) hmod)

lemma full_child (h : (full (2*n+2*e) (4*p+2*e)).Nonempty) : Child n e p := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨r,h₁,h₂,h₃,_,hy,_,hne,_⟩ := full_mem.mp hq
  exact ⟨q,r,h₁,h₃,hne,h₂,by simp [hy]⟩

#print axioms label_locate
#print axioms full_gap
#print axioms full_child
end
end Barycenter.RowEight
