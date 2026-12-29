-- Congruences of the fourth entry alone cannot recover its sign.
import ParityCore
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


lemma semiprime {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (ha' : t<a^12) (hb' : t<b^12) :
    Strict2 t (a*b) ∧ liouvilleSign (a*b) = 1 := by
  have h : (a*b).primeFactorsList.length = 2 := by
    rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
      Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb]
    rfl
  refine ⟨⟨ha.one_lt.trans_le (Nat.le_mul_of_pos_right _ hb.pos),h.le,?_⟩,?_⟩
  · intro l hl hd
    rcases hl.dvd_mul.mp hd with h₁|h₂
    · rwa [(Nat.prime_dvd_prime_iff_eq hl ha).mp h₁]
    rwa [(Nat.prime_dvd_prime_iff_eq hl hb).mp h₂]
  norm_num [liouvilleSign,h]

/-- Both signs occur at arbitrarily large rough integers in every reduced residue class.
    This theorem concerns the fourth entry by itself, without a prescribed triple. -/
theorem both_signs (t H : ℕ) {D a : ℕ} (hD : D ≠ 0) (ha : a.Coprime D) :
    ∃ x b c : ℕ, H < x ∧ x < b ∧ b < c ∧ x.Prime ∧ b.Prime ∧ c.Prime ∧
      x ≡ a [MOD D] ∧ b*c ≡ a [MOD D] ∧ Strict2 t x ∧ Strict2 t (b*c) ∧
      liouvilleSign x = -1 ∧ liouvilleSign (b*c) = 1 := by
  obtain ⟨x,hx,hpx,hxe⟩ := Nat.forall_exists_prime_gt_and_modEq (H+t) hD ha
  obtain ⟨b,hb,hpb,hbe⟩ := Nat.forall_exists_prime_gt_and_modEq x hD ha
  obtain ⟨c,hc,hpc,hce⟩ := Nat.forall_exists_prime_gt_and_modEq b hD (Nat.coprime_one_left D)
  have hxt : t<x^12 := lt_of_lt_of_le (by omega : t < x) (Nat.le_self_pow (by decide) _)
  have hbt : t<b^12 := lt_of_lt_of_le (by omega : t < b) (Nat.le_self_pow (by decide) _)
  have hct : t<c^12 := lt_of_lt_of_le (by omega : t < c) (Nat.le_self_pow (by decide) _)
  obtain ⟨hs,hl⟩ := semiprime hpb hpc hbt hct
  have hh := strict_prime hpx hxt
  exact ⟨x,b,c,by omega,hb,hc,hpx,hpb,hpc,hxe,by simpa only [mul_one] using hbe.mul hce,
    hh,hs,by rw [sign_formula hh,ite_eq_left hpx],hl⟩

theorem no_residue_rule (t H : ℕ) {D a : ℕ} (hD : D ≠ 0) (ha : a.Coprime D) :
    ¬∃ f : ℕ → ℝ, ∀ x : ℕ, H < x → x ≡ a [MOD D] → Strict2 t x →
      liouvilleSign x = f (x%D) := by
  rintro ⟨f,h⟩
  obtain ⟨x,b,c,h₁,h₂,_,_,_,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := both_signs t H hD ha
  have h₀ := h x h₁ h₄ h₆
  have h' := h (b*c) ((h₁.trans h₂).trans_le (Nat.le_mul_of_pos_right _ h₃.pos)) h₅ h₇
  unfold Nat.ModEq at h₄ h₅
  rw [h₄,h₈] at h₀
  rw [h₅,h₉] at h'
  linarith only [h₀,h']

#print axioms semiprime
#print axioms both_signs
#print axioms no_residue_rule
end
end Barycenter.Parity
