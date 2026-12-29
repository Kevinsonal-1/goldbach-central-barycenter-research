-- Subfamilies where the fourth sign is forced.
import ParityPoint
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


theorem short_prime (h : Strict2 t s) (hs : s^6 ≤ t) : s.Prime := by
  by_contra hn
  obtain ⟨a,b,_,_,he,_,ha,hb⟩ := split_composite h hn
  have hv : t^2 < (s^6)^2 := by
    rw [←pow_mul,show 6*2=12 from rfl,←he,mul_pow,sq t]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  exact hv.not_ge (Nat.pow_le_pow_left hs 2)

lemma forced (h : q∈tickets t m y)
    (h₀ : y=m ∨ 2*(y-q)=m ∨ (fourth m y q)^6 ≤ t) : (fourth m y q).Prime := by
  obtain ⟨h₁,_,h₃,_,_,_,h₇⟩ := ticket_info h
  rcases h₀ with h₀|h₀|h₀
  · rw [fourth,h₀,Nat.sub_sub_self h₁.1.le]
    exact h₁.2.1
  · rw [show fourth m y q=y-q by unfold fourth;omega]
    exact h₃
  exact short_prime h₇ h₀

lemma coincident (t m : ℕ) : trueSet t m m = tickets t m m :=
  filter_eq_self.mpr fun _ h => forced h (Or.inl rfl)

theorem axis_weighted (t m : ℕ) (w : ℕ → ℝ) :
    signedMass t m m w = -mass t m m w := by
  have h := weighted_identity t m m w
  have h₀ : primeMass t m m w = mass t m m w := by rw [primeMass,coincident,mass]
  linarith only [h,h₀]

theorem axis_sign (t m : ℕ) : S t m m = -T t m m := by
  have h := identity t m m
  rw [coincident] at h
  unfold T at *
  linarith only [h]

theorem exact_center (ht : 16*t ≤ m) (hm : 8 ≤ m) :
    tickets t m m = (range m).filter fun q => Pair m q ∧ Mid m q ∧ q ≠ m-q := by
  ext a
  constructor
  · intro ha
    obtain ⟨h₁,_,_,h₂,h₃,_⟩ := ticket_info ha
    exact mem_filter.mpr ⟨mem_range.mpr h₁.1,h₁,h₃,h₂⟩
  intro ha
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp ha
  refine ticket_of_primes h₁ (pair_flip h₁) h₃ h₂ (by have := h₁.1;omega) ?_
  rw [Nat.sub_sub_self h₁.1.le]
  unfold Mid at h₂
  exact lt_of_lt_of_le (by omega : t < a) (Nat.le_self_pow (by decide) a)

theorem diagonal_child (h : (tickets t (2*n+2*e) (2*n+2*e)).Nonempty)
    (hp : Nat.dist n (2*p) ≤ 3) : Child n e p := by
  apply child_of_gap (t:=t) (y:=2*n+2*e)
  · rwa [gap_set,coincident]
  unfold Nat.dist at *
  omega

theorem conditional_class (h : 0 < mass t m y w)
    (hw : ∀ a∈tickets t m y,w a ≠ 0 → (y=m ∨ 2*(y-a)=m ∨ (fourth m y a)^6 ≤ t)) :
    signedMass t m y w < mass t m y w := by
  have h₀ : signedMass t m y w = -mass t m y w := by
    rw [signedMass,mass,←sum_neg_distrib]
    apply sum_congr rfl
    intro a ha
    by_cases hv : w a = 0
    · simp [hv]
    rw [sign_formula (ticket_info ha).2.2.2.2.2.2,ite_eq_left (forced ha (hw a ha hv))]
    ring
  linarith only [h,h₀]

#print axioms short_prime
#print axioms forced
#print axioms coincident
#print axioms axis_weighted
#print axioms axis_sign
#print axioms exact_center
#print axioms diagonal_child
#print axioms conditional_class
end
end Barycenter.Parity
