import P2Separate

namespace Barycenter.P2
open Finset Real Filter Triple Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
variable {t n p e y m : ℕ}

open AbundantTwo AvoidTwo

def plentiful (t m y : ℕ) :=
  (t:ℝ) < 2000000000000*((tickets t m y).card:ℝ)*(log t)^4

def robust (t m y : ℕ) :=
  ∀ S : Finset ℕ, (∀ l∈S,l.Prime) → S.card^13 ≤ t →
    (t:ℝ) < 3000000000000*((excellent t m y S).card:ℝ)*(log t)^4

theorem plentiful_robust : ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, m ≤ 20*t → 0<y → y<2*m → y≠m →
    plentiful t m y → robust t m y := by
  filter_upwards [collision_budget,square_loss,eventually_ge_atTop (2:ℕ)]
    with t hb hl ht m y hm hy hy' hne hg S hs hk
  have hpr (l : ℕ) (h : l∈S ∪ collisions m y) : l.Prime :=
    (mem_union.mp h).elim (hs l) Nat.prime_of_mem_primeFactors
  have hc := (clean_count ht hm hg hpr (hb m y hm hy hy' hne S hk)).2
  have he : ((cleanTickets t m y (S ∪ collisions m y)).card:ℝ) ≤
      ((excellent t m y S).card:ℝ) + (tickets t m y \ distinctFactors t m y).card :=
    by exact_mod_cast excellent_le (t:=t) hne S
  have hl' := hl m y hm
  linarith only [hc,hl',mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (log t)^4),
    Nat.cast_nonneg (α:=ℝ) t]

theorem all_robust (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
    ((excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
    ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
        4*p+2*e+2*j-6≠2*n+2*e →
        robust t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [plentiful_robust,many_two A,eventually_ge_atTop 16] with t hr h ht
  refine ⟨h.1,h.2.1,fun n p hn hn' hm hf e j he hj hg hne => ?_⟩
  have hh := h.2.2 n p hn hn' hm hf e j he hj hg
  unfold Mid at hm
  exact hr _ _ (by omega) (by omega) (by omega) hne hh

theorem near_robust (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
    ((excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
    ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Even n → Mid n p → p ≠ n-p → (n,p)∉excluded t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧
        y≠2*n+2*e ∧ robust t (2*n+2*e) y := by
  filter_upwards [plentiful_robust,many_near A,eventually_ge_atTop 16] with t hr h ht
  refine ⟨h.1,h.2.1,fun n p hn hn' heven hm hd hf e he => ?_⟩
  obtain ⟨y,hy,hg,hh⟩ := h.2.2 n p hn hn' hm hf e he
  refine ⟨y,hy,hg,?_⟩
  obtain ⟨k,hk⟩ := heven
  unfold Mid at hm
  unfold Nat.dist at hy
  have hv : y≠2*n+2*e := by omega
  exact ⟨hv,hr _ _ (by omega) (by omega) (by omega) hv hh⟩

#print axioms plentiful_robust
#print axioms all_robust
#print axioms near_robust
end
end Barycenter.P2
