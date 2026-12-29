import PrimeParents
namespace Barycenter.RowEight.Boost
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect AbundantTwo

-- Retain the lower bound on z in Rect.sharp_levels.
lemma high_levels (a : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ z v : ℕ, log t ≤ (z:ℝ) ∧ Sharp t a z v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp scale_bounds
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [first_level a,second_level a,large_eventually,hg.eventually_ge_atTop (N:ℝ)]
    with t ht ht' hl h₀
  change (N:ℝ) ≤ log t at h₀
  obtain ⟨z,j,hz,h₁⟩ := ht
  obtain ⟨v,k,hv,h₂⟩ := ht'
  have hlog : 1 ≤ log t := by linarith only [hl.h₁]
  have hb : ((v^130:ℕ):ℝ) ≤ (log t)^(J a) := by
    rw [J,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hv.2.2.2.1 _
  have he : v^130 ≤ z := by
    have hh : J a ≤ 2*(K a+6) := by unfold K;omega
    exact_mod_cast hb.trans ((pow_le_pow_right₀ hlog hh).trans hz.2.2.1)
  have hzz := hz.1

  have hv₀ := hv.1
  have hlog₀ : log z ≤ 600*log v := by
    have hex : 2*(K a+6)+2 ≤ 2*(B a+6)*600 := by unfold K J B;omega
    have heq := pow_le_pow_right₀ hlog hex
    rw [pow_mul] at heq
    have hvz := hz.2.2.2.1.trans (heq.trans (pow_le_pow_left₀ (by positivity) hv.2.2.1 600))
    have hh := log_le_log (by positivity) hvz
    rwa [Real.log_pow,show ((600:ℕ):ℝ)=600 by norm_num] at hh
  have hv₁ : N ≤ v := by
    have heq := pow_le_pow_right₀ hlog (by omega : 1 ≤ 2*(B a+6))
    rw [pow_one] at heq
    exact_mod_cast h₀.trans (heq.trans hv.2.2.1)
  have hv₂ : v ≤ z := (Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) _).trans he
  have hcap : log t ≤ (z:ℝ) := by
    have hge := pow_le_pow_right₀ hlog (by omega : 1 ≤ 2*(K a+6))
    rw [pow_one] at hge
    exact hge.trans hz.2.2.1
  refine ⟨z,v,hcap,⟨⟨hl,h₁,h₂,hv₂,?_,hb,
    (Nat.pow_le_pow_right (by omega) (by omega : 130 ≤ k+200)).trans hv.2.2.2.2.2⟩,
    (hN z (hv₁.trans hv₂)).2.2,(hN v hv₁).2.2,hlog₀⟩⟩
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1 ≤ j+200)).trans hz.2.2.2.2.2


#print axioms high_levels
end
end Barycenter.RowEight.Boost
