import NineLog
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


lemma root_pick (M : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, M ≤ z ∧ 6000 ≤ z ∧ z^600 ≤ t ∧ t < (z+1)^600 := by
  let V := M + 6000
  filter_upwards [eventually_ge_atTop (V^600)] with t ht
  have hv : 6000 ≤ V := by unfold V; omega
  have hex : ∃ i : ℕ, t < (i+V)^600 := by
    refine ⟨t, (by omega : t<t+V).trans_le ?_⟩
    exact Nat.le_self_pow (by decide) _
  have he := Nat.find_spec hex
  have hh : ∀ j < Nat.find hex, ¬ t < (j+V)^600 := fun j hj => Nat.find_min hex hj
  change t < (Nat.find hex+V)^600 at he
  generalize Nat.find hex = i at he hh
  cases i with
  | zero => rw [zero_add] at he;exact False.elim (he.not_ge ht)
  | succ i =>
    rw [show i+1+V=i+V+1 by omega] at he
    have ha : V ≤ i+V := Nat.le_add_left _ _
    exact ⟨i+V,(Nat.le_add_right M 6000).trans ha,hv.trans ha,le_of_not_gt (hh i (Nat.lt_succ_self i)),he⟩

def major := (1200:ℝ)^9 * exp logLoss * 4 * 48^3

lemma major_pos : 0 < major := by unfold major; positivity

theorem system_bound :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, 6000 ≤ z ∧ z ≤ t ∧
      ∀ m : ℕ, 0 < m → ∀ {f : Local} {U : Finset Point}, Centered m f → U ⊆ block (48*t) →
      (∀ x∈U,survives f (sievers z) x) →
      U.card * (log t)^9 ≤ major * (inflation m)^4 * (t:ℝ)^3 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp gain_bound
  filter_upwards [root_pick M] with t ht
  obtain ⟨z,hz,hb,hl,hu⟩ := ht
  have h0 : 0 < z := by omega
  have hzt : z ≤ t := (Nat.le_self_pow (by decide : 600 ≠ 0) _).trans hl
  have ht : 0 < t := h0.trans_le hzt
  have hh : 6000*(z^72)^7 ≤ 48*t := by
    refine le_trans ?_ (hl.trans (show t ≤ 48*t by omega))
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right h0 (by decide)
  have hq : (z^72)^2 ≤ 48*t := by
    refine (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 7)).trans ?_
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<6000)).trans hh
  have hlog : log t ≤ 1200 * log z := by
    have hs : (t:ℝ) ≤ (z:ℝ)^1200 := by
      have he : t ≤ z^1200 := by
        rw [show 1200=2*600 from rfl,pow_mul]
        exact hu.le.trans (Nat.pow_le_pow_left (by nlinarith : z+1 ≤ z^2) _)
      exact_mod_cast he
    have hv := log_le_log (by positivity) hs
    rwa [log_pow,show ((1200:ℕ):ℝ) = 1200 by norm_num] at hv
  refine ⟨z,hb,hzt,?_⟩
  intro m hm f U hf hu hs
  have hc := sieve_count hf (sievers_valid z) (one_le_pow₀ (n:=72) h0) hq hh hu hs
  have hw := hM z hz m hm
  have he := (pow_le_pow_left₀ (log_natCast_nonneg t) hlog 9).trans
    ((mul_pow (1200:ℝ) (log z) 9).le.trans
      (mul_le_mul_of_nonneg_left hw (by positivity)))
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) U.card)).trans ?_
  push_cast at hc
  unfold major
  have hE : 0 ≤ 2*1200^9*exp logLoss*(inflation m)^4 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hc hE]

#print axioms system_bound

end
end Barycenter.RowEight.Nine
