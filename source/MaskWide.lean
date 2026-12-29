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

set_option maxRecDepth 6000

-- Keep one common v for the short Fourier scales and the longer cyclic lift.
-- Adapted from Triple.level_exists and Rect.second_level.
lemma wide_level (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z k : ℕ, ∀ N : ℕ, t ≤ N → N ≤ 8192*t → Level N z k A := by
  let B := 2*(A+6)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop 16,hg.eventually_ge_atTop (2^B),
    eventually_ge_atTop (8192:ℕ),log_bound (221*((B+2:ℕ):ℝ)^2)]
    with t h₁ h₂ ht hb
  let L := log t
  change 16 ≤ L at h₁
  change 2^B ≤ L at h₂
  have hL : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
  let z := ⌈L^(B+1)⌉₊
  have hz : L^(B+1) ≤ (z:ℝ) := Nat.le_ceil _
  have hv : L ≤ (z:ℝ) :=
    (le_trans (le_of_eq (pow_one L).symm) (pow_le_pow_right₀ hL (by omega : 1≤B+1))).trans hz
  have hz₀ : 16 ≤ z := by exact_mod_cast (h₁.trans hv)
  have hz₁ : 0 < (z:ℝ) := by linarith
  have hu : (z:ℝ) ≤ L^(B+2) := by
    have h₀ : (z:ℝ) < L^(B+1)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [show B+2=B+1+1 by omega,pow_succ L (B+1)]
    nlinarith [one_le_pow₀ (n:=B+1) hL]
  have h₃ : 1 ≤ log z := by
    exact (Real.le_log_iff_exp_le hz₁).mpr (by linarith [Real.exp_one_lt_three])
  let k := ⌈20*log z⌉₊
  have hk : 20*log z ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < 20*log z+1 := Nat.ceil_lt_add_one (by linarith)
  have h₄ : (z:ℝ)^10 ≤ 2^k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]
  have h₅ : z^(k+200) ≤ t := by
    have h₀ := Real.log_le_log hz₁ hu
    rw [Real.log_pow] at h₀
    have h₆ := pow_le_pow_left₀ (show 0 ≤ log z by linarith) h₀ 2
    rw [mul_pow] at h₆
    suffices ((z:ℝ)^(k+200)) ≤ (t:ℝ) by exact_mod_cast this
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
    have hn : ((k:ℝ)+200)*log z ≤ 221*(log z)^2 := by nlinarith
    change 221*((B+2:ℕ):ℝ)^2*(log L)^2 ≤ log t at hb
    linarith
  refine ⟨z,k,?_⟩
  intro N hN hmax
  have hN₀ : 0 < N := by omega
  have hv' := Real.log_le_log (by positivity : 0<(t:ℝ)) (by exact_mod_cast hN : (t:ℝ)≤N)
  have hw : log N ≤ 2*L := by
    have he := Real.log_le_log (by positivity : 0<(N:ℝ)) (by exact_mod_cast
      (show N≤t^2 by nlinarith) : (N:ℝ) ≤ (t:ℝ)^2)
    rw [Real.log_pow,Nat.cast_ofNat] at he
    exact he
  change L ≤ log N at hv'
  refine ⟨hz₀,by linarith,?_,hu.trans (pow_le_pow_left₀ hL'.le hv' _),h₄,h₅.trans hN⟩
  refine le_trans (pow_le_pow_left₀ (by linarith : 0 ≤ log N) hw B) (le_trans ?_ hz)
  rw [mul_pow,pow_succ' L B]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)


lemma wide_second (a : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ z k : ℕ, Level t z k (B a) ∧ Level (8192*t) z k (B a) ∧ ready t (B a) z := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (primes_fourier (B a))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 16,wide_level (B a)] with t ht ht' h
  let A := B a
  obtain ⟨z,k,hk⟩ := h
  have hw := hk t le_rfl (by omega)
  have hz := hw.1
  have hl := hw.2.1
  have hp : 0 < log t := by linarith
  refine ⟨z,k,hw,hk (8192*t) (by omega) le_rfl,ht',hl,hz,(Nat.pow_le_pow_right (by omega) (by omega : 88 ≤ k+200)).trans
    hw.2.2.2.2.2,?_⟩
  change ∀ N : ℕ, t ≤ N → N ≤ 32*t → close (Icc 1 N) (rwgt z.primesLE) (pwgt z) (scaleD t A)
  intro N hn hn' α
  have hlog := log_le_log (by positivity : (0:ℝ)<t) (by exact_mod_cast hn : (t:ℝ)≤N)
  refine (h₀ N (ht.trans hn) z k (hk N hn (by omega)) α).trans ?_
  have he : (N:ℝ) ≤ 32*t := by exact_mod_cast hn'
  calc
    _ ≤ 32000*((32*(t:ℝ))/(log t)^A) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_left₀ hp.le hlog A)).trans
        (div_le_div_of_nonneg_right he (by positivity))
    _ = scaleD t A := by unfold scaleD; ring

lemma wide_sharp (a : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ z v k : ℕ,
    Level (8192*t) v k (B a) ∧ log t ≤ (z:ℝ) ∧ Sharp t a z v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp AbundantTwo.scale_bounds
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [first_level a,wide_second a,large_eventually,hg.eventually_ge_atTop (N:ℝ)]
    with t ht ht' hl h₀
  change (N:ℝ) ≤ log t at h₀
  obtain ⟨z,j,hz,h₁⟩ := ht
  obtain ⟨v,k,hv,hw,h₂⟩ := ht'
  have hlog : 1 ≤ log t := by linarith only [hl.h₁]
  have hb : ((v^130:ℕ):ℝ) ≤ (log t)^(J a) := by
    rw [J,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hv.2.2.2.1 _
  have he : v^130 ≤ z := by
    have hh : J a ≤ 2*(Combine.K a+6) := by unfold Combine.K;omega
    exact_mod_cast hb.trans ((pow_le_pow_right₀ hlog hh).trans hz.2.2.1)
  have hzz := hz.1

  have hv₀ := hv.1
  have hlog₀ : log z ≤ 600*log v := by
    have hex : 2*(Combine.K a+6)+2 ≤ 2*(B a+6)*600 := by unfold Combine.K J B;omega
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
    have hge := pow_le_pow_right₀ hlog (by omega : 1 ≤ 2*(Combine.K a+6))
    rw [pow_one] at hge
    exact hge.trans hz.2.2.1
  refine ⟨z,v,k,hw,hcap,⟨⟨hl,h₁,h₂,hv₂,?_,hb,
    (Nat.pow_le_pow_right (by omega) (by omega : 130 ≤ k+200)).trans hv.2.2.2.2.2⟩,
    (hN z (hv₁.trans hv₂)).2.2,(hN v hv₁).2.2,hlog₀⟩⟩
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1 ≤ j+200)).trans hz.2.2.2.2.2




#print axioms wide_level
#print axioms wide_second
#print axioms wide_sharp
end
end Barycenter.ShiftMatrix
