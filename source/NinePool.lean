import PrimeParents
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open RowsPrime AnalyticNumberTheory.PrimeDistribution
variable {r y j : ℕ}

def primes (t r : ℕ) := line (3*t+2) (t/2) 3 r
def fibers (t r e j : ℕ) := (primes t r).image (goal e j)

lemma prime_range (hp : p∈primes t r) :
    3*t+2 < p ∧ p ≤ 3*t+2+t/2 ∧ p.Prime ∧ p ≡ r [MOD 3] := by
  obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
  exact ⟨(mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2,hb,hc⟩

lemma fibers_card (t r e j : ℕ) : (fibers t r e j).card = (primes t r).card := by
  apply card_image_of_injOn
  intro p hp q hq h
  have := (prime_range hp).1
  have := (prime_range hq).1
  unfold goal at h
  omega

theorem primes_many : ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, r.Coprime 3 →
    (t:ℝ) ≤ 16 * (primes t r).card * log t := by
  obtain ⟨C,hC,H⟩ := sw_power 1 1
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop (480*C),hg.eventually_ge_atTop 4,
    eventually_ge_atTop (16:ℕ)] with t hc ht' ht r hr
  change 480*C ≤ log t at hc
  change 4 ≤ log t at ht'
  have hp : 0 < log t := by linarith
  have err (y : ℕ) (hy : t ≤ y) (hy' : y ≤ 10*t) :
      |thetaAP y 3 r - (y:ℝ)/2| ≤ (t:ℝ)/48 := by
    have hy₀ : (2:ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
    have he := log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast hy : (t:ℝ) ≤ y)
    have hs := H y hy₀ 3 r (by decide) (by norm_num;linarith) hr
    rw [show Nat.totient 3=2 from Nat.totient_prime (by decide),Nat.cast_ofNat,pow_one] at hs
    apply le_of_mul_le_mul_right _ hp
    refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans (hs.trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left (by exact_mod_cast hy' : (y:ℝ) ≤ 10*t) hC.le]
  have he : ∑ i∈primes t r, log i ≤ ((primes t r).card:ℝ)*(2*log t) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂,_⟩ := prime_range hi
    have hh' : (i:ℝ) ≤ (t:ℝ)^2 := by
      have : i ≤ 10*t := by omega
      exact_mod_cast (show i ≤ t^2 by nlinarith)
    have hh₁ := log_le_log (by exact_mod_cast (show 0 < i by omega) : 0 < (i:ℝ)) hh'
    rwa [Real.log_pow,Nat.cast_ofNat] at hh₁
  have ha := (le_abs_self _).trans (err (3*t+2) (by omega) (by omega))
  have hb := (neg_le_abs _).trans (err (3*t+2+t/2) (by omega) (by omega))
  rw [line_sum,Nat.cast_add (3*t+2) (t/2)] at hb
  have hc' : (t:ℝ) ≤ 3*((t/2:ℕ):ℝ) := by exact_mod_cast (show t ≤ 3*(t/2) by omega)
  unfold primes at he ⊢
  linarith only [ha,hb,hc',he]

#print axioms fibers_card
#print axioms primes_many
end
end Barycenter.RowEight.Nine
