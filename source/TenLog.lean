import RowLog
import AnalyticNumberTheory.PrimeDistribution.Chebyshev
import TenSieve
namespace Barycenter.RowEight.Ten
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open AnalyticNumberTheory.PrimeDistribution

def sievers (z : ℕ) := z.primesLE \ (17:ℕ).primesLE
lemma sievers_valid (z : ℕ) : valid (sievers z) := by
  intro p hp
  obtain ⟨hp,ha⟩ := mem_sdiff.mp hp
  have hh := (Nat.mem_primesLE.mp hp).2
  exact ⟨hh,Nat.lt_of_not_ge (fun h => ha (Nat.mem_primesLE.mpr ⟨h,hh⟩))⟩

lemma small_expense : ∀ᶠ z : ℕ in atTop, 20*meanLog (sievers z) ≤ log ((z^72:ℕ):ℝ) := by
  have hu := mertens_first_theorem_tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu.eventually_lt_const (show (1:ℝ)<2 by norm_num),eventually_ge_atTop (2:ℕ)]
    with z h hz
  change (∑ p∈Nat.primesLE ⌊(z:ℝ)⌋₊,log p / p)/ log z < 2 at h
  rw [Nat.floor_natCast,div_lt_iff₀ (log_pos (by exact_mod_cast (show 1<z by omega) : (1:ℝ)<z))] at h
  have hs : meanLog (sievers z) ≤ ∑ p∈Nat.primesLE z,log p / p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
      div_nonneg (log_natCast_nonneg _) (by positivity)
  rw [Nat.cast_pow,log_pow]
  push_cast
  linarith [log_natCast_nonneg z]

lemma single_log (m p : ℕ) :
    10*(p:ℝ)⁻¹ - 100*((p:ℝ)^2)⁻¹ - (if p∣m then 4*(p:ℝ)⁻¹ else 0)
      - (if p∣parent m then (p:ℝ)⁻¹ else 0)
      ≤ log (1+cost m p/(p:ℝ)) := by
  let a := cost m p/(p:ℝ)
  have h₀ : 0 ≤ a := div_nonneg (cost_bounds m p).1.le (by positivity)
  have ht : 0 < 1+a := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ht)
  refine le_trans (b:=a-a^2) ?_ ?_
  · unfold a cost width
    split_ifs <;> simp only [div_eq_mul_inv,←inv_pow] <;> nlinarith [sq_nonneg (p:ℝ)⁻¹]
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ ht]
  nlinarith [show 0 ≤ a^3 by positivity]

def tailSum := ∑' p : ℕ, ((p:ℝ)^2)⁻¹
def startCost := ∑ p∈(17:ℕ).primesLE, (p:ℝ)⁻¹
def logLoss := 10*(startCost + 2*mertensOneBound - meisselMertensConstant) + 100*tailSum

lemma whole_log (hm : 0 < m) (hz : 17 ≤ z) (hl : 1 ≤ log z) :
    10*log (log z) - logLoss - 4*loss m - loss (parent m) ≤ log (whole m (sievers z)) := by
  have hs := Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)
  have hh : ∑ p∈sievers z,((p:ℝ)^2)⁻¹ ≤ tailSum :=
    hs.sum_le_tsum (sievers z) (fun i _ => by positivity)
  have ht := (abs_le.mp (abs_mertens_two_sub_le (by exact_mod_cast (show 2 ≤ z by omega) :
      (2:ℝ) ≤ z))).1
  rw [Nat.floor_natCast] at ht
  have hk := div_le_self (by have := mertensOneBound_pos; positivity : 0 ≤ 2*mertensOneBound) hl
  have hi : ∑ p∈sievers z,(p:ℝ)⁻¹ = (∑ p∈z.primesLE,(p:ℝ)⁻¹) - startCost :=
    sum_sdiff_eq_sub (Nat.primesLE_mono hz)
  have he := sum_le_sum (s:=sievers z) (fun p _ => single_log m p)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hi,←sum_filter,←mul_sum,←sum_filter] at he
  have hsub : (sievers z).filter (fun p => p∣m) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(sievers_valid z p hp).1,hd,hm.ne'⟩
  have hsum : ∑ p∈(sievers z).filter (fun p => p∣m),(p:ℝ)⁻¹ ≤ loss m :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsub' : (sievers z).filter (fun p => p∣parent m) ⊆ (parent m).primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(sievers_valid z p hp).1,hd,by unfold parent;omega⟩
  have hsum' : ∑ p∈(sievers z).filter (fun p => p∣parent m),(p:ℝ)⁻¹ ≤ loss (parent m) :=
    sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)
  rw [whole_product,log_prod (fun p _ => by have := (cost_bounds m p).1; positivity)]
  unfold logLoss
  linarith only [he,hh,ht,hk,hsum,hsum']

theorem gain_bound : ∀ᶠ z : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (log z)^10 ≤ exp logLoss * (inflation m)^4 * inflation (parent m) * (2*gain m (sievers z) (z^72)) := by
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small_expense,hu.eventually_ge_atTop 1,eventually_ge_atTop (17:ℕ)]
    with z h hl hz
  intro m hm
  change 1 ≤ log z at hl
  have hp : 0 < log z := by linarith
  have he : 10*log (log z) ≤ logLoss + 4*loss m + loss (parent m) + log (whole m (sievers z)) :=
    by linarith only [whole_log hm hz hl]
  have hh := Real.exp_le_exp.mpr he
  rw [exp_add,exp_add,exp_add,exp_log (whole_pos _ _),← show ((10:ℕ):ℝ)=10 by norm_num,
      exp_nat_mul,exp_log hp,← show ((4:ℕ):ℝ)=4 by norm_num,exp_nat_mul] at hh
  have hπ := inflation_pos (parent m)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (clip_gain m (sievers_valid z) (one_lt_pow₀ (by omega) (by decide : 72 ≠ 0)) h) (by positivity))

#print axioms gain_bound

end
end Barycenter.RowEight.Ten

namespace Barycenter.RowEight.Ten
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

def major := (1200:ℝ)^10 * exp logLoss * 4 * 48^3

lemma major_pos : 0 < major := by unfold major; positivity

theorem system_bound :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, 6000 ≤ z ∧ z ≤ t ∧
      ∀ m : ℕ, 0 < m → ∀ {f : Local} {U : Finset Point}, Centered m f → U ⊆ block (48*t) →
      (∀ x∈U,survives f (sievers z) x) →
      U.card * (log t)^10 ≤ major * (inflation m)^4 * inflation (parent m) * (t:ℝ)^3 := by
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
  have he := (pow_le_pow_left₀ (log_natCast_nonneg t) hlog 10).trans
    ((mul_pow (1200:ℝ) (log z) 10).le.trans
      (mul_le_mul_of_nonneg_left hw (by positivity)))
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) U.card)).trans ?_
  push_cast at hc
  unfold major
  have hp := inflation_pos (parent m)
  have hE : 0 ≤ 2*1200^10*exp logLoss*(inflation m)^4*inflation (parent m) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hc hE]

#print axioms system_bound

end
end Barycenter.RowEight.Ten
