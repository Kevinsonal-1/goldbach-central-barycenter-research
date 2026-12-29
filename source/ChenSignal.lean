-- Unconditional verification of the switching margin and sieve capacity.
-- Partial result. Compile ChenNumeric first.
import ChenNumeric

-- ChenSmooth
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

def Smooth (v : ℕ) := 100000 ≤ v ∧ ∀ z : ℕ, v ≤ z →
  9999/10000*log v ≤ localDensity (band v z)*log z ∧
  localDensity (band v z)*log z ≤ 100005/100000*log v

lemma density_tend :
    Tendsto (fun n : ℕ => log n * localDensity n.primesLE) atTop
      (nhds (exp (-Real.eulerMascheroniConstant))) := by
  simpa only [Function.comp_def,Nat.floor_natCast,localDensity] using
    mertens_third_theorem_tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

lemma band_prod (hv : v ≤ z) :
    localDensity (band v z)*localDensity v.primesLE = localDensity z.primesLE :=
  Finset.prod_sdiff (Nat.primesLE_mono hv)

lemma smooth_atTop : ∀ᶠ v : ℕ in atTop, Smooth v := by
  let c := exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := exp_pos _
  have h₀ := density_tend.eventually (Icc_mem_nhds
    (show 99999/100000*c < c by linarith) (show c < 100001/100000*c by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₀
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 100000] with v hv hbig
  refine ⟨hbig,fun z hz => ?_⟩
  have hl : 0 < log v := log_pos (by exact_mod_cast (show 1 < v by omega))
  obtain ⟨h₁,h₂⟩ := hN v hv
  have hp : 0 < localDensity v.primesLE := pos_of_mul_pos_right ((by positivity : 0 < 99999/100000*c).trans_le h₁) hl.le
  obtain ⟨h₃,h₄⟩ := hN z (hv.trans hz)
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm (localDensity _),band_prod hz]
    linarith only [h₂,h₃,hc]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm (localDensity _),band_prod hz]
  linarith only [h₁,h₄,hc]

lemma big_atTop : ∀ᶠ n : ℕ in atTop, BaseSize n := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,h.eventually_ge_atTop (20000*mertensOneBound)]
    with n hn hl
  change 20000*mertensOneBound ≤ log n at hl
  exact ⟨hn,by linarith only [hl]⟩

lemma prefix_eq {p : ℕ} (hp : p∈band v z) :
    band v p = insert p ((band v z).filter fun i => i < p) := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₃⟩ := Nat.mem_primesLE.mp h₁
  have hvp : v < p := lt_of_not_ge fun h => h₂ (Nat.mem_primesLE.mpr ⟨h,h₃⟩)
  ext x
  simp only [band,Finset.mem_sdiff,mem_insert,mem_filter,Nat.mem_primesLE]
  by_cases hx : x = p
  · subst x;simp [h₃,hvp.not_ge]
  by_cases hg : x.Prime <;> simp [hx,hg]
  omega

def capK (v : ℕ) := 10001/10000*log v
lemma Smooth.cap (h : Smooth v) (z : ℕ) : capacity (capK v) (band v z) := by
  intro p hp
  have hv := h.1
  have hb : v < p := lt_of_not_ge fun h => (mem_sdiff.mp hp).2
    (Nat.mem_primesLE.mpr ⟨h,band_pure _ _ p hp⟩)
  have hh := (h.2 p hb.le).2
  have hn : p ∉ ((band v z).filter fun i => i < p) := by simp
  rw [prefix_eq hp,show localDensity (insert p ((band v z).filter fun i => i < p)) =
    (1-(p:ℝ)⁻¹)*localDensity ((band v z).filter fun i => i < p) from prod_insert hn] at hh
  have hl : 0 < log v := log_pos (by exact_mod_cast (show 1 < v by omega))
  have hx : (p:ℝ)⁻¹ ≤ 1/100000 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hv.trans hb.le)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-(p:ℝ)⁻¹)
  unfold capK
  linarith only [hh,mul_le_mul_of_nonneg_right hx hl.le,hl]
end
end Barycenter.Chen

-- ChenRoom
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

lemma Smooth.log_pos' (h : Smooth v) : 0 < log v := by
  have := h.1
  exact log_pos (by exact_mod_cast (show 1 < v by omega))

lemma Smooth.scale (h : Smooth v) (hv : v ≤ n) (ha : 0 < a) :
    9999/10000*log v ≤ localDensity (band v (n^a))*((a:ℝ)*log n) ∧
    localDensity (band v (n^a))*((a:ℝ)*log n) ≤ 100005/100000*log v := by
  have hh := h.2 _ (hv.trans (Nat.le_self_pow ha.ne' n))
  rwa [Nat.cast_pow,Real.log_pow] at hh

lemma Smooth.empty_room (h : Smooth v) (hv : v ≤ n) (ha : 0 < a) {s : ℝ}
    (hs : 10001*s*(a:ℝ) ≤ 9999*1497) :
    room (capK v) s (n^1497) (band v (n^a)) ∅ := by
  have ha' : 0 < (a:ℝ) := by positivity
  have hh := (h.scale hv ha).1
  unfold room capK
  simp only [modP,prod_empty,Nat.cast_one,log_one,sub_zero,Nat.cast_pow,Real.log_pow]
  push_cast
  apply le_of_mul_le_mul_right _ ha'
  linarith only [hh,mul_le_mul_of_nonneg_right hs h.log_pos'.le]

lemma Smooth.arg_room (h : Smooth v) (hv : v ≤ n) (hn : BaseSize n)
    {p : ℕ} (hp : p ∈ band (n^270) (n^1000)) :
    1 ≤ farg n p ∧ room (capK v) (farg n p) (n^1497) (band v (n^270)) {p} := by
  have hh := (h.scale hv (by decide : 0 < 270)).1
  norm_num at hh
  have hl := hn.pos
  have hx := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1)
  have hpp := hx.2.pos
  have he : log p/log n ≤ 1000 := by
    rw [div_le_iff₀ hl]
    have h₁ := log_le_log (by positivity : 0 < (p:ℝ)) (by exact_mod_cast hx.1 : (p:ℝ) ≤ (n:ℝ)^1000)
    rw [Real.log_pow] at h₁
    norm_num at h₁
    exact h₁
  constructor
  · unfold farg;linarith only [he]
  have hc : capK v * (10/2701) ≤ localDensity (band v (n^270))*log n := by
    unfold capK
    linarith only [hh,h.log_pos']
  unfold room farg
  simp only [modP,prod_singleton,Nat.cast_pow,Real.log_pow]
  push_cast
  refine le_trans (le_of_eq (show _ = capK v*(10/2701)*(1497-log p/log n) by ring))
    ((mul_le_mul_of_nonneg_right hc (by linarith only [he] : 0 ≤ 1497-log p/log n)).trans_eq ?_)
  field_simp
end
end Barycenter.Chen

-- ChenMargin
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

lemma down_small : down (554/100) ≤ 5/1000 := by
  have h : (200:ℝ) ≤ exp (k*(554/100-d)) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num [k,d]) 10)
    norm_num [Finset.sum_range_succ,Nat.factorial,k,d]
  rw [down,ite_eq_right (by norm_num [d] : ¬ (554:ℝ)/100 ≤ d),
    show k*(d-554/100)= -(k*(554/100-d)) by ring,Real.exp_neg,← one_div,
    div_le_iff₀ (exp_pos _)]
  linarith only [h]

lemma score_low (h : BaseSize n) :
    399/1000 ≤ score (n^270) (n^1000) (554/100) (farg n) := by
  unfold score
  linarith only [down_small,penalty_bound h]

lemma margin_aux {Z W F S : ℝ} (hz : 0 ≤ Z) (hw : 0 ≤ W) (h : W ≤ 2701/10000*Z)
    (hf : F ≤ 575/1000) (hs : 399/1000 ≤ S) :
    1002/1000*F*(W*(1+up (1496/1000))) + 1/100*Z ≤ Z*S := by
  rw [up,ite_eq_left (by norm_num [T,d] : (1496:ℝ)/1000 ≤ T),add_sub_cancel]
  unfold K k T d
  linarith only [mul_le_mul_of_nonneg_right hf hw,mul_le_mul_of_nonneg_left hs hz,h,hz]
end
end Barycenter.Chen

-- ChenGap
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

lemma Smooth.compare (h : Smooth v) (hv : v ≤ n) (hn : BaseSize n) :
    localDensity (band v (n^1000)) ≤ 2701/10000 * localDensity (band v (n^270)) := by
  have hx := (h.scale hv (by decide : 0 < 270)).1
  have hy := (h.scale hv (by decide : 0 < 1000)).2
  norm_num at hx hy
  apply le_of_mul_le_mul_right _ hn.pos
  linarith only [hx,hy,h.log_pos']

theorem gap_proved (h : Smooth v) (hv : v ≤ n) (hn : BaseSize n)
    (ht : n^2998 ≤ t) (hc : 20*t < n^3000) :
    Gap t (n^270) (n^1000) v (n^1497) (n^1000) := by
  have hl := h.log_pos'
  have hb := hn.big
  have hf := fuel_bound hn ht hc
  exact ⟨hf.trans (by norm_num),
    capK v,554/100,1496/1000,farg n,by unfold capK;positivity,by positivity,
    h.cap _,h.empty_room hv (by decide) (by norm_num),fun _ hp => h.arg_room hv hn hp,
    h.cap _,h.empty_room hv (by decide) (by norm_num),by norm_num,
    margin_aux (real_density _) (real_density _) (h.compare hv hn) hf (score_low hn)⟩

theorem signal : Signal := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (smooth_atTop.and big_atTop)
  exact ⟨N,fun n v t h hv ht hc =>
    gap_proved (hN v h).1 hv (hN n (h.trans hv)).2 ht hc⟩
end
end Barycenter.Chen
#print axioms Barycenter.Chen.smooth_atTop
#print axioms Barycenter.Chen.Smooth.cap
#print axioms Barycenter.Chen.Smooth.empty_room
#print axioms Barycenter.Chen.Smooth.arg_room
#print axioms Barycenter.Chen.down_small
#print axioms Barycenter.Chen.score_low
#print axioms Barycenter.Chen.margin_aux
#print axioms Barycenter.Chen.gap_proved
#print axioms Barycenter.Chen.signal
