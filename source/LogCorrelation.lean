-- A subpower ceiling at a single anchor. Explicit frequency cutoffs.
import SingleCorrelation

-- EMertens
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


open Barycenter.BoxSifting

lemma product_all {N : ℕ} (hn : 1 ≤ N) :
    ∏ p ∈ Icc 2 N, (p:ℝ)/(p-1) = (N:ℝ) := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [prod_Icc_succ_top (by omega),ih,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp

lemma gain_all {N : ℕ} (hn : 1 ≤ N) : gain N ≤ N := by
  have hi : N.primesLE ⊆ Icc 2 N := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩
  unfold gain
  refine le_trans ?_ (product_all hn).le
  refine prod_le_prod_of_subset_of_one_le₀ hi ?_ ?_
  · intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact div_nonneg (by positivity) (by linarith)
  intro p hp _
  have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma reciprocal_tel {N : ℕ} (hn : 16 ≤ N) :
    ∑ p∈Icc 17 N, (1/((p:ℝ)-1)-1/(p:ℝ)) = 1/16-1/(N:ℝ) := by
  induction N,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    ring

lemma gain_linear {z : ℕ} (hz : 16 ≤ z) : gain z ≤ 16 * Real.exp 1 * log z := by
  let T := z.primesLE \ Nat.primesLE 16
  have hs : Nat.primesLE 16 ⊆ z.primesLE := by
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans hz,hp'⟩
  have hprime (p : ℕ) (hp : p∈T) : p.Prime :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hsmall (p : ℕ) (hp : p∈T) : p ≤ z :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1
  have hlarge (p : ℕ) (hp : p∈T) : 16 < p :=
    lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h,hprime p hp⟩)
  have ht := mertens_upper T hz hprime hlarge hsmall
  have hev : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hr : gain z = gain 16 * ∏ p∈T, (p:ℝ)/(p-1) := by
    unfold gain
    rw [mul_comm,prod_sdiff hs]

  have hu : ∑ p∈T, (1/((p:ℝ)-1)-1/(p:ℝ)) ≤ 1/16 := by
    have hi : T ⊆ Icc 17 z := fun p hp => mem_Icc.mpr ⟨hlarge p hp,hsmall p hp⟩
    refine (sum_le_sum_of_subset_of_nonneg hi ?_).trans
      ((reciprocal_tel hz).le.trans (sub_le_self _ (by positivity)))
    intro p hp _
    have h : (17:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  rw [sum_sub_distrib] at hu
  have hh : ∑ p∈T, 1/((p:ℝ)-1) ≤ 1+log (log z) := by linarith
  have he : ∏ p∈T, (p:ℝ)/(p-1) ≤ ∏ p∈T, Real.exp (1/((p:ℝ)-1)) := by
    apply prod_le_prod₀
    · intro p hp
      have h : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
      exact div_nonneg (by positivity) (by linarith)
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    have : (0:ℝ) < p-1 := by linarith
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    linarith
  rw [←Real.exp_sum] at he
  have hv := he.trans (Real.exp_le_exp.mpr hh)
  rw [Real.exp_add,Real.exp_log hev] at hv
  have hg : gain 16 ≤ 16 := by exact_mod_cast gain_all (by decide : 1 ≤ (16:ℕ))
  rw [hr,mul_assoc (16:ℝ)]
  refine mul_le_mul hg hv ?_ (by norm_num)
  refine prod_nonneg (fun p hp => ?_)
  have h : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
  exact div_nonneg (by positivity) (by linarith)

lemma gain_clamp (hz : 2 ≤ z) (hl : 16 ≤ log Y) (hu : z^48 ≤ Y) : gain z ≤ log Y := by
  by_cases hs : 16 ≤ z
  · have hp : (1:ℝ) < z := by exact_mod_cast hz
    have h₁ : log ((z:ℝ)^48) ≤ log Y :=
      log_le_log (by positivity) (by exact_mod_cast hu)
    rw [Real.log_pow] at h₁
    norm_num at h₁
    refine (gain_linear hs).trans ?_
    linarith only [h₁,mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (log_pos hp).le,
      log_pos hp]
  exact (gain_all (by omega : 1≤z)).trans
    ((show (z:ℝ)≤16 by exact_mod_cast (show z≤16 by omega)).trans hl)

#print axioms gain_linear
#print axioms gain_clamp
end
end Barycenter.Correlation


-- EWindow
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


/-- A subpower ceiling. For accuracy exponent r>0 it permits all sieve
levels up to exp(log Y / (r log log Y)) at the single anchored window. -/
def LogWindow : Prop :=
  ∀ r : ℕ, ∀ᶠ Y : ℕ in atTop, ∃ z : ℕ, 2 ≤ z ∧
    (r:ℝ)*log (log Y)*log z ≤ log Y ∧
    Uniform.small (place (theta-rough z) Y (Y/64)) (aim r (log Y))

theorem log_of_single (hs : SingleWindow) : LogWindow := by
  intro r
  obtain ⟨B,hB⟩ := hs r
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hB,Barycenter.Triple.log_bound ((r:ℝ)*B),hg.eventually_ge_atTop 1]
    with Y h hc hl
  change 1 ≤ log Y at hl
  obtain ⟨z,hz,hu,hs⟩ := h
  refine ⟨z,hz,?_,hs⟩
  have hp : 0 < log Y := by linarith
  have hv := log_le_log (by positivity : 0 < (z:ℝ)) hu
  rw [Real.log_pow] at hv
  have h₁ := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (Nat.cast_nonneg r) (log_nonneg hl))
  exact h₁.trans (le_trans (le_of_eq (by ring)) hc)

lemma window_depth (hz : 2≤z) (hy : 0<Y) (hm : (m:ℝ) ≤ r*log (log Y))
    (hc : (r:ℝ)*log (log Y)*log z ≤ log Y) : z^m ≤ Y := by
  have h₁ : (1:ℝ) < z := by exact_mod_cast hz
  have hv : log ((z:ℝ)^m) ≤ log Y := by
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_right hm (log_pos h₁).le).trans hc
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hv

lemma depth_budget (hl : 1000000 ≤ log X)
    (hw : 1 ≤ log Y) (hy : log X ≤ (log Y)^2)
    (hs : (2:ℝ)^t ≤ (log X)^(4*c+25)) :
    ((4*t:ℕ):ℝ) ≤ ((16*(4*c+25):ℕ):ℝ) * log (log Y) := by
  have hp : 0 < log X := by linarith
  have hq : 0 < log Y := by linarith
  have hv := log_le_log (by positivity) hs
  have hf := log_le_log hp hy
  rw [Real.log_pow,Real.log_pow] at hv
  rw [Real.log_pow] at hf
  have hi := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (4*c+25))
  have hj := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg t)
  push_cast at *
  linarith only [hv,hi,hj,Nat.cast_nonneg (α:=ℝ) t]

lemma radius_square (hZ : z^(4*t) ≤ Y) (hy : Y ≤ 16*X)
    (hl : 1000000 ≤ log X) (hL : (log X)^(2*reach c) ≤ ((X/64:ℕ):ℝ)) :
    ((z^(2*t):ℕ):ℝ) ≤ X/(log X)^(reach c) := by
  have hp : 0 < log X := by linarith
  have hv : ((z^(2*t):ℕ):ℝ)^2 ≤ 16*X := by
    norm_cast
    rw [←pow_mul,show 2*t*2 = 4*t by omega]
    exact hZ.trans hy
  have hf : ((log X)^(reach c))^2 * 16 ≤ X := by
    rw [←pow_mul,mul_comm (reach c)]
    exact (mul_le_mul_of_nonneg_right hL (by norm_num : (0:ℝ)≤16)).trans
      (by exact_mod_cast (show X/64*16≤X by omega))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hv (by positivity : 0≤((log X)^(reach c))^2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg X)]

#print axioms log_of_single
#print axioms depth_budget
#print axioms radius_square
end
end Barycenter.Correlation


-- ETruncate
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


lemma two_at_cut (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hg : gain Z ≤ 2*log X)
    (h₁ : (log X)^(4*b+24) ≤ (2:ℝ)^t) (h₂ : (2:ℝ)^t ≤ (log X)^(4*b+25))
    (hm : ((Z^(2*t):ℕ):ℝ) ≤ X/(log X)^(reach b))
    (hq : 2*(log X)^(reach b) ≤ X/(log X)^(reach b)) : TwoMinor X Z b := by
  refine ⟨shadowBad (10*X) Z t X (X / (log X)^(2*b+5)),?_,?_⟩
  · rw [tiny_form]
    exact shadowBad_cost (by omega) le_rfl hl hg h₁
  intro h hh he u hu hminor z y hz hp hy m hu'
  have hd : baseError (10*X) Z t h ≤ X/(log X)^(2*b+5) :=
    le_of_not_gt fun ht => he (mem_filter.mpr ⟨mem_range.mpr hh,ht⟩)
  obtain ⟨α,rfl,ha⟩ := minor_phase (by omega) (by linarith) hu hminor
  cases m with
  | zero =>
    simp only [linearSum,range_zero,sum_empty,norm_zero,tiny_form]
    have hv : 0 < log X := by linarith
    positivity
  | succ W =>
    have hw : W ≤ 10*X := by omega
    exact (two_norm hz hp hy hw t h α).trans
      (model_target hl hg (two_choose hx hl (hz.trans hp) hp hy h₂ hm hq hw ha) hd)


def budgetSet (X c t : ℕ) :=
  (Icc 2 (16*X)).filter fun z =>
    gain z ≤ 2*log X ∧ ((z^(2*t):ℕ):ℝ) ≤ X/(log X)^(reach c)

def depth (c : ℕ) := 16*(4*c+25)

lemma depth_entry (hx : 16 ≤ X) (hl : 1000000 ≤ log X)
    (hL : (log X)^(2*reach c) ≤ ((X/64:ℕ):ℝ))
    (ht : (2:ℝ)^t ≤ (log X)^(4*c+25))
    (hy : X ≤ Y*Y) (hu : Y≤16*X)
    (hz : 2≤z) (hs : (depth c:ℝ)*log (log Y)*log z ≤ log Y) :
    z ∈ budgetSet X c t := by
  obtain ⟨hw,hw'⟩ := adjacent_log (by omega : 0<X) hl hy
  have hf : 0 < Y := by
    by_contra h
    rw [show Y=0 by omega] at hy
    omega
  have h₁ : 16 ≤ log Y := by
    by_contra! hh
    linarith only [hl,hw',pow_le_pow_left₀ (by linarith only [hw] : 0 ≤ log Y) hh.le 2]
  have h₂ : 1 ≤ log (log Y) := (le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have h₃ : ((48:ℕ):ℝ) ≤ (depth c:ℝ)*log (log Y) := by
    have hi : (48:ℕ) ≤ depth c := by unfold depth;omega
    exact (Nat.cast_le.mpr hi).trans (le_mul_of_one_le_right (by positivity) h₂)
  have h₄ := window_depth hz hf h₃ hs
  have h₅ : z ≤ Y := (le_self_pow₀ (by omega) (by decide : (48:ℕ)≠0)).trans h₄
  have h₆ : log Y ≤ 2*log X := (log_le_log (by positivity) (by exact_mod_cast hu :
    (Y:ℝ)≤((16*X:ℕ):ℝ))).trans (log_stretch hx).2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hz,h₅.trans hu⟩,
    (gain_clamp hz h₁ h₄).trans h₆,
    radius_square (window_depth hz hf (depth_budget hl hw hw' ht) hs) hu hl hL⟩

theorem wide_two_minor (c : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ Z : ℕ, 2≤Z ∧ gain Z ≤ 2*log X ∧ TwoMinor X Z c ∧
      ∀ Y z : ℕ, X ≤ Y*Y → Y ≤ 16*X → 2≤z →
        (depth c:ℝ)*log (log Y)*log z ≤ log Y → z ≤ Z := by
  let R := precision (reach c)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (16:ℕ),hg.eventually_ge_atTop 1000000,
    level_exists R,precise_wave R,long_power (2*reach c)]
    with X hx hl hL hw hp
  change 1000000 ≤ log X at hl
  obtain ⟨z,k,hk⟩ := hL
  have hi := hk (16*X) (by omega) (by omega)
  obtain ⟨t,h₁,h₂,hm,hq⟩ := choose_cut hx hl hi
  obtain ⟨hz,hb,_⟩ := level_size hi
  have hf : z ≤ X/64 := (le_self_pow₀ (by omega) (by decide : (82:ℕ)≠0)).trans hb
  let S := budgetSet X c t
  have hu : S.Nonempty := ⟨z,mem_filter.mpr ⟨mem_Icc.mpr ⟨hz,by omega⟩,(hw z k hi).1,hm⟩⟩
  let Z := S.max' hu
  have hs : Z∈S := S.max'_mem hu
  obtain ⟨hr,hd,he⟩ := mem_filter.mp hs
  refine ⟨Z,(mem_Icc.mp hr).1,hd,two_at_cut hx hl hd h₁ h₂ he hq,?_⟩
  intro Y y hY hu' hy hs'
  exact S.le_max' y (depth_entry hx hl hp h₂ hY hu' hy hs')

#print axioms wide_two_minor
end
end Barycenter.Correlation


-- EDirect
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


lemma step_fixed {d : ℕ}
    (hx : 20 ≤ X) (hl : 1000000 ≤ log X) (hH : 0<H)
    (hv : (X:ℝ) ≤ 2*H*(log X)^(b+6))
    (hh : slack r (log X) ≤ H) (hu : X ≤ H*H)
    (hi : 64 ≤ i) (hY : Y=stepStart H i) (hy : Y ≤ 16*X)
    (hZ : gain Z ≤ 2*log X) (hr : z ≤ Z) (hd : 2*(b+6+1+10*r+16) ≤ d)
    (hs :
      Uniform.small (place (theta-rough z) Y (Y/64))
        (aim d (log Y))) :
    Uniform.small (parcel (theta-rough z) H i) (aim r (log X)) := by
  obtain ⟨h₁,h₂⟩ := step_big hi hY
  have hp : 0 < log X := by linarith
  obtain ⟨hw,hw'⟩ := adjacent_log (by omega : 0<X) hl
    (hu.trans (Nat.mul_le_mul h₂ h₂))
  rw [parcel,←hY]
  refine restrict_small hH h₁ (by linarith : 24 ≤ log X) hh (local_radius (by omega) hl hv hy)
    (by unfold aim;positivity) ?_ (fun n hn => balanced_limit hx ((gain_up hr).trans hZ) n (by omega)) hs
  unfold aim
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ hw hd)
  rw [pow_mul]
  exact pow_le_pow_left₀ hp.le hw' _


lemma scale_entry {d : ℕ} (hs : (d:ℝ)*log (log Y)*log z ≤ log Y)
    (hw : 1 ≤ log Y) (hd : depth c ≤ d) :
    (depth c:ℝ)*log (log Y)*log z ≤ log Y :=
  le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (log_nonneg hw)) (log_natCast_nonneg z)) hs

/-- One fixed accuracy at the given exponent suffices for each pair estimate. -/
theorem sharp_pair (b : ℕ)
    (hD : ∀ᶠ Y : ℕ in atTop, ∃ z : ℕ, 2 ≤ z ∧
      ((82*b+720:ℕ):ℝ)*log (log Y)*log z ≤ log Y ∧
      Uniform.small (place (theta-rough z) Y (Y/64)) (aim (82*b+720) (log Y))) :
    ∀ᶠ X : ℕ in atTop, PairMinor X b (20*b+220) := by
  let r := 4*b+20
  let c := b+5
  obtain ⟨Y₀,h₀⟩ := eventually_atTop.1 hD
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (Y₀*Y₀),eventually_ge_atTop (20:ℕ),
    hg.eventually_ge_atTop 1000000,subdivision (b+6) r,wide_two_minor c]
    with X h₁ hx hl hH hw
  change 1000000 ≤ log X at hl
  obtain ⟨H,hH,hu,hv,hh,ht⟩ := hH
  obtain ⟨Z,hZ,hZ',hm,hR⟩ := hw
  have hp : 0 < log X := by linarith
  have hfits (i : ℕ) (hi : 64 ≤ i) (hY : stepStart H i ≤ 16*X) :
      ∃ z : ℕ, 2 ≤ z ∧ z ≤ Z ∧ Uniform.small (parcel (theta-rough z) H i) (aim r (log X)) := by
    have h₂ : Y₀ ≤ H := by
      by_contra! h₄
      exact (Nat.not_lt_of_ge (h₁.trans ht)) (Nat.mul_self_lt_mul_self h₄)
    have h₃ := (step_big hi (rfl : stepStart H i = stepStart H i)).2
    have h₄ := ht.trans (Nat.mul_le_mul h₃ h₃)
    have h₅ := (adjacent_log (by omega : 0<X) hl h₄).1
    obtain ⟨z,hz,hd,hs⟩ := h₀ _ (h₂.trans h₃)
    have hr := hR _ _ h₄ hY hz (scale_entry hd h₅ (by unfold depth c;omega))
    exact ⟨z,hz,hr,step_fixed hx hl hH hv hh ht hi rfl hY hZ' hr (by unfold r;omega) hs⟩
  obtain ⟨P,hP,hf⟩ := fit_collection hZ hfits
  rw [show 20*b+220 = reach c by unfold reach c;omega]
  exact pair_of_patches hx hH hl hu hv (by unfold aim;positivity)
    (by unfold aim r;rw [one_div,inv_mul_cancel₀ (by positivity)]) (by unfold c;omega)
    hZ' hm hP hf

def FixedMinor : Prop :=
  ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, PairMinor X b (20*b+220)

theorem fixed_of_log (hs : LogWindow) : FixedMinor :=
  fun b => sharp_pair b (hs _)

theorem prime_of_log (hs : LogWindow) : PrimeCancellation :=
  fun b => ⟨20*b+220,fixed_of_log hs b⟩

theorem log_iff_fourth : LogWindow ↔ FourthCancellation :=
  ⟨fun h => fourth_of_prime (prime_of_log h),
    fun h => log_of_single (single_iff_fourth.mpr h)⟩

theorem fixed_iff_prime : FixedMinor ↔ PrimeCancellation :=
  ⟨fun h b => ⟨20*b+220,h b⟩,fun h => fixed_of_log (log_iff_fourth.mpr (fourth_of_prime h))⟩

#print axioms sharp_pair
#print axioms fixed_of_log
#print axioms log_iff_fourth
#print axioms fixed_iff_prime
end
end Barycenter.Correlation

