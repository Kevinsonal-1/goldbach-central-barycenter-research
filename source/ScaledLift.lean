import LargeLift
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


def AlignedLong (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ b U : ℕ, ∃ A : ℕ, U ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ z k : ℕ,
    Level (16*X) z k (8*A+400) → ∃ E : Finset ℕ, Long (w z) X (X/64) ((log X)^b) E

lemma aligned_mangoldt (hs : PrimeCancellation) : AlignedLong mob := by
  intro b U
  obtain ⟨a,ha⟩ := hs (2*b+1)
  let r := 2*(b+a+U)+1
  refine ⟨45*(b+a+U)+112,by omega,?_⟩
  rw [show 8*(45*(b+a+U)+112)+400=precision (reach r) by unfold precision reach r;omega]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,cross_level (reach r),major_uniform (reach r),rough_minor_event r,
    tiny_event b,width_event b,hlog.eventually_ge_atTop 2,eventually_ge_atTop (11:ℕ)]
    with X h hc hm hf ht hw hl hx
  intro z k hk
  exact strip_model hx hl (level_size hk).1 hw.2 ht (show b≤r by unfold r;omega)
    (by unfold reach r;omega) (hm z k hk) (hc z k hk).2 h (hf z k hk)

lemma aligned_theta (hs : PrimeCancellation) : AlignedLong (fun z => theta-rough z) := by
  intro b U
  obtain ⟨A,hA,hB⟩ := aligned_mangoldt hs (b+1) U
  refine ⟨A,hA,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hB,precise_wave (8*A+400),power_event b,hg.eventually_ge_atTop 2,
    eventually_ge_atTop (11:ℕ)] with X hh hz hv hl hx
  change 2 ≤ log X at hl
  intro z k hk
  obtain ⟨E,hc⟩ := hh z k hk
  have hw := (hz z k hk).1
  have hp : 0 < log X := by linarith
  have hL := level_up hl (Nat.cast_nonneg (α:=ℝ) (X/64)) b
  refine ⟨E,?_,fun h he hE u hu => ?_⟩
  · exact hc.1.trans (hL.trans (half_le_self (by positivity)))
  have h₁ := prime_sum_cost hx (by omega : h≤X) hw hu
  rw [norm_sub_rev] at h₁
  have h₂ := (hc.2 h he hE u hu).trans hL
  have h₃ : 64*Real.sqrt X*(log X)^2 ≤ ((X/64:ℕ):ℝ)/((log X)^b)^2/2 := by
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith only [hv]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_halves _))

def AlignedWindows : Prop :=
  ∀ r U : ℕ, ∃ A : ℕ, U ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ z k : ℕ,
    Level (16*X) z k (8*A+400) → ∀ J ≤ 8*X,
      Uniform.small (place (theta-rough z) (J-X/64) (X/64)) (aim r (log X))

theorem aligned_windows (hs : PrimeCancellation) : AlignedWindows := by
  intro r U
  obtain ⟨A,hA,hB⟩ := aligned_theta hs (8*r+13) U
  refine ⟨A,hA,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hB,precise_wave (8*A+400),log_event r,hg.eventually_ge_atTop 24,
    eventually_ge_atTop (11:ℕ)] with X hh hz hv hl hx
  intro z k hk a ha
  obtain ⟨E,hc⟩ := hh z k hk
  have hi := lift_of_long hx hl (by omega : 5*(X/64) ≤ X) ha
    (hz z k hk).1 hv hc
  rwa [support_shift] at hi


theorem largeLift_even (hs : PolyWindows) (b U : ℕ) :
    ∃ D : ℕ, U ≤ D ∧ ∀ᶠ t : ℕ in atTop, ∀ z k : ℕ,
      Level (8192*t) z k (8*D+400) →
      Uniform.small (largeLift t z) (1/(log t)^b) := by
  obtain ⟨D,hD,hv⟩ := aligned_windows (prime_of_windows hs) b U
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 hv
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop t₀,eventually_ge_atTop (2:ℕ)] with t h ht
  intro z k hk
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hp : log t ≤ log (512*t:ℕ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show t≤512*t by omega))
  have hj := h₀ (512*t) (by omega) z k
    (by rwa [show 16*(512*t) = 8192*t by omega]) 0 (by omega)
  rw [Nat.zero_sub] at hj
  have hw : 0 < log (512*t:ℕ) := hl.trans_le hp
  unfold largeLift
  refine liftSegment_small (H:=512*t/64) (by omega) (by omega) ?_
  exact relax_small (by positivity)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl.le hp _)) hj



def scaledLift (t z : ℕ) (x : ZMod (128*t+1)) : ℝ :=
  -localDensity z.primesLE * largeLift t z x

theorem scaledLift_at (ht : 0<t) (hn : n ≤ 16*t) :
    (scaledLift t z (n:ZMod (128*t+1)):ℂ) = (rwgt z.primesLE - pwgt z) n := by
  have hi : (theta n:ℂ) = primeOnly n := by
    unfold theta primeOnly
    split <;> simp
  have hh : (gain z:ℂ)*(localDensity z.primesLE:ℂ) = 1 := by exact_mod_cast gain_inverse z
  rw [scaledLift,largeLift_at ht hn,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub,
    hi,rough_rwgt,Pi.sub_apply,pwgt]
  linear_combination (rwgt z.primesLE n)*hh

lemma cube_scale_factor (f : ZMod N → ℝ) (A : ℝ) :
    Uniform.cube (fun x => A*f x) = A^8 * Uniform.cube f := by
  simp only [Uniform.cube,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  unfold box4 diff
  ring

lemma scaledLift_small (hs : Uniform.small (largeLift t z) δ) :
    Uniform.small (scaledLift t z) δ := by
  unfold scaledLift Uniform.small
  rw [cube_scale_factor]
  have hv : (-localDensity z.primesLE)^8 ≤ 1 := by
    rw [show (-localDensity z.primesLE)^8 = (localDensity z.primesLE)^8 by ring]
    exact pow_le_one₀ (density_unit z).1 (density_unit z).2
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (-localDensity z.primesLE)^8)).trans ?_
  exact mul_le_of_le_one_left (by positivity) hv

theorem scaledLift_windows (hs : PolyWindows) (d U : ℕ) :
    ∃ b : ℕ, U ≤ b ∧ ∀ᶠ t : ℕ in atTop, ∀ z k : ℕ,
      Level (8192*t) z k (8*b+400) →
      Uniform.small (scaledLift t z) (1/(log t)^d) := by
  obtain ⟨b,hb,h⟩ := largeLift_even hs d U
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with t ht
  exact fun z k hk => scaledLift_small (ht z k hk)

#print axioms largeLift_even
#print axioms scaledLift_at
#print axioms scaledLift_small
#print axioms scaledLift_windows
end
end Barycenter.Correlation

