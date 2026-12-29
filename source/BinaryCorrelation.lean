-- An equivalence on disjoint intervals [2^k,2^(k+1)) only.
import LogCorrelation

-- SBound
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


omit [NeZero N] in
lemma cap_slice (hn : a+m ≤ N) (hc : ∀ x<N, |w x| ≤ L) (hu : ‖u‖=1) :
    ‖linearSum w a m u‖ ≤ (m:ℝ)*L := by
  refine (norm_sum_le _ _).trans ?_
  have ht (x : ℕ) (hx : x∈range m) :
      ‖(w (a+x):ℂ)*u^(a+x)‖ ≤ L := by
    have := mem_range.mp hx
    rw [norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hc _ (by omega)
  exact (sum_le_sum ht).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

/-- Arbitrary subintervals, including ones ending exactly at the right edge. -/
lemma inclusive_slice (hm : m ≤ 4*H) (hn : a+m ≤ N)
    (hv : 1 ≤ K) (hh : K ≤ (H:ℝ)) (hl : 1 ≤ L)
    (hc : ∀ x<N, |w x| ≤ L^2)
    (hg : ∀ v : ℂ, ‖v‖=1 → ‖linearSum w 0 N v‖ ≤ H/K^2)
    (hu : ‖u‖=1) :
    ‖linearSum w a m u‖ ≤ 7*L^2/K*H := by
  obtain ⟨q,hq,_,h₁,h₂⟩ := select_r hv hh
  have hp : 0 < K := by linarith
  have ht : q*L^2 ≤ L^2/K*H := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg L)]
  by_cases he : m ≤ q
  · exact (cap_slice hn hc hu).trans ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast he : (m:ℝ)≤q) (sq_nonneg L)).trans (ht.trans
        (by rw [show 7*L^2/K*H = 7*(L^2/K*H) by ring];linarith only [show 0 ≤ L^2/K*H by positivity])))
  have hq' : q ≤ m := by omega
  have hh' : a+(m-q)+q ≤ N := by omega
  have hj := interval_le hh' (by positivity) (sq_nonneg _) hc hg hu
  have hf := smooth_algebra (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast (show m-q ≤ 4*H by omega) : ((m-q:ℕ):ℝ) ≤ 4*H)
    (by positivity) hv h₁ h₂ hl hj
  have hs := line_split w a (m-q) q u
  rw [Nat.sub_add_cancel hq'] at hs
  rw [hs]
  exact (norm_add_le _ _).trans ((add_le_add hf ((cap_slice hh' hc hu).trans ht)).trans_eq
    (by ring))

lemma slide_rate (hl : 28 ≤ L) (r : ℕ) : 7*(2*L)^2/slack r L ≤ spare r L := by
  have hp : 0<L := by linarith
  unfold slack spare
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show 8*r+13=8*r+10+3 by omega,pow_add L (8*r+10)]
  linarith only [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ L^(8*r+10)*L^2 by positivity)]

#print axioms inclusive_slice
end
end Barycenter.Correlation


-- SScale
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


def Binary (m : ℕ) : Prop := ∃ i : ℕ, m = 2^i

lemma binary_fit (hi : 0 < i) : ∃ v : ℕ, Binary v ∧ v ≤ i ∧ i < 2*v := by
  refine ⟨2^Nat.log 2 i,⟨_,rfl⟩,Nat.pow_log_le_self 2 hi.ne',?_⟩
  simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) i

lemma binary_cut (hv : 1 ≤ K) (hh : K ≤ (X:ℝ)) :
    ∃ H : ℕ, Binary H ∧ 0<H ∧ H*K ≤ (X:ℝ) ∧ (X:ℝ) ≤ 2*H*K := by
  have hp : 0 < K := by linarith
  let m := ⌊(X:ℝ)/K⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ hp,one_mul];exact hh)
  obtain ⟨H,hB,h₁,h₂⟩ := binary_fit hm
  have h₃ : (H:ℝ) ≤ (X:ℝ)/K :=
    (Nat.cast_le.mpr h₁).trans (Nat.floor_le (by positivity))
  have h₄ : (X:ℝ)/K < m+1 := Nat.lt_floor_add_one _
  have h₅ : (m:ℝ)+1 ≤ 2*H := by exact_mod_cast (show m+1≤2*H by omega)
  exact ⟨H,hB,by omega,(le_div_iff₀ hp).mp h₃,(div_le_iff₀ hp).mp (h₄.le.trans h₅)⟩

lemma binary_subdivision (A r : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ H : ℕ, Binary H ∧ 0<H ∧ (H:ℝ)*(log X)^A ≤ X ∧
      (X:ℝ) ≤ 2*H*(log X)^A ∧ slack r (log X) ≤ H ∧ X ≤ H*H := by
  let d := 8*r+13+A+A
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [long_power d,hg.eventually_ge_atTop 1] with X h hl
  change 1 ≤ log X at hl
  have hp : 0 < log X := by linarith
  have hh : (log X)^d*64 ≤ X := by
    refine (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤64)).trans ?_
    exact_mod_cast Nat.div_mul_le_self X 64
  have hk : (log X)^A ≤ X := by
    refine (pow_le_pow_right₀ hl (show A ≤ d by unfold d;omega)).trans ?_
    linarith only [hh,show 0 ≤ (log X)^d by positivity]
  obtain ⟨H,hB,hH,h₁,h₂⟩ := binary_cut (one_le_pow₀ hl) hk
  have h₃ : 2*(log X)^(8*r+13+A) ≤ H := by
    apply (mul_le_mul_iff_left₀ (show 0 < (log X)^A by positivity)).mp
    unfold d at hh
    rw [pow_add _ (8*r+13+A) A] at hh
    linarith only [hh,h₂,show 0 ≤ (log X)^(8*r+13+A)*(log X)^A by positivity]
  have h₄ : (log X)^(8*r+13) ≤ H :=
    (pow_le_pow_right₀ hl (by omega : 8*r+13≤8*r+13+A)).trans (by linarith)
  have h₅ : 2*(log X)^A ≤ H :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega : A≤8*r+13+A))
      (by norm_num : (0:ℝ)≤2)).trans h₃
  refine ⟨H,hB,hH,h₁,h₂,h₄,?_⟩
  have ht : (X:ℝ) ≤ H*H := by linarith only [h₂,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg H)]
  exact_mod_cast ht



lemma binary_cover (_hH : 0<H) (hb : Binary H) (hi : 64 ≤ i) :
    ∃ Y : ℕ, Binary Y ∧ H ≤ Y ∧ Y ≤ stepStart H i ∧
      stepStart H i+4*H ≤ Y+4*(Y/4) := by
  obtain ⟨v,hv,h₁,h₂⟩ := binary_fit (by omega : 0 < i)
  have h₃ : 1 ≤ v := by omega
  let Y := 4*H*v
  have hy : Binary Y := by
    obtain ⟨k,hk⟩ := hb
    obtain ⟨r,hr⟩ := hv
    refine ⟨2+k+r,?_⟩
    unfold Y
    rw [hk,hr,pow_add,pow_add]
    norm_num
  have hh : 4*H ≤ Y := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4*H) h₃
  refine ⟨Y,hy,by omega,Nat.mul_le_mul_left (4*H) h₁,?_⟩
  have hm := Nat.mul_le_mul_left (4*H) (show i+1 ≤ 2*v by omega)
  have he : Y/4 = H*v := by
    unfold Y
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  rw [he]
  unfold Y stepStart
  rw [Nat.mul_succ,show 4*H*(2*v)=4*H*v+4*(H*v) by ring] at hm
  exact hm

#print axioms binary_subdivision
#print axioms binary_cover
end
end Barycenter.Correlation


-- SInternal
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


lemma internal_local (ha : a ≤ Y) (hbig : Y+4*H ≤ a+4*J) (hl : 28 ≤ L) (hh : slack r L ≤ H)
    (hc : ∀ n<a+4*J, |w n| ≤ 2*L) :
    Local w Y H (spare r L)
      (localExceptional w a J ((H:ℝ)/(slack r L)^2)) := by
  intro h h₀ he u hu
  have h₁ := (power_fit r (by linarith : 24≤L)).1
  have h₂ := slide_rate hl r
  have hi : h<4*J := by omega
  let _ : NeZero (4*J-h) := ⟨by omega⟩
  let g := fun n => delta w h (a+n)
  have hf (v : ℂ) (hv : ‖v‖=1) :
      ‖linearSum g 0 (4*J-h) v‖ ≤ H/(slack r L)^2 := by
    rw [←linear_rebase _ a _ hv]
    exact outside_local (by positivity) hi he hv
  have hp (n : ℕ) (hn : n < 4*J-h) : |g n| ≤ (2*L)^2 := by
    rw [show g n = w (a+n)*w (a+n+h) by rfl,abs_mul,sq]
    exact mul_le_mul (hc _ (by omega)) (hc _ (by omega)) (abs_nonneg _) (by linarith)
  have hi' : ‖linearSum (delta w h) Y (4*H-h) u‖ = ‖linearSum g (Y-a) (4*H-h) u‖ := by
    rw [linear_rebase _ Y _ hu,linear_rebase g (Y-a) _ hu]
    have heq : (fun n => g (Y-a+n)) = (fun n => delta w h (Y+n)) := by
      funext n
      unfold g
      rw [show a+(Y-a+n) = Y+n by omega]
    rw [heq]
  rw [hi']
  exact (inclusive_slice (a:=Y-a) (m:=4*H-h) (by omega) (by omega) h₁ hh (by linarith : 1≤2*L)
    hp hf hu).trans (mul_le_mul_of_nonneg_right h₂ (by positivity))


theorem internal_small (hH : 0 < H) (ha : a ≤ Y) (hbig : Y+4*H ≤ a+4*J) (hl : 28 ≤ L)
    (hh : slack r L ≤ H) (hn : ((16*J+1:ℕ):ℝ) ≤ H*L^q)
    (hd : 0 ≤ δ) (hs : δ ≤ 1/L^(q+10*r+16))
    (hc : ∀ n<a+4*J, |w n| ≤ 2*L) (hu : Uniform.small (place w a J) δ) :
    Uniform.small (place w Y H) (aim r L) := by
  have hp : 0 < L := by linarith
  obtain ⟨_,h₁,_,_,h₂⟩ := power_fit r (by linarith : 24 ≤ L)
  refine small_of_local h₁ (by positivity : 0 ≤ 2*L) (fun n h => hc n (by omega)) ?_
    (internal_local ha hbig hl hh hc) h₂
  apply (mul_le_mul_iff_left₀ (show 0 < ((H:ℝ)/(slack r L)^2)^4 by unfold slack;positivity)).mp
  exact (local_count _ _ _ _).trans ((local_small hu).trans
    (restrict_budget (by positivity) (by positivity) (by linarith : 24 ≤ L) hn hd hs))

#print axioms internal_local
#print axioms internal_small
end
end Barycenter.Correlation


-- SStep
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


lemma cap_binary (hx : 32 ≤ X) (hg : gain z ≤ 2*log X)
    (hn : n < 32*X) : |(theta-rough z) n| ≤ 2*log X := by
  have h₁ : theta n ≤ 2*log X := by
    apply theta_le (by positivity)
    rw [two_mul,exp_add,exp_log (by positivity)]
    exact_mod_cast (show n ≤ X*X by nlinarith)
  have h₂ := rough_bounds z n
  rw [Pi.sub_apply,abs_le]
  constructor <;> linarith [theta_nonneg n]

lemma binary_radius {d : ℕ} (hx : 1 ≤ X) (hl : 1000000 ≤ log X)
    (hv : (X:ℝ) ≤ 2*H*(log X)^d) (hy : Y≤16*X) :
    ((16*(Y/4)+1:ℕ):ℝ) ≤ H*(log X)^(d+1) := by
  have hi : ((16*(Y/4)+1:ℕ):ℝ) ≤ 65*X := by exact_mod_cast (show 16*(Y/4)+1≤65*X by omega)
  rw [pow_succ]
  have hp : 0 < log X := by linarith
  refine hi.trans ?_
  linarith only [hv,mul_le_mul_of_nonneg_left (show 130 ≤ log X by linarith)
    (show 0 ≤ (H:ℝ)*(log X)^d by positivity)]

lemma binary_step {d : ℕ}
    (hx : 32 ≤ X) (hl : 1000000 ≤ log X) (hH : 0<H)
    (hv : (X:ℝ) ≤ 2*H*(log X)^(b+6))
    (hh : slack r (log X) ≤ H) (hu : X ≤ Y*Y)
    (ha : Y ≤ stepStart H i) (he : stepStart H i + 4*H ≤ Y+4*(Y/4)) (hy : Y ≤ 16*X)
    (hZ : gain Z ≤ 2*log X) (hr : z ≤ Z) (hd : 2*(b+6+1+10*r+16) ≤ d)
    (hs : Uniform.small (place (theta-rough z) Y (Y/4)) (aim d (log Y))) :
    Uniform.small (parcel (theta-rough z) H i) (aim r (log X)) := by
  have hp : 0 < log X := by linarith
  obtain ⟨hw,hw'⟩ := adjacent_log (by omega : 0<X) hl hu
  refine internal_small hH ha he (by linarith : 28 ≤ log X) hh (binary_radius (by omega) hl hv hy)
    (by unfold aim;positivity) ?_ (fun _ hn => cap_binary hx ((gain_up hr).trans hZ) (by omega)) hs
  unfold aim
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ hw hd)
  rw [pow_mul]
  exact pow_le_pow_left₀ hp.le hw' _

#print axioms binary_step
end
end Barycenter.Correlation


-- SGround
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


/-- Check just the disjoint dyadic intervals [2^k,2^(k+1)).
The sieve level can be chosen separately at each power of two. -/
def BinaryWindow : Prop :=
  ∀ r : ℕ, ∀ᶠ Y : ℕ in atTop, Binary Y → ∃ z : ℕ, 2 ≤ z ∧
    (r:ℝ)*log (log Y)*log z ≤ log Y ∧
    Uniform.small (place (theta-rough z) Y (Y/4)) (aim r (log Y))

theorem binary_pair (b : ℕ)
    (hD : ∀ᶠ Y : ℕ in atTop, Binary Y → ∃ z : ℕ, 2 ≤ z ∧
      ((82*b+720:ℕ):ℝ)*log (log Y)*log z ≤ log Y ∧
      Uniform.small (place (theta-rough z) Y (Y/4)) (aim (82*b+720) (log Y))) :
    ∀ᶠ X : ℕ in atTop, PairMinor X b (20*b+220) := by
  let r := 4*b+20
  let c := b+5
  obtain ⟨Y₀,h₀⟩ := eventually_atTop.1 hD
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (Y₀*Y₀),eventually_ge_atTop (32:ℕ),
    hg.eventually_ge_atTop 1000000,binary_subdivision (b+6) r,wide_two_minor c]
    with X h₁ hx hl hH hw
  change 1000000 ≤ log X at hl
  obtain ⟨H,hB,hH,hu,hv,hh,ht⟩ := hH
  obtain ⟨Z,hZ,hZ',hm,hR⟩ := hw
  have hp : 0 < log X := by linarith
  have hfits (i : ℕ) (hi : 64 ≤ i) (hY : stepStart H i ≤ 16*X) :
      ∃ z : ℕ, 2 ≤ z ∧ z ≤ Z ∧ Uniform.small (parcel (theta-rough z) H i) (aim r (log X)) := by
    have h₂ : Y₀ ≤ H := by
      by_contra! h₄
      exact (Nat.not_lt_of_ge (h₁.trans ht)) (Nat.mul_self_lt_mul_self h₄)
    obtain ⟨Y,hb,h₃,ha,he⟩ := binary_cover hH hB hi
    have h₄ := ht.trans (Nat.mul_le_mul h₃ h₃)
    have h₅ := (adjacent_log (by omega : 0<X) hl h₄).1
    obtain ⟨z,hz,hd,hs⟩ := h₀ _ (h₂.trans h₃) hb
    have hr := hR _ _ h₄ (ha.trans hY) hz (scale_entry hd h₅ (by unfold depth c;omega))
    exact ⟨z,hz,hr,binary_step hx hl hH hv hh h₄ ha he (ha.trans hY) hZ' hr (by unfold r;omega) hs⟩
  obtain ⟨P,hP,hf⟩ := fit_collection hZ hfits
  rw [show 20*b+220 = reach c by unfold reach c;omega]
  exact pair_of_patches (by omega : 20≤X) hH hl hu hv (by unfold aim;positivity)
    (by unfold aim r;rw [one_div,inv_mul_cancel₀ (by positivity)]) (by unfold c;omega)
    hZ' hm hP hf


theorem fixed_of_binary (hs : BinaryWindow) : FixedMinor :=
  fun b => binary_pair b (hs _)

theorem fourth_of_binary (hs : BinaryWindow) : FourthCancellation :=
  fourth_of_prime (fixed_iff_prime.mp (fixed_of_binary hs))

#print axioms binary_pair
#print axioms fixed_of_binary
#print axioms fourth_of_binary
end
end Barycenter.Correlation


-- SBack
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


lemma cast_place (he : H=J) (hs : Uniform.small (place w a H) δ) :
    Uniform.small (place w a J) δ := by
  subst J
  exact hs

theorem binary_of_level (hs : LevelWindows) : BinaryWindow := by
  intro r
  obtain ⟨D,_,hD⟩ := hs r 0
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 hD
  obtain ⟨m₀,hm⟩ := eventually_atTop.1 (level_exists D)
  let B := 2*(2*(2*(D+6)+2))
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop m₀,
    eventually_ge_atTop (16:ℕ),hg.eventually_ge_atTop 2,
    Barycenter.Triple.log_bound ((r:ℝ)*B)] with Y hn hm' hy hl hc
  intro _
  change 2 ≤ log Y at hl
  obtain ⟨z,k,hk⟩ := hm (16*Y) (by omega)
  have hs' := hk (16*(16*Y)) (by omega) (by omega)
  have hz := (level_size hs').1
  obtain ⟨h₁,h₂⟩ := log_stretch hy
  have h₃ : 2 ≤ log (16*Y:ℕ) := hl.trans h₁
  have hi : (z:ℝ) ≤ (log Y)^B := by
    refine (level_cap (by omega : 16≤16*Y) h₃ hs').trans ?_
    unfold B
    rw [pow_mul (log Y) 2]
    have he : 2*log Y ≤ (log Y)^2 := by nlinarith only [hl]
    exact pow_le_pow_left₀ (by linarith) (h₂.trans he) _
  refine ⟨z,hz,?_,?_⟩
  · have hv := log_le_log (by positivity : 0 < (z:ℝ)) hi
    rw [Real.log_pow] at hv
    have hu := mul_le_mul_of_nonneg_left hv
      (mul_nonneg (Nat.cast_nonneg r) (log_nonneg (by linarith : 1 ≤ log Y)))
    exact hu.trans (le_trans (le_of_eq (by ring)) hc)
  have hj := h₀ (16*Y) (by omega) z k hs' (Y+16*Y/64) (by omega)
  rw [Nat.add_sub_cancel] at hj
  refine cast_place (by omega : 16*Y/64=Y/4) ?_
  exact relax_small (by positivity)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith : 0≤log Y) h₁ _)) hj

theorem binary_iff_fourth : BinaryWindow ↔ FourthCancellation :=
  ⟨fourth_of_binary,fun h => binary_of_level (level_iff_fourth.mpr h)⟩

theorem binary_iff_windows : BinaryWindow ↔ PolyWindows :=
  binary_iff_fourth.trans windows_iff_fourth.symm

theorem binary_iff_log : BinaryWindow ↔ LogWindow :=
  binary_iff_fourth.trans log_iff_fourth.symm

theorem dyadic_of_binary (hs : BinaryWindow) : DyadicUniformity :=
  dyadic_of_fourth (fourth_of_binary hs)

#print axioms binary_iff_fourth
#print axioms binary_iff_windows
#print axioms binary_iff_log
#print axioms dyadic_of_binary
end
end Barycenter.Correlation

