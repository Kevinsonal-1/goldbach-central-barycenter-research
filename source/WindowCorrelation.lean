-- A single polylogarithmic sieve level on shortened consecutive windows
-- implies the unweighted fourth moment and the finite-grid peak bound.
import GridCorrelation
import PolyWindows

-- UMixed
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


def mixed (f g : ZMod N → ℝ) (h x : ZMod N) := f x * g (x+h)

omit [NeZero N] in
lemma mixed_box (f g : ZMod N → ℝ) (h d e x : ZMod N) :
    box4 (mixed f g h) d e x = box4 f d e x * box4 g d e (x+h) := by
  simp only [mixed,box4,diff,add_right_comm x h,add_right_comm (x+e) h]
  ring

lemma mixed_sum (f g : ZMod N → ℝ) :
    ∑ h, moment (mixed f g h) =
      ∑ d, ∑ e, auto (diff f d) e * auto (diff g d) e := by
  simp_rw [box_moment,mixed_box]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm,auto,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [←mul_sum]
  have ht := Equiv.sum_comp (Equiv.addLeft x) (box4 g d e)
  exact congrArg (fun a => box4 f d e x * a) ht

theorem mixed_cauchy (f g : ZMod N → ℝ) :
    (∑ h, moment (mixed f g h))^2 ≤ Uniform.cube f * Uniform.cube g := by
  rw [mixed_sum,cube_auto,cube_auto]
  have hh := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ)
    (fun p : ZMod N × ZMod N => auto (diff f p.1) p.2)
    (fun p : ZMod N × ZMod N => auto (diff g p.1) p.2)
  simp only [sum_product] at hh
  exact hh

lemma small_cap (hf : cap f L) : Uniform.small f L :=
  small_of_few (K:=0) (η:=L^2) (E:=∅) hf
    (fun h _ k => freq_le (hf.diffsq h) k) (by simp) (by exact le_of_eq (by ring))

def mixedMass (f g : ZMod N → ℝ) (h : ZMod N) :=
  (N:ℝ) * moment (mixed f g h)

lemma mixed_nonneg (f g : ZMod N → ℝ) (h : ZMod N) : 0 ≤ mixedMass f g h :=
  mul_nonneg (Nat.cast_nonneg _) (moment_nonneg _)

lemma mixed_tone (hf : short f) (g : ZMod N → ℝ) (h : ZMod N) (hu : ‖u‖=1) :
    ‖tone (mixed f g h) u‖^4 ≤ mixedMass f g h :=
  tone_four (fun x hx => hf x (left_ne_zero_of_mul hx)) hu

lemma small_mixed (hf : Uniform.small f δ) (hg : Uniform.small g η) :
    ∑ h, mixedMass f g h ≤ δ^4*η^4*(N:ℝ)^5 := by
  unfold mixedMass
  rw [←mul_sum]
  unfold Uniform.small at hf hg
  rw [ZMod.card] at hf hg
  have hp : 0 ≤ Uniform.cube g := by
    rw [cube_auto]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ht : ∑ h, moment (mixed f g h) ≤ δ^4*η^4*(N:ℝ)^4 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact ((mixed_cauchy f g).trans (mul_le_mul hf hg hp (by positivity))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N)).trans_eq (by ring)

#print axioms mixed_cauchy
#print axioms small_mixed
end
end Barycenter.Correlation


-- UPoly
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

open Barycenter.Triple

lemma rough_below {Z : ℕ} (hz : 2 ≤ z) (hu : z ≤ Z) (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hg : gain z ≤ 2*log X)
    (hs : Level (16*X) Z k (precision (reach b))) : RoughMinor X z b := by
  let W := 10*X-1
  obtain ⟨t,h₁,h₂,hm,hq⟩ := choose_cut hx hl hs
  have hw : W ≤ 10*X := by unfold W;omega
  have hm' : ((z^(2*t):ℕ):ℝ) ≤ X/(log X)^(reach b) := by
    exact (show ((z^(2*t):ℕ):ℝ) ≤ ((Z^(2*t):ℕ):ℝ) by exact_mod_cast Nat.pow_le_pow_left hu _).trans hm
  refine ⟨debris W z t X (X / (log X)^(2*b+5)),?_,?_⟩
  · rw [tiny_form]
    exact debris_cost (by omega) hw hl hg h₁
  intro h hh he u hu hminor
  have hd : loss W z t h ≤ X/(log X)^(2*b+5) :=
    le_of_not_gt fun ht => he (mem_filter.mpr ⟨mem_range.mpr hh,ht⟩)
  obtain ⟨α,rfl,ha⟩ := minor_phase (by omega) (by linarith) hu hminor
  have hr := rough_norm hz W t h α
  rw [show W+1=10*X by unfold W;omega] at hr
  exact hr.trans (model_target hl hg (choose_light hx hl hz h₂ hm' hq hw ha) hd)



theorem poly_rough (b B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, 2 ≤ z → (z:ℝ) ≤ (log X)^B → gain z ≤ 2*log X →
    RoughMinor X z (b+B) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (16:ℕ),hlog.eventually_ge_atTop 1000000,
    level_exists (precision (reach (b+B)))] with X hx hl hs
  change 1000000 ≤ log X at hl
  obtain ⟨Z,k,hk⟩ := hs
  have hi := hk (16*X) (by omega) (by omega)
  intro z hz hu hg
  have hZ : z ≤ Z := by
    have hr := (log_stretch hx).1
    have hm : (log X)^B ≤ (Z:ℝ) := by
      refine le_trans ?_ hi.2.2.1
      exact (pow_le_pow_left₀ (by positivity) hr _).trans
        (pow_le_pow_right₀ (by linarith) (by unfold precision reach;omega))
    exact_mod_cast hu.trans hm
  exact rough_below hz hZ hx hl hg hi

#print axioms poly_rough
end
end Barycenter.Correlation


-- UInverse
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


def clipped (n : ℕ) := log (max 2 n : ℕ)
def invertLog (h n : ℕ) := (clipped n * clipped (n+h))⁻¹
def rising (h n : ℕ) := 4 - invertLog h n

lemma clip_min (n : ℕ) : 1/2 ≤ clipped n := by
  have hh : log (2:ℕ) ≤ clipped n :=
    log_le_log (by positivity) (by exact_mod_cast le_max_left _ _)
  push_cast at hh
  linarith [Real.log_two_gt_d9]

lemma clip_pos (n : ℕ) : 0 < clipped n := by linarith [clip_min n]

lemma clip_step (n : ℕ) : clipped n ≤ clipped (n+1) :=
  log_le_log (by positivity) (by exact_mod_cast (show max 2 n ≤ max 2 (n+1) by omega))

lemma rising_step (h n : ℕ) : rising h n ≤ rising h (n+1) := by
  unfold rising invertLog
  rw [add_right_comm n 1 h]
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (mul_pos (clip_pos n) (clip_pos (n+h)))
    (mul_le_mul (clip_step n) (clip_step _) (clip_pos _).le (clip_pos _).le) |>
      fun he => by simpa only [one_div] using he

lemma rising_bound (h n : ℕ) : 0 ≤ rising h n ∧ rising h n ≤ 4 := by
  have hh := mul_le_mul (clip_min n) (clip_min (n+h)) (by norm_num) (clip_pos n).le
  unfold rising invertLog
  rw [sub_nonneg,inv_le_iff_one_le_mul₀ (mul_pos (clip_pos _) (clip_pos _))]
  exact ⟨by linarith,sub_le_self _ (inv_nonneg.mpr (mul_pos (clip_pos _) (clip_pos _)).le)⟩

lemma indicator_recovery (h n : ℕ) :
    delta indicator h n = 4*delta theta h n - delta theta h n*rising h n := by
  unfold delta indicator theta rising invertLog clipped
  by_cases hn : n.Prime
  · by_cases hh : (n+h).Prime
    · simp only [hn,hh,ite_true,max_eq_right hn.two_le,max_eq_right hh.two_le]
      have hp : 0 < log n := log_pos (by exact_mod_cast hn.one_lt)
      have hp' : 0 < log (n+h:ℕ) := log_pos (by exact_mod_cast hh.one_lt)
      field_simp
      ring
    simp [hh]
  simp [hn]

lemma recover_bound (hx : 11 ≤ X) (hk : 0 ≤ K)
    (hs : ∀ m≤10*X, ‖linearSum (delta theta h) 0 m u‖ ≤ K) :
    ‖linearSum (delta indicator h) 0 (10*X) u‖ ≤ 12*K := by
  let F := fun i : ℕ => (delta theta h i:ℂ)*u^i
  let m := 10*X-1
  have hi : m+1=10*X := by unfold m;omega
  have hf (i : ℕ) (hu : i ≤ m) : ‖∑ j∈Icc 1 i,F j‖ ≤ K := by
    have hv := hs (i+1) (by omega)
    rw [interval_zero _ (by rw [factor_theta,ind_zero,zero_mul])] at hv
    exact hv
  have he : linearSum (delta indicator h) 0 (10*X) u =
      (4:ℂ)*(∑ i∈Icc 1 m,F i) - ∑ i∈Icc 1 m,F i * (rising h i:ℂ) := by
    rw [←hi,interval_zero _ (ind_zero _),mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [indicator_recovery]
    push_cast
    unfold F
    ring
  rw [he]
  have hr := abel_bound F _ (rising_step h) (fun i => (rising_bound h i).1) (by omega) hk hf
  refine (norm_sub_le _ _).trans (le_trans (add_le_add_right hr _) ?_)
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [hf m le_rfl,mul_le_mul_of_nonneg_left (rising_bound h m).2 hk]

def scaled (G : ℕ → ℝ) (K : ℝ) (n : ℕ) := G n / K

lemma linear_scaled (G : ℕ → ℝ) (hk : 0 < K) (u : ℂ) (m : ℕ) :
    K * ‖linearSum (scaled G K) 0 m u‖ = ‖linearSum G 0 m u‖ := by
  have he : (K:ℂ)*linearSum (scaled G K) 0 m u = linearSum G 0 m u := by
    rw [linearSum,linearSum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [scaled,Complex.ofReal_div,←mul_assoc,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hk.ne')]
  rw [←he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]

lemma weighted_recover (hx : 11 ≤ X) (hl : 1000000 ≤ log X) (hv : (log X)^(b+4) ≤ X)
    (hh : h ≤ X) (hu : ‖u‖=1) (hc : ¬Major X (boosted a (stepLog b)) u)
    (hs : FourierMinor X (10*X) a (delta theta h) (X/(log X)^(stepLog b))) :
    ‖linearSum (delta indicator h) 0 (10*X) u‖ ≤ (X:ℝ)/(log X)^b := by
  let K := (2*log X)^2
  have hk : 1 ≤ K := by unfold K;nlinarith
  have hp : 0 < K := by linarith
  have hg (x : ℕ) (hr : x<10*X) : |scaled (delta theta h) K x| ≤ 1 := by
    rw [scaled,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,delta,abs_mul]
    exact (mul_le_mul (both_caps hx (by omega)).2 (both_caps hx (by omega)).2
      (abs_nonneg _) (by positivity)).trans_eq (sq _).symm
  have ht : FourierMinor X (10*X) a (scaled (delta theta h) K) (X/(log X)^(stepLog b)) := by
    intro v hv' ha
    refine (le_mul_of_one_le_left (norm_nonneg _) hk).trans ?_
    rw [linear_scaled _ hp]
    exact hs v hv' ha
  have hf (m : ℕ) (hm : m ≤ 10*X) :
      ‖linearSum (delta theta h) 0 m u‖ ≤ K*(42*X/(log X)^(b+4)) := by
    rw [←linear_scaled _ hp]
    exact mul_le_mul_of_nonneg_left (partial_minor (by omega) (by linarith) hv hg hu hc ht hm) hp.le
  refine (recover_bound hx (by positivity) hf).trans ?_
  unfold K
  rw [pow_add _ b 4]
  field_simp
  nlinarith

theorem plain_of_prime (hs : PrimeCancellation) : PlainCancellation := by
  intro b
  obtain ⟨a,ha⟩ := hs (stepLog b)
  refine ⟨boosted a (stepLog b),?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,log_room b,eventually_ge_atTop (11:ℕ),hg.eventually_ge_atTop 1000000]
    with X h hv hx hl
  change 1000000 ≤ log X at hl
  obtain ⟨E,hE,he⟩ := h
  refine ⟨E,hE.trans ?_,?_⟩
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith) (by unfold stepLog;omega))
  intro h hh hn hd hi u hu hc
  exact weighted_recover hx hl hv (by omega) hu hc (he h hh hn hd hi)

theorem fourth_of_prime (hs : PrimeCancellation) : FourthCancellation :=
  fourth_of_plain (plain_of_prime hs)

#print axioms plain_of_prime
#print axioms fourth_of_prime
end
end Barycenter.Correlation


-- UBlock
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


def stepStart (H i : ℕ) := 4*H*i

def parcel (w : ℕ → ℝ) (H i : ℕ) := place w (stepStart H i) H

def lag0 (H r : ℕ) : Cycle H := (r:Cycle H)
def lag1 (H r : ℕ) : Cycle H := ((12*H+1+r:ℕ):Cycle H)

lemma lag0_inj (H : ℕ) : Set.InjOn (lag0 H) (↑(range (4*H)):Set ℕ) := by
  intro i hi j hj he
  have hv := congrArg ZMod.val he
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hj
  unfold lag0 at hv
  rwa [ZMod.val_natCast_of_lt (by omega : i<16*H+1),ZMod.val_natCast_of_lt (by omega : j<16*H+1)] at hv

lemma lag1_inj (H : ℕ) : Set.InjOn (lag1 H) (↑(range (4*H)):Set ℕ) := by
  intro i hi j hj he
  have hv := congrArg ZMod.val he
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hj
  unfold lag1 at hv
  rw [ZMod.val_natCast_of_lt (by omega : 12*H+1+i<16*H+1),
    ZMod.val_natCast_of_lt (by omega : 12*H+1+j<16*H+1)] at hv
  omega

lemma parcel_short (w : ℕ → ℝ) (H i : ℕ) : short (parcel w H i) := by
  intro x hx
  unfold parcel place at hx
  split at hx <;> first | contradiction | omega

lemma parcel_step {x : ℕ} (hx : x<4*H) (hr : r<4*H) (v : ℕ → ℝ) (j : ℕ) :
    parcel v H j ((x:Cycle H)+lag0 H r) +
      parcel v H (j+1) ((x:Cycle H)+lag1 H r) = v (stepStart H j+x+r) := by
  unfold parcel place lag0 lag1
  rw [←Nat.cast_add,←Nat.cast_add,ZMod.val_natCast_of_lt (by omega : x+r<16*H+1)]
  by_cases hh : x+r<4*H
  · rw [ZMod.val_natCast_of_lt (by omega : x+(12*H+1+r)<16*H+1),ite_eq_left hh,
      ite_eq_right (by omega),add_zero,add_assoc]
  have he : ((x+(12*H+1+r):ℕ):Cycle H) = ((x+r-4*H:ℕ):Cycle H) := by
    rw [show x+(12*H+1+r)=16*H+1+(x+r-4*H) by omega,Nat.cast_add,ZMod.natCast_self,zero_add]
  have hh' : stepStart H (j+1) = stepStart H j + 4*H := by simp [stepStart,Nat.mul_succ]
  rw [ite_eq_right hh,zero_add,he,ZMod.val_natCast_of_lt (by omega : x+r-4*H<16*H+1),
    ite_eq_left (by omega),hh',show stepStart H j + 4*H+(x+r-4*H) = stepStart H j+x+r by omega]

def link (w v : ℕ → ℝ) (h n : ℕ) := w n * v (n+h)

lemma parcel_link (hr : r<4*H) (w v : ℕ → ℝ) (i q : ℕ) {x : ℕ} (hx : x<4*H) :
    link w v (stepStart H q + r) (stepStart H i+x) =
      mixed (parcel w H i) (parcel v H (i+q)) (lag0 H r) (x:Cycle H) +
      mixed (parcel w H i) (parcel v H (i+q+1)) (lag1 H r) (x:Cycle H) := by
  have he : parcel w H i (x:Cycle H) = w (stepStart H i+x) := by
    rw [parcel,place,ZMod.val_natCast_of_lt (by omega : x<16*H+1),ite_eq_left hx]
  rw [mixed,mixed,←mul_add,he,parcel_step hx hr,link,
    show stepStart H (i+q) = stepStart H i + stepStart H q by simp [stepStart,mul_add],
    show stepStart H i + stepStart H q + x + r =
      stepStart H i + x + (stepStart H q + r) by omega]

lemma mixed_parcel_tone (w v : ℕ → ℝ) (H i j : ℕ) (d : Cycle H) (u : ℂ) :
    tone (mixed (parcel w H i) (parcel v H j) d) u =
      ∑ x∈range (4*H), (mixed (parcel w H i) (parcel v H j) d (x:Cycle H):ℂ) * u^x := by
  rw [tone,univ_nat]
  let F := mixed (parcel w H i) (parcel v H j) d
  let P := fun x : ℕ => (F (x:Cycle H):ℂ)*u^(x:Cycle H).val
  have hs : ∑ x∈range (16*H+1),P x = ∑ x∈range (4*H),P x := by
    symm
    apply sum_subset (range_mono (by omega))
    intro x hx hr
    have he : parcel w H i (x:Cycle H) = 0 := by
      rw [parcel,place,ZMod.val_natCast_of_lt (mem_range.mp hx),ite_eq_right (mt mem_range.mpr hr)]
    simp [P,F,mixed,he]
  refine hs.trans (sum_congr rfl fun x hx => ?_)
  have hv := mem_range.mp hx
  unfold P F
  rw [ZMod.val_natCast_of_lt (by omega : x<16*H+1)]

lemma link_tone (hr : r<4*H) (w v : ℕ → ℝ) (i q : ℕ) (u : ℂ) :
    linearSum (link w v (stepStart H q+r)) (stepStart H i) (4*H) u =
    u^(stepStart H i) *
      (tone (mixed (parcel w H i) (parcel v H (i+q)) (lag0 H r)) u +
       tone (mixed (parcel w H i) (parcel v H (i+q+1)) (lag1 H r)) u) := by
  rw [linearSum,mixed_parcel_tone,mixed_parcel_tone,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [parcel_link hr w v i q (mem_range.mp hx),Complex.ofReal_add,pow_add]
  ring

#print axioms link_tone
end
end Barycenter.Correlation


-- UCount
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

variable {m n : ℕ}

def forbiddenLag (w v : ℕ → ℝ) (H i j : ℕ) (d : ℕ → Cycle H) (K : ℝ) :=
  (range (4*H)).filter (fun r => K^4 < mixedMass (parcel w H i) (parcel v H j) (d r))

lemma lag_cost (w v : ℕ → ℝ) (H i j : ℕ) (d : ℕ → Cycle H)
    (hd : Set.InjOn d (↑(range (4*H)):Set ℕ)) (K : ℝ) :
    ((forbiddenLag w v H i j d K).card:ℝ)*K^4 ≤
      ∑ y, mixedMass (parcel w H i) (parcel v H j) y := by
  let S := forbiddenLag w v H i j d K
  let F := mixedMass (parcel w H i) (parcel v H j)
  have hi : Set.InjOn d (↑S:Set ℕ) := hd.mono (by
    intro r hr
    exact (mem_filter.mp hr).1)
  have h₁ : (S.card:ℝ)*K^4 ≤ ∑ r∈S,F (d r) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun r hr => (mem_filter.mp hr).2.le)
  refine h₁.trans ?_
  rw [←sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mixed_nonneg _ _ _)

lemma safe_lag (hr : r<4*H) (d : ℕ → Cycle H) (hk : 0 ≤ K)
    (he : r ∉ forbiddenLag w v₀ H i j d K) (hu : ‖u‖=1) :
    ‖tone (mixed (parcel w H i) (parcel v₀ H j) (d r)) u‖ ≤ K := by
  have ht := mixed_tone (parcel_short w H i) (parcel v₀ H j) (d r) hu
  exact le_of_pow_le_pow_left₀ (by decide : 4≠0) hk
    (ht.trans (le_of_not_gt (fun h => he (mem_filter.mpr ⟨mem_range.mpr hr,h⟩))))

def jointLag (w v : ℕ → ℝ) (H i q : ℕ) (K : ℝ) :=
  ((forbiddenLag w v H i (i+q) (lag0 H) K) ∪
    (forbiddenLag w v H i (i+q+1) (lag1 H) K)).image (fun r => stepStart H q+r)

lemma lag_outside (hr : r<4*H) (hk : 0 ≤ K)
    (he : stepStart H q+r ∉ jointLag w v₀ H i q K) (hu : ‖u‖=1) :
    ‖linearSum (link w v₀ (stepStart H q+r)) (stepStart H i) (4*H) u‖ ≤ 2*K := by
  have hs : r ∉ forbiddenLag w v₀ H i (i+q) (lag0 H) K :=
    fun h => he (mem_image.mpr ⟨r,mem_union_left _ h,rfl⟩)
  have ht : r ∉ forbiddenLag w v₀ H i (i+q+1) (lag1 H) K :=
    fun h => he (mem_image.mpr ⟨r,mem_union_right _ h,rfl⟩)
  rw [link_tone hr,norm_mul,norm_pow,hu,one_pow,one_mul,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (safe_lag hr _ hk hs hu) (safe_lag hr _ hk ht hu))

def Mutual (X H : ℕ) (w v : ℕ → ℝ) (M : ℝ) :=
  ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → stepStart H i ≤ 16*X → stepStart H j ≤ 16*X →
    ∑ d, mixedMass (parcel w H i) (parcel v H j) d ≤ M

lemma joint_cost (hs : Mutual X H w v₀ A)
    (hi : 2 ≤ i) (ht : stepStart H i ≤ 10*X) (hq : stepStart H q ≤ X)
    (hH : H ≤ X) (K : ℝ) :
    ((jointLag w v₀ H i q K).card:ℝ)*K^4 ≤ 2*A := by
  have h₁ : stepStart H (i+q) ≤ 16*X := by
    unfold stepStart at *
    rw [mul_add]
    omega
  have h₂ : stepStart H (i+q+1) ≤ 16*X := by
    unfold stepStart at *
    rw [mul_add,mul_add,mul_one]
    omega
  have hj := (lag_cost w v₀ H i (i+q) _ (lag0_inj H) K).trans
    (hs _ _ hi (by omega) (by omega) h₁)
  have hk := (lag_cost w v₀ H i (i+q+1) _ (lag1_inj H) K).trans
    (hs _ _ hi (by omega) (by omega) h₂)
  have hc : ((jointLag w v₀ H i q K).card:ℝ) ≤
      (forbiddenLag w v₀ H i (i+q) (lag0 H) K).card +
      ((forbiddenLag w v₀ H i (i+q+1) (lag1 H) K).card:ℝ) := by
    unfold jointLag
    exact_mod_cast card_image_le.trans (card_union_le _ _)
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0≤K^4)).trans ?_
  rw [add_mul,two_mul]
  exact add_le_add hj hk

lemma union_cost {ι : Type*} (S : Finset ι) (F : ι → Finset ℕ)
    (hA : 0 ≤ A) (h : ∀ i∈S, ((F i).card:ℝ)*A ≤ K) :
    ((S.biUnion F).card:ℝ)*A ≤ S.card*K := by
  have hi : ((S.biUnion F).card:ℝ) ≤ ∑ i∈S, ((F i).card:ℝ) := by exact_mod_cast card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hi hA).trans ?_
  rw [sum_mul]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])

#print axioms joint_cost
#print axioms union_cost
end
end Barycenter.Correlation


-- ULocate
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


def clips (X H : ℕ) := 10*X/(4*H)
def bandsCount (X H : ℕ) := X/(4*H)+1
def offsetsGrid (X H : ℕ) := Ico 2 (clips X H) ×ˢ range (bandsCount X H)

def discarded (X H : ℕ) (w v : ℕ → ℝ) (K : ℝ) :=
  (offsetsGrid X H).biUnion fun p => jointLag w v H p.1 p.2 K

lemma clip_end (X H : ℕ) : stepStart H (clips X H) ≤ 10*X :=
  Nat.mul_div_le _ _

lemma grid_end (hi : i∈Ico 2 (clips X H)) : stepStart H i ≤ 10*X :=
  (Nat.mul_le_mul_left _ (mem_Ico.mp hi).2.le).trans (clip_end X H)

lemma off_end (hq : q∈range (bandsCount X H)) : stepStart H q ≤ X :=
  (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hq))).trans (Nat.mul_div_le _ _)

lemma discard_cost (hs : Mutual X H w v₀ A) (hA : 0 ≤ A) (hH : H ≤ X) (K : ℝ) :
    ((discarded X H w v₀ K).card:ℝ)*K^4 ≤
      (clips X H:ℝ)*(bandsCount X H:ℝ)*(2*A) := by
  have hi (p : ℕ × ℕ) (hp : p∈offsetsGrid X H) :
      ((jointLag w v₀ H p.1 p.2 K).card:ℝ)*K^4 ≤ 2*A := by
    obtain ⟨hi,hq⟩ := mem_product.mp hp
    exact joint_cost hs (mem_Ico.mp hi).1 (grid_end hi) (off_end hq) hH K
  refine (union_cost (offsetsGrid X H) (fun p => jointLag w v₀ H p.1 p.2 K)
    (by positivity) hi).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_cast
  rw [offsetsGrid,card_product,card_range,Nat.card_Ico]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

lemma clear_clip (hH : 0<H) (hh : h<X) (hk : 0 ≤ K)
    (he : h ∉ discarded X H w v₀ K) (hu : ‖u‖ = 1) (hi : i∈Ico 2 (clips X H)) :
    ‖linearSum (link w v₀ h) (stepStart H i) (4*H) u‖ ≤ 2*K := by
  let r := h%(4*H)
  let q := h/(4*H)
  have hr : r<4*H := Nat.mod_lt _ (by omega)
  have hq : q∈range (bandsCount X H) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hh.le))
  have hd : stepStart H q + r = h := Nat.div_add_mod h (4*H)
  have hs : stepStart H q+r ∉ jointLag w v₀ H i q K := by
    rw [hd]
    exact fun ht => he (mem_biUnion.mpr ⟨(i,q),mem_product.mpr ⟨hi,hq⟩,ht⟩)
  have ht := lag_outside hr hk hs hu
  rwa [hd] at ht

#print axioms discard_cost
#print axioms clear_clip
end
end Barycenter.Correlation


-- UStitch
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

variable {m n : ℕ}

def Limits (X : ℕ) (w : ℕ → ℝ) (L : ℝ) := ∀ n<20*X, |w n| ≤ L

lemma shifted_add (G : ℕ → ℝ) (m r : ℕ) (u : ℂ) :
    linearSum G 0 (m+r) u = linearSum G 0 m u + linearSum G m r u := by
  simpa only [linearSum,zero_add] using sum_range_add (fun i => (G i:ℂ)*u^i) m r

lemma clips_sum (G : ℕ → ℝ) (H m : ℕ) (u : ℂ) :
    ∑ i∈range m,linearSum G (stepStart H i) (4*H) u =
      linearSum G 0 (stepStart H m) u := by
  induction m with
  | zero => simp [linearSum,stepStart]
  | succ m ih =>
    rw [sum_range_succ,ih,←shifted_add,
      show stepStart H (m+1) = stepStart H m + 4*H by simp [stepStart,Nat.mul_succ]]

lemma simple_link (hw : Limits X w L) (hv : Limits X v₀ L)
    (hh : h<X) (ha : a+m ≤ 10*X) (hu : ‖u‖=1) :
    ‖linearSum (link w v₀ h) a m u‖ ≤ m*L^2 := by
  refine (norm_sum_le _ _).trans ?_
  have hl : 0 ≤ L := (abs_nonneg _).trans (hw 0 (by omega))
  have ht (x : ℕ) (hx : x∈range m) :
      ‖(link w v₀ h (a+x):ℂ)*u^(a+x)‖ ≤ L^2 := by
    have := mem_range.mp hx
    rw [norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,link,abs_mul,sq]
    exact mul_le_mul (hw _ (by omega)) (hv _ (by omega)) (abs_nonneg _) hl
  exact (sum_le_sum ht).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

lemma no_gaps (hH : 0<H) (ht : H ≤ X) (hh : h<X)
    (hw : Limits X w L) (hv : Limits X v₀ L)
    (hk : 0 ≤ K) (he : h ∉ discarded X H w v₀ K) (hu : ‖u‖ = 1) :
    ‖linearSum (link w v₀ h) 0 (10*X) u‖ ≤
      12*H*L^2 + (clips X H:ℝ)*(2*K) := by
  let M := clips X H
  let r := 10*X%(4*H)
  let G := link w v₀ h
  have hr : r<4*H := Nat.mod_lt _ (by omega)
  have hm : 2 ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : 0<4*H)).mpr (by omega)
  have hd : stepStart H M + r = 10*X := Nat.div_add_mod _ _
  have heq : linearSum G 0 (10*X) u =
      linearSum G 0 (stepStart H 2) u +
        (∑ i∈Ico 2 M,linearSum G (stepStart H i) (4*H) u) +
          linearSum G (stepStart H M) r u := by
    rw [←hd,shifted_add,←clips_sum G H M,←clips_sum G H 2,
      sum_range_add_sum_Ico _ hm]
  have h₁ : ‖linearSum G 0 (stepStart H 2) u‖ ≤ 8*H*L^2 := by
    have hi : stepStart H 2 = 8*H := by unfold stepStart;ring
    rw [hi]
    exact (simple_link hw hv hh (by omega) hu).trans_eq (by push_cast;ring)
  have h₂ : ‖∑ i∈Ico 2 M,linearSum G (stepStart H i) (4*H) u‖ ≤ (M:ℝ)*(2*K) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => clear_clip hH hh hk he hu hi).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 2) (by positivity)
  have h₃ : ‖linearSum G (stepStart H M) r u‖ ≤ 4*H*L^2 :=
    (simple_link hw hv hh hd.le hu).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hr.le) (sq_nonneg _))
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq (by unfold M;ring))

#print axioms no_gaps
end
end Barycenter.Correlation


-- UScale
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


lemma field_budget {T H M Q N : ℝ} (hl : 1000000 ≤ L) (ht : 1 ≤ T) (hh : 0 < H)
    (_hm : 0 ≤ M) (hm' : M ≤ T*L^7) (hq : 0 ≤ Q) (hq' : Q ≤ T*L^7)
    (hn : 0 ≤ N) (hn' : N ≤ L*H) (hd : 0 ≤ δ) (hd' : δ*(T^4*L^20) ≤ 1) :
    M*Q*(2*(δ^4*(2*L)^4*N^5)) ≤ H/(T*L) * (H/(T*L^4))^4 := by
  have hp : 1 ≤ L := by linarith
  have hf : δ ≤ 1/(T^4*L^20) := (le_div_iff₀ (by positivity)).mpr hd'
  have hg : 2*L ≤ L^2 := by nlinarith
  have h2 : 2 ≤ L := by linarith
  calc
    _ ≤ T*L^7*(T*L^7)*(L*((1/(T^4*L^20))^4*(L^2)^4*(L*H)^5)) := by gcongr
    _ = H/(T*L) * (H/(T*L^4))^4 * (1/(T^9*L^35)) := by field_simp
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      exact (one_div_le_one_div_of_le zero_lt_one
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ hp))).trans_eq one_div_one

lemma field_link {T H M W : ℝ} (hl : 1000000 ≤ L) (ht : 1 ≤ T) (hh : 0 < H)
    (hw : H*(T*L^6) ≤ W) (hm : M*H ≤ 10*W) :
    12*H*(2*L)^2 + M*(2*(H/(T*L^4))) ≤ W/(T*L) := by
  have hp : 0 < W := lt_of_lt_of_le (by positivity) hw
  calc
    _ ≤ 68*W/(T*L^4) := by
      field_simp
      linarith only [hw,hm]
    _ ≤ _ := by
      field_simp
      exact (by linarith : 68 ≤ L).trans (le_self_pow₀ (by linarith) (by decide))

#print axioms field_budget
#print axioms field_link
end
end Barycenter.Correlation


-- UBudget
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


def massCost (H : ℕ) (L δ : ℝ) := δ^4*(2*L)^4*((16*H+1:ℕ):ℝ)^5

def LinkSmall (X b : ℕ) (w v : ℕ → ℝ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ X/(log X)^(b+1) ∧
    ∀ h<X, h∉E → ∀ u : ℂ, ‖u‖=1 →
      ‖linearSum (link w v h) 0 (10*X) u‖ ≤ X/(log X)^(b+1)

lemma clips_product (X H : ℕ) : (clips X H:ℝ)*H ≤ 10*X := by
  norm_cast
  have hh := clip_end X H
  unfold stepStart at hh
  rw [mul_comm] at hh
  exact (Nat.mul_le_mul_left _ (by omega : H≤4*H)).trans hh

lemma grid_scales (hH : 0 < H) (hl : 1000000 ≤ L)
    (hv : (X:ℝ) ≤ 2*H*L^(b+6)) :
    (clips X H:ℝ) ≤ L^b*L^7 ∧ (bandsCount X H:ℝ) ≤ L^b*L^7 ∧
      ((16*H+1:ℕ):ℝ) ≤ L*H := by
  have h₁ : 1 ≤ L := by linarith
  have h₂ : 20*L^(b+6) ≤ L^b * L^7 := by
    rw [pow_add L b 6,pow_succ L 6]
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 20 ≤ L)
      (show 0 ≤ L^b*L^6 by positivity)]
  have hp : 0 < (H:ℝ) := by positivity
  refine ⟨le_trans ?_ h₂,le_trans ?_ h₂,?_⟩
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [clips_product X H,hv]
  · have hs : (bandsCount X H:ℝ)*H ≤ X+H := by
      norm_cast
      unfold bandsCount
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right ((Nat.mul_le_mul_left _ (by omega : H≤4*H)).trans
        (Nat.div_mul_le_self X (4*H))) _
    apply (mul_le_mul_iff_left₀ hp).mp
    have hi := mul_le_mul_of_nonneg_left (one_le_pow₀ h₁ (n:=b+6)) hp.le
    linarith only [hi,hv,hs,hp]
  push_cast
  have h₃ : (1:ℝ)≤H := by exact_mod_cast hH
  linarith only [mul_le_mul_of_nonneg_right hl hp.le,h₃]

lemma choose_link (hH : 0 < H) (hl : 1000000 ≤ log X)
    (hu : (H:ℝ)*(log X)^(b+6) ≤ X) (hv : (X:ℝ) ≤ 2*H*(log X)^(b+6))
    (hd : 0 ≤ δ) (hs : δ*(log X)^(4*b+20) ≤ 1)
    (hw : Limits X w (2*log X)) (hg : Limits X v₀ (2*log X))
    (hm : Mutual X H w v₀ (massCost H (log X) δ)) : LinkSmall X b w v₀ := by
  let L := log X
  let K := (H:ℝ)/(L^b*L^4)
  have hp : 1 ≤ L := by unfold L;linarith
  have hk : 0 < K := by unfold K;positivity
  have hx : (H:ℝ) ≤ X := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)).trans hu
  have hx' : H ≤ X := by exact_mod_cast hx
  have h₀ : 0 ≤ massCost H L δ := by unfold massCost; positivity
  obtain ⟨h₁,h₂,h₃⟩ := grid_scales hH hl hv
  rw [pow_add _ b 6] at hu
  rw [pow_add _ (4*b) 20,mul_comm (4:ℕ),pow_mul] at hs
  refine ⟨discarded X H w v₀ K,?_,?_⟩
  · rw [pow_succ (log X) b]
    apply (mul_le_mul_iff_left₀ (pow_pos hk 4)).mp
    refine (discard_cost hm h₀ hx' K).trans ?_
    refine (field_budget hl (one_le_pow₀ hp) (by positivity : 0 < (H:ℝ))
      (by positivity) h₁ (by positivity) h₂ (by positivity) h₃ hd hs).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx (by positivity)) (by positivity)
  intro h hh he u ht
  rw [pow_succ (log X) b]
  exact (no_gaps hH hx' hh hw hg hk.le he ht).trans
    (field_link hl (one_le_pow₀ hp) (by positivity) hu (clips_product X H))

#print axioms choose_link
end
end Barycenter.Correlation


-- UReady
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


def OnWindows (X H z : ℕ) (δ : ℝ) :=
  ∀ J : ℕ, 5*H+1 ≤ J → J ≤ 16*X+H →
    Uniform.small (liftAt theta J H - liftAt (rough z) J H) δ

lemma small_parcel (hw : OnWindows X H z δ) (hH : 0 < H)
    (hi : 2 ≤ i) (hx : stepStart H i ≤ 16*X) :
    Uniform.small (parcel (theta-rough z) H i) δ := by
  have ht : 4*H+1 ≤ stepStart H i := by
    unfold stepStart
    have hh := Nat.mul_le_mul_left (4*H) hi
    omega
  have hs := hw (stepStart H i+H) (by omega) (by omega)
  rw [place_shift,Nat.add_sub_cancel,Uniform.small,translate] at hs
  exact hs

lemma cap_parcel (hl : Limits X w L) (hp : 0 ≤ L) (hh : H ≤ X)
    (hx : stepStart H i ≤ 16*X) : Uniform.small (parcel w H i) L :=
  small_cap (place_cap (fun n hn => hl n (by omega)) hp)

lemma theta_limit (hx : 20 ≤ X) : Limits X theta (2*log X) := by
  intro n hn
  rw [abs_of_nonneg (theta_nonneg _)]
  apply theta_le (by positivity)
  rw [two_mul,exp_add,exp_log (by positivity)]
  exact_mod_cast (show n≤X*X by nlinarith)

lemma rough_limit (hg : gain z ≤ 2*log X) : Limits X (rough z) (2*log X) := by
  intro n _
  rw [abs_of_nonneg (rough_bounds z n).1]
  exact (rough_bounds z n).2.trans hg

lemma balanced_limit (hx : 20 ≤ X) (hg : gain z ≤ 2*log X) :
    Limits X (theta-rough z) (2*log X) := by
  intro n hn
  have h₁ := (le_abs_self _).trans (theta_limit hx n hn)
  have h₂ := rough_bounds z n
  rw [Pi.sub_apply,abs_le]
  constructor <;> linarith [theta_nonneg n]

lemma mutual_left {L : ℝ} (hH : 0<H) (hh : H ≤ X) (hl : 0 ≤ L)
    (hw : OnWindows X H z δ) (hg : Limits X v₀ (2*L)) :
    Mutual X H (theta-rough z) v₀ (δ^4*(2*L)^4*((16*H+1:ℕ):ℝ)^5) := by
  intro i j hi _ ht hu
  exact small_mixed (small_parcel hw hH hi ht) (cap_parcel hg (by positivity) hh hu)

lemma mutual_right {L : ℝ} (hH : 0<H) (hh : H ≤ X) (hl : 0 ≤ L)
    (hw : OnWindows X H z δ) (hg : Limits X v₀ (2*L)) :
    Mutual X H v₀ (theta-rough z) (δ^4*(2*L)^4*((16*H+1:ℕ):ℝ)^5) := by
  intro i j _ hj ht hu
  rw [mul_comm (δ^4)]
  exact small_mixed (cap_parcel hg (by positivity) hh ht) (small_parcel hw hH hj hu)

#print axioms small_parcel
#print axioms mutual_left
#print axioms mutual_right
end
end Barycenter.Correlation


-- UFinal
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


lemma theta_sum_split (z h m : ℕ) (u : ℂ) :
    linearSum (delta theta h) 0 m u =
      linearSum (link (theta-rough z) theta h) 0 m u +
        linearSum (link (rough z) (theta-rough z) h) 0 m u +
        linearSum (delta (rough z) h) 0 m u := by
  unfold linearSum
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [link,Pi.sub_apply,delta,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

lemma theta_rebuild {c : ℕ} (hl : 1000000 ≤ log X) (hc : b ≤ c)
    (h₁ : LinkSmall X b (theta-rough z) theta)
    (h₂ : LinkSmall X b (rough z) (theta-rough z))
    (h₃ : RoughMinor X z c) : PairMinor X b (reach c) := by
  have hp : 1 ≤ log X := by linarith
  obtain ⟨E,hE,he⟩ := h₁
  obtain ⟨F,hF,hf⟩ := h₂
  obtain ⟨R,hR,hr⟩ := h₃
  have ht : tiny X c ≤ X/(log X)^(b+1) := by
    rw [tiny_form]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hp (by omega))
  have hs : 4*((X:ℝ)/(log X)^(b+1)) ≤ X/(log X)^b := by
    have hv := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ log X)
      (by positivity : 0 ≤ (X:ℝ)/(log X)^(b+1))
    exact hv.trans_eq (by rw [pow_succ];field_simp)
  refine ⟨E∪F∪R,?_,?_⟩
  · have hi : ((E∪F∪R).card:ℝ) ≤ (E.card:ℝ)+F.card+R.card := by
      norm_cast
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    linarith only [hi,hE,hF,hR,ht,hs,show 0 ≤ (X:ℝ)/(log X)^(b+1) by positivity]
  intro h hh _ _ h₀ u hu hm
  simp only [mem_union,not_or] at h₀
  have hh' : h<X := by omega
  have hi := he h hh' h₀.1.1 u hu
  have hj := hf h hh' h₀.1.2 u hu
  have hk := hr h hh' h₀.2 u hu hm
  rw [theta_sum_split z]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hi hj)) hk).trans (by linarith only [ht,hs]))

theorem prime_of_windows (hw : PolyWindows) : PrimeCancellation := by
  intro b
  obtain ⟨B,hB⟩ := hw (b+6) (4*b+20) (by omega)
  refine ⟨reach (b+B),?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hB,poly_rough b B,eventually_ge_atTop (20:ℕ),hg.eventually_ge_atTop 1000000]
    with X hh hr hx hl
  change 1000000 ≤ log X at hl
  obtain ⟨H,z,δ,hH,h₁,h₂,hz,hu,hg',hd,hs,hw'⟩ := hh
  have hH' : H ≤ X := by
    have ht : (H:ℝ) ≤ X := (le_mul_of_one_le_right (Nat.cast_nonneg H)
      (one_le_pow₀ (by linarith : 1 ≤ log X))).trans h₁
    exact_mod_cast ht
  have hθ := theta_limit hx
  have hG := rough_limit hg'
  have hD := balanced_limit hx hg'
  have hp := log_natCast_nonneg X
  have hc := choose_link hH hl h₁ h₂ hd hs hD hθ (mutual_left hH hH' hp hw' hθ)
  have he := choose_link hH hl h₁ h₂ hd hs hG hD (mutual_right hH hH' hp hw' hG)
  exact theta_rebuild hl (by omega) hc he (hr z (by omega) hu hg')

theorem fourth_of_windows (hw : PolyWindows) : FourthCancellation :=
  fourth_of_prime (prime_of_windows hw)

theorem peak_of_windows (hw : PolyWindows) : PeakCancellation :=
  peak_of_fourth (fourth_of_windows hw)

theorem dyadic_of_windows (hw : PolyWindows) : DyadicUniformity :=
  dyadic_of_fourth (fourth_of_windows hw)

theorem fourth_iff_prime : FourthCancellation ↔ PrimeCancellation :=
  ⟨fun h => prime_of_plain (fourth_iff_plain.mp h),fourth_of_prime⟩

#print axioms prime_of_windows
#print axioms fourth_of_windows
#print axioms peak_of_windows
#print axioms dyadic_of_windows
#print axioms fourth_iff_prime
end
end Barycenter.Correlation

namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}
open BaryAverage PairWindow.Mean

theorem windows_rows (h : PolyWindows) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) :=
  quantitative_rows (dyadic_of_windows h) a b

theorem windows_third (h : PolyWindows) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) :=
  one_third (dyadic_of_windows h)

#print axioms windows_rows
#print axioms windows_third
end
end Barycenter.Correlation
