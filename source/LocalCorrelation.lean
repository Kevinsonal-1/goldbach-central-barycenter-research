-- Exact local fourth moments and peak bounds for the dyadic input.
import PureCorrelation

-- LBase
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a : ℕ} {w : ℕ → ℝ}


lemma tone_place (w : ℕ → ℝ) (a H : ℕ) {h : ℕ} (hh : h < 4*H) (hu : ‖u‖ = 1) :
    ‖tone (diff (place w a H) (h:Cycle H)) u‖ =
      ‖linearSum (delta w h) a (4*H-h) u‖ := by
  have eq : tone (diff (place w a H) (h:Cycle H)) u * u^a =
      linearSum (delta w h) a (4*H-h) u := by
    rw [tone,univ_nat,sum_mul]
    let F := fun i : ℕ =>
      ((diff (place w a H) (h:Cycle H) (i:Cycle H):ℝ):ℂ) *
        u^(i:Cycle H).val * u^a
    have hs : ∑ i∈range (16*H+1), F i = ∑ i∈range (4*H-h), F i := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i hi ho
      have hv := mem_range.mp hi
      have hw := mt mem_range.mpr ho
      unfold F
      rw [place_diff _ _ _ hh,ZMod.val_natCast_of_lt hv,ite_eq_right hw,Complex.ofReal_zero,zero_mul,zero_mul]
    refine hs.trans (sum_congr rfl fun i hi => ?_)
    have hv := mem_range.mp hi
    unfold F
    rw [place_diff _ _ _ hh,ZMod.val_natCast_of_lt (by omega : i < 16*H+1),ite_eq_left hv,
      pow_add]
    ring
  simpa only [norm_mul,norm_pow,hu,one_pow,mul_one] using congrArg norm eq



lemma place_short (w : ℕ → ℝ) (a H : ℕ) : short (place w a H) := by
  intro x hx
  unfold place at hx
  split at hx <;> first | contradiction | omega

lemma local_peak {h : ℕ} (hh : h < 4*H) (hu : ‖u‖ = 1) :
    ‖linearSum (delta w h) a (4*H-h) u‖^4 ≤
      derivativeMoment (place w a H) (h:Cycle H) := by
  rw [←tone_place _ _ _ hh hu]
  exact (tone_four (short_diff (place_short _ _ _) _) hu).trans_eq
    (fourth _).symm

def localFourth (w : ℕ → ℝ) (a H : ℕ) :=
  ∑ h∈range (4*H), ∑ k : Cycle H, ‖linearSum (delta w h) a (4*H-h) (ZMod.stdAddChar k)‖^4

def localRow (w : ℕ → ℝ) (a H h : ℕ) :=
  derivativeMoment (place w a H) (h:Cycle H)

lemma local_identity (w : ℕ → ℝ) (a H : ℕ) :
    localFourth w a H = ∑ h∈range (4*H), localRow w a H h := by
  refine sum_congr rfl fun h hh => sum_congr rfl fun k _ => ?_
  rw [place_sum _ _ _ (mem_range.mp hh)]

lemma local_forward (w : ℕ → ℝ) (a H : ℕ) :
    localFourth w a H ≤ ((16*H+1:ℕ):ℝ) * Uniform.cube (place w a H) := by
  rw [local_identity,cube_fourier]
  let r := range (4*H)
  have hi : Set.InjOn (fun i : ℕ => (i:Cycle H)) (↑r : Set ℕ) := by
    intro i hi j hj hs
    have hv := congrArg ZMod.val hs
    have h₁ : i<4*H := mem_range.mp hi
    have h₂ : j<4*H := mem_range.mp hj
    rwa [ZMod.val_natCast_of_lt (by omega : i<16*H+1),ZMod.val_natCast_of_lt (by omega : j<16*H+1)] at hv
  unfold localRow
  rw [←sum_image (f:=derivativeMoment (place w a H)) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))

lemma local_small (hs : Uniform.small (place w a H) δ) :
    localFourth w a H ≤ δ^8 * ((16*H+1:ℕ):ℝ)^5 :=
  (local_forward w a H).trans (by rw [cube_fourier];exact (small_iff_fourier _ _).mp hs)

#print axioms local_peak
#print axioms local_small
end
end Barycenter.Correlation


-- LReverse
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a : ℕ} {w : ℕ → ℝ}


def rightHalf (w : ℕ → ℝ) (a H : ℕ) (x : Cycle H) :=
  if x.val < 4*H then derivativeMoment (place w a H) x else 0

lemma positive_sum (w : ℕ → ℝ) (a H : ℕ) :
    ∑ x,rightHalf w a H x = localFourth w a H := by
  let S := (range (4*H)).image (fun i : ℕ => (i:Cycle H))
  have hs : (univ.filter (fun x : Cycle H => x.val < 4*H)) = S := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · exact fun h => mem_image.mpr ⟨x.val,mem_range.mpr h,ZMod.natCast_zmod_val x⟩
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hv := mem_range.mp hi
    rwa [ZMod.val_natCast_of_lt (by omega : i<16*H+1)]
  have hi : Set.InjOn (fun i : ℕ => (i:Cycle H)) (↑(range (4*H)):Set ℕ) := by
    intro i hi j hj he
    have hv := congrArg ZMod.val he
    have h₁ : i<4*H := mem_range.mp hi
    have h₂ : j<4*H := mem_range.mp hj
    rwa [ZMod.val_natCast_of_lt (by omega : i<16*H+1),ZMod.val_natCast_of_lt (by omega : j<16*H+1)] at hv
  unfold rightHalf
  unfold S at hs
  rw [←sum_filter,hs,sum_image hi,local_identity]
  rfl

lemma reflect_moment (f : ZMod N → ℝ) (h : ZMod N) :
    derivativeMoment f (-h) = derivativeMoment f h := by
  exact sum_congr rfl fun k _ => by rw [backward_abs]

lemma moment_split (hh : 0 < H) (w : ℕ → ℝ) (a : ℕ) (x : Cycle H) :
    derivativeMoment (place w a H) x + (if x = 0 then localRow w a H 0 else 0) =
      rightHalf w a H x + rightHalf w a H (-x) := by
  by_cases he : x=0
  · subst x
    simp [localRow,rightHalf,hh]
  let _ : NeZero x := ⟨he⟩
  rw [ite_eq_right he,add_zero,rightHalf,rightHalf,reflect_moment,ZMod.val_neg_of_ne_zero]
  have hv := ZMod.val_lt x
  by_cases hp : x.val < 4*H
  · rw [ite_eq_left hp,ite_eq_right (by omega),add_zero]
  rw [ite_eq_right hp,zero_add]
  split
  · rfl
  next hn =>
    unfold derivativeMoment
    refine sum_eq_zero fun k _ => ?_
    rw [place_gap w a H x (by omega) (by omega) k,norm_zero,zero_pow (by decide : 4≠0)]

theorem local_exact (hh : 0 < H) (w : ℕ → ℝ) (a : ℕ) :
    ((16*H+1:ℕ):ℝ) * Uniform.cube (place w a H) + localRow w a H 0 =
      2 * localFourth w a H := by
  have he := sum_congr (s₁:=univ) rfl (fun x _ => moment_split hh w a x)
  have hi : ∑ x,rightHalf w a H (-x) = ∑ x,rightHalf w a H x :=
    Equiv.sum_comp (Equiv.neg (Cycle H)) (rightHalf w a H)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),hi,
    positive_sum,←two_mul,←cube_fourier] at he
  exact he

#print axioms local_exact
end
end Barycenter.Correlation


-- LEvent
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a : ℕ} {w : ℕ → ℝ}


def WindowFourth : Prop :=
  ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ,
    2 ≤ z ∧ z^82 ≤ X/64 ∧ gain z ≤ 2*log X ∧
    ∀ J : ℕ, 2*X ≤ 4*(J-X/64-1) → J ≤ 4*(2*X) →
      localFourth (theta-rough z) (J-X/64) (X/64) ≤
        ((16*(X/64)+1:ℕ):ℝ)^5 / (log X)^b

lemma support_shift (w v : ℕ → ℝ) (J H : ℕ) (δ : ℝ) :
    Uniform.small (liftAt w J H - liftAt v J H) δ ↔
      Uniform.small (place (w-v) (J-H) H) δ := by
  rw [place_shift,Uniform.small,translate,Uniform.small]

lemma window_scale (hl : 1 ≤ L) (hd : 0 ≤ δ) (he : δ*L^b ≤ 1) (H : ℕ) :
    δ^8 * ((16*H+1:ℕ):ℝ)^5 ≤ ((16*H+1:ℕ):ℝ)^5 / L^b := by
  have hh : δ ≤ 1 := (le_mul_of_one_le_right hd (one_le_pow₀ hl)).trans he
  have ht : δ^8 ≤ δ := pow_le_of_le_one hd hh (by decide)
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_of_le_one_left (by positivity)
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans he)

theorem window_of_dyadic (hu : DyadicUniformity) : WindowFourth := by
  intro b
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu b,hg.eventually_ge_atTop 1] with X hh hl
  obtain ⟨z,δ,hz,hb,hg',hd,he,hs⟩ := hh
  refine ⟨z,hz,hb,hg',fun J h₁ h₂ => ?_⟩
  exact (local_small ((support_shift _ _ _ _ _).mp (hs J h₁ h₂))).trans
    (window_scale hl hd he _)

theorem dyadic_of_window (hu : WindowFourth) : DyadicUniformity := by
  intro b
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu (8*b+1),hg.eventually_ge_atTop 2,eventually_ge_atTop (64:ℕ)] with X hh hl hx
  obtain ⟨z,hz,hb,hg',hs⟩ := hh
  change 2 ≤ log X at hl
  have hp : 0 < log X := by linarith
  refine ⟨z,1/(log X)^b,hz,hb,hg',by positivity,by rw [one_div,inv_mul_cancel₀ (by positivity)],?_⟩
  intro J h₁ h₂
  rw [support_shift,small_iff_fourier,←cube_fourier]
  let w := theta-rough z
  let H := X/64
  have he := local_exact (by unfold H;omega : 0 < H) w (J-H)
  have h₀ : 0 ≤ localRow w (J-H) H 0 := by
    unfold localRow derivativeMoment
    exact sum_nonneg (fun _ _ => by positivity)
  refine (le_trans (le_add_of_nonneg_right h₀) he.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (hs J h₁ h₂) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [pow_succ (log X) (8*b),mul_comm (8:ℕ) b,pow_mul]
  have hv := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((16*(X/64)+1:ℕ):ℝ)^5 / (((log X)^b)^8*log X) by positivity)
  exact hv.trans_eq (by field_simp)

theorem window_iff_dyadic : WindowFourth ↔ DyadicUniformity :=
  ⟨dyadic_of_window,window_of_dyadic⟩

#print axioms window_iff_dyadic
end
end Barycenter.Correlation


-- LPeak
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a : ℕ} {w : ℕ → ℝ}


def localExceptional (w : ℕ → ℝ) (a H : ℕ) (K : ℝ) :=
  (range (4*H)).filter fun h => K^4 < localRow w a H h

lemma local_count (w : ℕ → ℝ) (a H : ℕ) (K : ℝ) :
    ((localExceptional w a H K).card:ℝ)*K^4 ≤ localFourth w a H := by
  rw [local_identity,←nsmul_eq_mul,←sum_const]
  refine (sum_le_sum (fun h hh => (mem_filter.mp hh).2.le)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by unfold localRow derivativeMoment; exact sum_nonneg (fun _ _ => by positivity))

lemma outside_local (hk : 0 ≤ K) (hh : h<4*H) (he : h∉localExceptional w a H K)
    (hu : ‖u‖=1) : ‖linearSum (delta w h) a (4*H-h) u‖ ≤ K := by
  have hi : localRow w a H h ≤ K^4 :=
    le_of_not_gt (fun ht => he (mem_filter.mpr ⟨mem_range.mpr hh,ht⟩))
  exact le_of_pow_le_pow_left₀ (by decide : 4≠0) hk ((local_peak hh hu).trans hi)

def WindowPeak : Prop :=
  ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ,
    2 ≤ z ∧ z^82 ≤ X/64 ∧ gain z ≤ 2*log X ∧
    ∀ J : ℕ, 2*X ≤ 4*(J-X/64-1) → J ≤ 4*(2*X) →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ (1/(log X)^b)*(X/64:ℕ) ∧
        Local (theta-rough z) (J-X/64) (X/64) (1/(log X)^b) E

lemma window_peak_scale (hl : 2000000 ≤ L) (hH : 0<H) (b : ℕ) :
    ((16*H+1:ℕ):ℝ)^5/L^(5*b+1) ≤
      1/L^b*H * (1/L^b*H)^4 := by
  have hp : 0 < L := by linarith
  have hh : ((16*H+1:ℕ):ℝ) ≤ 17*H := by exact_mod_cast (show 16*H+1≤17*H by omega)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 5) (by positivity)).trans ?_
  rw [pow_add L (5*b) 1,mul_comm (5:ℕ),pow_mul]
  field_simp
  linarith

theorem peak_window_of_fourth (hu : WindowFourth) : WindowPeak := by
  intro b
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu (5*b+1),hg.eventually_ge_atTop 2000000,eventually_ge_atTop (64:ℕ)] with X hh hl hx
  obtain ⟨z,hz,hb,hg',hs⟩ := hh
  change 2000000 ≤ log X at hl
  let H := X/64
  have hp : 0 < H := by unfold H;omega
  let K := (1/(log X)^b)*(H:ℝ)
  have hk : 0 < K := by unfold K;positivity
  refine ⟨z,hz,hb,hg',fun J h₁ h₂ => ⟨localExceptional (theta-rough z) (J-H) H K,?_,?_⟩⟩
  · apply (mul_le_mul_iff_left₀ (pow_pos hk 4)).mp
    exact (local_count _ _ _ _).trans ((hs J h₁ h₂).trans (window_peak_scale hl hp b))
  exact fun _ hm he _ hu => outside_local hk.le hm he hu

theorem dyadic_of_peak_window (hu : WindowPeak) : DyadicUniformity := by
  intro b
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu (8*b+10),hg.eventually_ge_atTop 24,eventually_ge_atTop (11:ℕ)] with X hh hl hx
  obtain ⟨z,hz,hb,hg',hs⟩ := hh
  change 24 ≤ log X at hl
  have hp : 0 < log X := by linarith
  refine ⟨z,aim b (log X),hz,hb,hg',by unfold aim;positivity,
    by rw [aim,one_div,inv_mul_cancel₀ (by positivity)],?_⟩
  intro J h₁ h₂
  obtain ⟨E,hE,he⟩ := hs J h₁ h₂
  rw [support_shift]
  obtain ⟨_,h₃,_,_,h₄⟩ := power_fit b hl
  exact small_of_local h₃ (by positivity : 0 ≤ 2*log X)
    (fun n hn => balanced_cap hx hg' n (by omega)) hE he h₄

theorem peak_window_iff_dyadic : WindowPeak ↔ DyadicUniformity :=
  ⟨dyadic_of_peak_window,fun h => peak_window_of_fourth (window_of_dyadic h)⟩

#print axioms peak_window_iff_dyadic
end
end Barycenter.Correlation

