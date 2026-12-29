import P2Rows
import P2Result

/-! Unconditional iterations with three primes and one integer with at most two prime factors.
Uses the thin exceptional sets of the combined switching argument.
The row lower bound now uses P2Rows directly. See Window for ANT attribution. The original claim is open.
Source comments are relative to selection-1229. -/

-- barycenter-paths/FlowTypes.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Row i stands for the even number n=2*i. -/
def block (t : ℕ) := Ico (4*t) (5*t)

lemma block_size (t : ℕ) : (block t).card = t := by
  rw [block,Nat.card_Ico]
  omega

lemma next_index {t i e : ℕ} (hi : i ∈ block t) (he : e ≤ 1) :
    2*i+e ∈ block (2*t) := by
  simp only [block,mem_Ico] at *
  omega

lemma block_sum (t : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ block t, (f (2*i)+f (2*i+1))) = ∑ j ∈ block (2*t), f j := by
  let e := fun i : ℕ => 2*i
  let o := fun i : ℕ => 2*i+1
  have he : Function.Injective e := by intro i j h;unfold e at h;omega
  have ho : Function.Injective o := by intro i j h;unfold o at h;omega
  have hd : Disjoint ((block t).image e) ((block t).image o) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,_,h⟩ := mem_image.mp hx
    obtain ⟨j,_,h'⟩ := mem_image.mp hx'
    unfold e at h
    unfold o at h'
    omega
  have hb : block (2*t) = (block t).image e ∪ (block t).image o := by
    ext j
    simp only [block,mem_Ico,mem_union,mem_image,e,o]
    constructor
    · intro _
      by_cases hj : j%2=0
      · exact Or.inl ⟨j/2,⟨by omega,by omega⟩,by omega⟩
      · exact Or.inr ⟨j/2,⟨by omega,by omega⟩,by omega⟩
    · rintro (⟨i,hi,hj⟩|⟨i,hi,hj⟩) <;> omega
  rw [hb,sum_union hd,sum_image he.injOn,sum_image ho.injOn,sum_add_distrib]

/-- The first argument of a transition is the scale, the second the half-row,
the third the current central label and the fourth the next binary digit. -/
structure Rules where
  good : ℕ → ℕ → Finset ℕ
  bad : ℕ → Finset ℕ
  link : ℕ → ℕ → ℕ → ℕ → Finset ℕ

def options (D : Rules) (t i p e : ℕ) :=
  D.link t i p e ∩ D.good (2*t) (2*i+e)

def active (D : Rules) (t : ℕ) : Prop :=
  ∀ i ∈ block t, i ∉ D.bad t →
    (t:ℝ) ≤ 32*((D.good t i).card:ℝ)*(log t)^2 ∧
    ∀ p ∈ D.good t i, ∀ e : ℕ, e ≤ 1 → 2*i+e ∉ D.bad (2*t) →
      (t:ℝ) ≤ 2*((options D t i p e).card:ℝ)*(log t)^12

def strong (D : Rules) : Prop :=
  (∀ᶠ t in atTop, active D t) ∧
  ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, ((D.bad t).card:ℝ)*(log t)^b ≤ t

lemma pos_good {D : Rules} {t i : ℕ} (ht : 0 < t) (h : active D t)
    (hi : i ∈ block t) (hu : i ∉ D.bad t) : (D.good t i).Nonempty := by
  have hc := (h i hi hu).1
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hc
  exact not_le.mpr (show 0 < (t:ℝ) by exact_mod_cast ht) hc

lemma pos_options {D : Rules} {t i p e : ℕ} (ht : 0 < t) (h : active D t)
    (hi : i ∈ block t) (hu : i ∉ D.bad t) (hp : p ∈ D.good t i) (he : e ≤ 1)
    (hv : 2*i+e ∉ D.bad (2*t)) : (options D t i p e).Nonempty := by
  have hc := (h i hi hu).2 p hp e he hv
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hc
  exact not_le.mpr (show 0 < (t:ℝ) by exact_mod_cast ht) hc

#print axioms block_sum
#print axioms pos_options

end
end Barycenter.Flow

-- barycenter-paths/LiveWords.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable (D : Rules) (t i : ℕ)

def live (D : Rules) (t i : ℕ) : ℕ → Finset (List Bool)
  | 0 => if i ∈ D.bad t then ∅ else {[]}
  | k+1 => if i ∈ D.bad t then ∅ else
      ((live D (2*t) (2*i) k).image (List.cons false)) ∪
      ((live D (2*t) (2*i+1) k).image (List.cons true))

def loss (k : ℕ) := 1-((live D t i k).card:ℝ)/2^k

lemma loss_bad (h : i ∈ D.bad t) (k : ℕ) : loss D t i k = 1 := by
  cases k <;> simp [loss,live,h]

lemma loss_zero (h : i ∉ D.bad t) : loss D t i 0 = 0 := by
  simp [loss,live,h]

lemma loss_step (h : i ∉ D.bad t) (k : ℕ) :
    loss D t i (k+1) = (loss D (2*t) (2*i) k + loss D (2*t) (2*i+1) k)/2 := by
  have hi (b : Bool) : Function.Injective (List.cons b) :=
    fun _ _ h => (List.cons.inj h).2
  have hd : Disjoint ((live D (2*t) (2*i) k).image (List.cons false))
      ((live D (2*t) (2*i+1) k).image (List.cons true)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,he⟩ := mem_image.mp hx'
    cases he
  unfold loss
  rw [live,ite_eq_right h,card_union_of_disjoint hd,card_image_of_injective _ (hi false),
    card_image_of_injective _ (hi true),Nat.cast_add,pow_succ]
  ring

lemma loss_nn (k : ℕ) : 0 ≤ loss D t i k := by
  induction k generalizing t i with
  | zero =>
    by_cases h : i ∈ D.bad t
    · rw [loss_bad D t i h]; norm_num
    · rw [loss_zero D t i h]
  | succ k ih =>
    by_cases h : i ∈ D.bad t
    · rw [loss_bad D t i h]; norm_num
    · rw [loss_step D t i h]
      exact div_nonneg (add_nonneg (ih _ _) (ih _ _)) (by norm_num)

lemma loss_mono : Monotone (loss D t i) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing t i with
  | zero =>
    by_cases h : i ∈ D.bad t
    · rw [loss_bad D t i h,loss_bad D t i h]
    · rw [loss_zero D t i h]
      exact loss_nn D _ _ _
  | succ k ih =>
    by_cases h : i ∈ D.bad t
    · rw [loss_bad D t i h,loss_bad D t i h]
    · rw [loss_step D t i h (k+1),loss_step D t i h k]
      exact div_le_div_of_nonneg_right (add_le_add (ih _ _) (ih _ _)) (by norm_num)

lemma live_split {k : ℕ} {bs : List Bool} (h : bs ∈ live D t i (k+1)) :
    i ∉ D.bad t ∧
     ((∃ u ∈ live D (2*t) (2*i) k, false::u = bs) ∨
      (∃ u ∈ live D (2*t) (2*i+1) k, true::u = bs)) := by
  by_cases hi : i ∈ D.bad t
  · simp [live,hi] at h
  exact ⟨hi,by simpa only [live,ite_eq_right hi,mem_union,mem_image] using h⟩

lemma live_length {k : ℕ} {bs : List Bool} (h : bs ∈ live D t i k) :
    bs.length = k := by
  induction k generalizing t i bs with
  | zero =>
    by_cases hi : i ∈ D.bad t
    · simp [live,hi] at h
    simp only [live,ite_eq_right hi,mem_singleton] at h
    rw [h];rfl
  | succ k ih =>
    rcases (live_split D t i h).2 with ⟨l,hl,rfl⟩|⟨l,hl,rfl⟩ <;>
      rw [List.length_cons,ih _ _ hl]

#print axioms loss_step
#print axioms loss_mono
#print axioms live_length

end
end Barycenter.Flow

-- barycenter-paths/DyadicLoss.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable (D : Rules) (t : ℕ)

def exposure (k : ℕ) := ∑ i ∈ block t, loss D t i k
def penalty (i : ℕ) : ℝ := if i ∈ D.bad t then 1 else 0

lemma fee : ∑ i ∈ block t, penalty D t i ≤ ((D.bad t).card:ℝ) := by
  unfold penalty
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card fun i hi => (mem_filter.mp hi).2)

lemma initial : exposure D t 0 ≤ ((D.bad t).card:ℝ) := by
  refine le_trans (sum_le_sum ?_) (fee D t)
  intro i hi
  by_cases h : i ∈ D.bad t
  · rw [loss_bad D t i h,penalty,ite_eq_left h]
  · rw [loss_zero D t i h,penalty,ite_eq_right h]

lemma renewal (k : ℕ) :
    exposure D t (k+1) ≤ ((D.bad t).card:ℝ)+exposure D (2*t) k/2 := by
  calc
    _ ≤ ∑ i ∈ block t, (penalty D t i +
        (loss D (2*t) (2*i) k + loss D (2*t) (2*i+1) k)/2) := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : i ∈ D.bad t
      · rw [loss_bad D t i h,penalty,ite_eq_left h]
        exact le_add_of_nonneg_right (div_nonneg
          (add_nonneg (loss_nn ..) (loss_nn ..)) (by norm_num))
      · rw [loss_step D t i h,penalty,ite_eq_right h,zero_add]
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_div,block_sum t (fun j => loss D (2*t) j k)]
      exact add_le_add (fee D t) le_rfl

lemma log_shift {t : ℕ} (ht : 1 ≤ t) :
    log t + 1/2 ≤ log (2*(t:ℝ)) ∧ log (2*(t:ℝ)) ≤ log t + 1 := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  rw [log_mul (by norm_num) ht'.ne']
  have h1 := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h1
  have h2 := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  constructor <;> linarith

lemma telescope {x y : ℝ} (hx : 4 ≤ x) (hy : x+1/2 ≤ y) (hu : y ≤ x+1)
    (b : ℕ) :
    1/x^(b+1+2) + 1/y^(b+1) ≤ 1/x^(b+1) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hp : x^b ≤ y^b := pow_le_pow_left₀ hx'.le (by linarith) _
  have h1 : 1/y^(b+1) ≤ 1/(x^b*y) := by
    rw [pow_succ]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hp hy'.le)
  refine (add_le_add le_rfl h1).trans ?_
  rw [pow_add _ (b+1),pow_succ x]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg x)]

lemma dyadic_budget {t : ℕ} {b : ℕ} (ht : 1 ≤ t) (hl : 4 ≤ log t) :
    (t:ℝ)/(log t)^(b+1+2) + ((2*t:ℕ):ℝ)/(log ((2*t:ℕ):ℝ))^(b+1)/2 ≤
      (t:ℝ)/(log t)^(b+1) := by
  obtain ⟨ha,hb⟩ := log_shift ht
  push_cast
  have he := mul_le_mul_of_nonneg_left (telescope hl ha hb b)
    (Nat.cast_nonneg (α:=ℝ) t)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

#print axioms renewal
#print axioms dyadic_budget

end
end Barycenter.Flow

-- barycenter-paths/AllDepths.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {D : Rules}

lemma all_horizons (h : strong D) (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ, exposure D t k ≤ (t:ℝ)/(log t)^(b+1) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((h.2 (b+1+2)).and (ht.eventually_ge_atTop 4)).and (eventually_ge_atTop (1:ℕ)))
  apply eventually_atTop.2
  refine ⟨N,fun t hn k => ?_⟩
  induction k generalizing t with
  | zero =>
    obtain ⟨⟨hc,hl⟩,hp⟩ := hN t hn
    change 4 ≤ log t at hl
    have hl' : 1 ≤ log t := by linarith
    have hp' : 0 < log t := by linarith
    refine (initial D t).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl' (show b+1 ≤ b+1+2 by omega)) (Nat.cast_nonneg _)) hc
  | succ k ih =>
    obtain ⟨⟨hc,hl⟩,hp⟩ := hN t hn
    change 4 ≤ log t at hl
    have hp' : 0 < log t := by linarith
    refine (renewal D t k).trans (le_trans ?_ (dyadic_budget hp hl))
    exact add_le_add ((le_div_iff₀ (by positivity)).mpr hc)
      (div_le_div_of_nonneg_right (ih (2*t) (by omega)) (by norm_num))

def drought (D : Rules) (t a : ℕ) := (block t).filter fun i =>
  ∃ k, 1 < loss D t i k * (log t)^a

lemma common_witness {t : ℕ} (ht : 0 ≤ log t) (a : ℕ) :
    ∃ k : ℕ, ∀ i ∈ drought D t a, 1 < loss D t i k * (log t)^a := by
  have hu : ∀ i ∈ drought D t a, ∀ᶠ k : ℕ in atTop,
      1 < loss D t i k * (log t)^a := by
    intro i hi
    obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
    exact eventually_atTop.2 ⟨k,fun l hl => hk.trans_le
      (mul_le_mul_of_nonneg_right (loss_mono D t i hl) (pow_nonneg ht _))⟩
  exact (eventually_all_finset (drought D t a) |>.mpr hu).exists

lemma obstruction_count {t a : ℕ} (ht : 0 ≤ log t) :
    ∃ k : ℕ, ((drought D t a).card:ℝ) ≤ exposure D t k * (log t)^a := by
  obtain ⟨k,hk⟩ := common_witness (D:=D) ht a
  refine ⟨k,?_⟩
  have hc := sum_le_sum (fun i hi => (hk i hi).le)
  rw [sum_const,nsmul_eq_mul,mul_one,←sum_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => loss_nn ..))
    (pow_nonneg ht _))

theorem drought_bound (h : strong D) (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((drought D t a).card:ℝ)*(log t)^b ≤ t := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [all_horizons h (a+b),ht.eventually_ge_atTop 1] with t hh hl
  change 1 ≤ log t at hl
  have hp : 0 < log t := by linarith
  obtain ⟨k,hk⟩ := obstruction_count (D:=D) (a:=a) hp.le
  have he := (le_div_iff₀ (by positivity)).mp (hh k)
  refine (mul_le_mul_of_nonneg_right hk (pow_nonneg hp.le b)).trans ?_
  rw [mul_assoc,←pow_add]
  have hu : 0 ≤ exposure D t k := sum_nonneg (fun _ _ => loss_nn ..)
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hu) he

#print axioms all_horizons
#print axioms drought_bound

end
end Barycenter.Flow

-- barycenter-paths/Strategy.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


abbrev Policy := ℕ → ℕ → ℕ → ℕ → ℕ

def pick (D : Rules) (t i p e : ℕ) :=
  if h : (options D t i p e).Nonempty then (options D t i p e).min' h else 0

def compliant (D : Rules) (f : Policy) : Prop :=
  ∀ t i p e : ℕ, (options D t i p e).Nonempty → f t i p e ∈ options D t i p e

lemma pick_ok (D : Rules) : compliant D (pick D) := by
  intro t i p e h
  unfold pick
  rw [dite_eq_left h]
  exact Finset.min'_mem _ _

def bit (b : Bool) : ℕ := if b then 1 else 0

/-- No choice made by f is allowed to inspect later binary digits. -/
def follows (D : Rules) (f : Policy) (t i p : ℕ) : List Bool → Prop
  | [] => p ∈ D.good t i ∧ i ∉ D.bad t
  | b::bs => p ∈ D.good t i ∧ i ∉ D.bad t ∧
    f t i p (bit b) ∈ options D t i p (bit b) ∧
    (t:ℝ) ≤ 2*((options D t i p (bit b)).card:ℝ)*(log t)^12 ∧
    follows D f (2*t) (2*i+bit b) (f t i p (bit b)) bs

variable {D : Rules} {t i k p : ℕ} {bs : List Bool}

lemma root_ok (h : bs ∈ live D t i k) : i ∉ D.bad t := by
  intro hi
  cases k <;> simp [live,hi] at h

lemma policy_works (ha : ∀ s ≥ t, active D s) (ht : 0 < t)
    (hi : i ∈ block t) (hp : p ∈ D.good t i) (h : bs ∈ live D t i k)
    {f : Policy} (hf : compliant D f) : follows D f t i p bs := by
  induction k generalizing t i p bs with
  | zero =>
    have h0 := root_ok h
    simp only [live,ite_eq_right h0,mem_singleton] at h
    rw [h,follows]
    exact ⟨hp,h0⟩
  | succ k ih =>
    obtain ⟨h0,h'⟩ := live_split D t i h
    have help (b : Bool) (l : List Bool) (hl : l ∈ live D (2*t) (2*i+bit b) k) :
        follows D f t i p (b::l) := by
      have he : bit b ≤ 1 := by cases b <;> decide
      have hc := ha t le_rfl
      have hv := root_ok hl
      have hq := hf t i p (bit b) (pos_options ht hc hi h0 hp he hv)
      rw [follows]
      exact ⟨hp,h0,hq,(hc i hi h0).2 p hp _ he hv,ih
        (fun s hs => ha s (by omega)) (by omega) (next_index hi he) (mem_inter.mp hq).2 hl⟩
    rcases h' with ⟨l,hl,rfl⟩|⟨l,hl,rfl⟩
    · exact help false l (by simpa [bit] using hl)
    · exact help true l hl

/-- All lengths share a single exceptional set of initial rows. -/
theorem uniform_depth (h : strong D) (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log t)^b ≤ t ∧
      ∀ i ∈ block t, i ∉ E →
        (t:ℝ) ≤ 32*((D.good t i).card:ℝ)*(log t)^2 ∧ (D.good t i).Nonempty ∧
        ∀ k : ℕ, ∃ W : Finset (List Bool),
          ((2:ℝ)^k-(W.card:ℝ))*(log t)^(a+1) ≤ 2^k ∧
          ∀ w ∈ W, w.length=k ∧ ∀ p ∈ D.good t i, ∀ f : Policy,
            compliant D f → follows D f t i p w := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.1
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [drought_bound h (a+1) b,hlog.eventually_ge_atTop 2,
    eventually_ge_atTop (N+1)] with t hd hl ht
  change 2 ≤ log t at hl
  refine ⟨drought D t (a+1),hd,?_⟩
  intro i hi hu
  have hc : ∀ k, loss D t i k * (log t)^(a+1) ≤ 1 :=
    fun k => le_of_not_gt (fun hg => hu (mem_filter.mpr ⟨hi,k,hg⟩))
  have hv : i ∉ D.bad t := by
    intro he
    have h0 := hc 0
    rw [loss_bad D t i he,one_mul] at h0
    have h1 := pow_le_pow_right₀ (show 1 ≤ log t by linarith) (show 1 ≤ a+1 by omega)
    rw [pow_one] at h1
    linarith
  have ha := hN t (by omega)
  refine ⟨(ha i hi hv).1,pos_good (by omega) ha hi hv,fun k => ⟨live D t i k,?_,?_⟩⟩
  · have he := hc k
    unfold loss at he
    rw [show 1-((live D t i k).card:ℝ)/2^k =
      ((2:ℝ)^k-(live D t i k).card)/2^k by field_simp] at he
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at he
    exact he
  · intro w hw
    exact ⟨live_length D t i hw,fun _ hp _ hf =>
      policy_works (fun s hs => hN s (by omega)) (by omega) hi hp hw hf⟩

#print axioms pick_ok
#print axioms policy_works
#print axioms uniform_depth

end
end Barycenter.Flow

-- barycenter-paths/AllWords.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k+1 => ((words k).image (List.cons false)) ∪ ((words k).image (List.cons true))

lemma words_count (k : ℕ) : (words k).card = 2^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have hi (b : Bool) : Function.Injective (List.cons b) :=
      fun _ _ h => (List.cons.inj h).2
    have hd : Disjoint ((words k).image (List.cons false))
        ((words k).image (List.cons true)) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,he⟩ := mem_image.mp hx'
      cases he
    rw [words,card_union_of_disjoint hd,card_image_of_injective _ (hi false),
      card_image_of_injective _ (hi true),ih,pow_succ]
    omega

lemma words_of_length {w : List Bool} {k : ℕ} (h : w.length=k) : w ∈ words k := by
  subst k
  induction w with
  | nil => exact mem_singleton_self _
  | cons b w ih =>
    rw [List.length_cons,words]
    cases b
    · exact mem_union_left _ (mem_image.mpr ⟨w,ih,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨w,ih,rfl⟩)

theorem no_word_missing {W : Finset (List Bool)} {k : ℕ} {L : ℝ}
    (hw : ∀ w ∈ W, w.length=k) (hh : (2:ℝ)^k < L)
    (hc : ((2:ℝ)^k-W.card)*L ≤ 2^k) :
    ∀ w : List Bool, w.length=k → w ∈ W := by
  have hu : 2^k ≤ W.card := by
    by_contra! hd
    have he : (W.card:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast (show W.card + 1 ≤ 2^k from hd)
    have hp : 0 ≤ L := le_trans (by positivity) hh.le
    linarith only [mul_le_mul_of_nonneg_right he hp,hc,hh]
  have he : W = words k := eq_of_subset_of_card_le
    (fun w h => words_of_length (hw w h)) (by rwa [words_count])
  rw [he]
  exact fun _ h => words_of_length h

def complete (D : Rules) (a b : ℕ) :=
  ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)*(log t)^b ≤ t ∧
    ∀ i ∈ block t, i ∉ E →
      (t:ℝ) ≤ 32*((D.good t i).card:ℝ)*(log t)^2 ∧ (D.good t i).Nonempty ∧
      ∀ w : List Bool, (2:ℝ)^w.length < (log t)^(a+1) →
      ∀ p ∈ D.good t i, ∀ f : Policy, compliant D f → follows D f t i p w

theorem full_levels {D : Rules} (h : strong D) (a b : ℕ) : complete D a b := by
  filter_upwards [uniform_depth h a b] with t ht
  obtain ⟨E,hE,hr⟩ := ht
  refine ⟨E,hE,?_⟩
  intro i hi he
  obtain ⟨hm,hn,hk⟩ := hr i hi he
  refine ⟨hm,hn,?_⟩
  intro w hw
  obtain ⟨W,hc,hW⟩ := hk w.length
  have hs := no_word_missing (W:=W) (fun z h => (hW z h).1) hw hc w rfl
  exact (hW w hs).2

#print axioms words_count
#print axioms no_word_missing
#print axioms full_levels

end
end Barycenter.Flow

-- barycenter-paths/Infinite.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


def survives (D : Rules) (t i : ℕ) := ∀ k, 2 * loss D t i k ≤ 1

def digit (D : Rules) (t i : ℕ) :=
  if survives D (2*t) (2*i) then (0:ℕ) else 1

variable {D : Rules} {t i p : ℕ}

lemma survives_safe (h : survives D t i) : i ∉ D.bad t := by
  intro hi
  have h0 := h 0
  rw [loss_bad D t i hi] at h0
  norm_num at h0

lemma keep_one (h : survives D t i) :
    survives D (2*t) (2*i) ∨ survives D (2*t) (2*i+1) := by
  have hi := survives_safe h
  by_contra hu
  unfold survives at hu
  push Not at hu
  obtain ⟨⟨k,hk⟩,l,hl⟩ := hu
  have h0 := h (max k l + 1)
  rw [loss_step D t i hi] at h0
  linarith only [hk,hl,h0,loss_mono D (2*t) (2*i) (le_max_left k l),
    loss_mono D (2*t) (2*i+1) (le_max_right k l)]

lemma digit_small (D : Rules) (t i : ℕ) : digit D t i ≤ 1 := by
  unfold digit;split <;> omega

lemma survives_next (h : survives D t i) :
    survives D (2*t) (2*i+digit D t i) := by
  unfold digit
  split
  next hg => exact hg
  next hn => exact (keep_one h).resolve_left hn

structure State where
  time : ℕ
  row : ℕ
  label : ℕ

def valid (D : Rules) (s : State) :=
  0 < s.time ∧ s.row ∈ block s.time ∧ s.label ∈ D.good s.time s.row ∧
  survives D s.time s.row ∧ ∀ u ≥ s.time, active D u

def advance (D : Rules) (f : Policy) (s : State) : State :=
  let e := digit D s.time s.row
  ⟨2*s.time,2*s.row+e,f s.time s.row s.label e⟩

lemma step_safe {s : State} (h : valid D s) {f : Policy} (hf : compliant D f) :
    valid D (advance D f s) ∧
    (advance D f s).label ∈ options D s.time s.row s.label (digit D s.time s.row) ∧
    (s.time:ℝ) ≤ 2*((options D s.time s.row s.label (digit D s.time s.row)).card:ℝ)*
      (log s.time)^12 := by
  obtain ⟨ht,hi,hp,hs,ha⟩ := h
  have hu := survives_next hs
  have hx := ha _ le_rfl
  have he := digit_small D s.time s.row
  have ho := pos_options ht hx hi (survives_safe hs) hp he (survives_safe hu)
  have hq := hf _ _ _ _ ho
  exact ⟨⟨by dsimp [advance];omega,next_index hi he,(mem_inter.mp hq).2,hu,
      fun u hl => ha u (by dsimp [advance] at hl;omega)⟩,hq,
    (hx s.row hi (survives_safe hs)).2 s.label hp _ he (survives_safe hu)⟩

lemma infinite_run {f : Policy} (hf : compliant D f) {s : State} (h : valid D s) :
    ∃ S : ℕ → State, S 0 = s ∧ ∀ k : ℕ, valid D (S k) ∧
      S (k+1) = advance D f (S k) ∧
      (S (k+1)).label ∈ D.link (S k).time (S k).row (S k).label
        (digit D (S k).time (S k).row) := by
  let S := fun k : ℕ => (advance D f)^[k] s
  have step (k : ℕ) : S (k+1) = advance D f (S k) := Function.iterate_succ_apply' .. 
  have hv (k : ℕ) : valid D (S k) := by
    induction k with
    | zero => exact h
    | succ k ih => rw [step];exact (step_safe ih hf).1
  refine ⟨S,rfl,fun k => ⟨hv k,step k,?_⟩⟩
  rw [step]
  exact (mem_inter.mp (step_safe (hv k) hf).2.1).1

theorem starts (h : strong D) (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)*(log t)^b ≤ t ∧
      ∀ i ∈ block t, i ∉ E →
        (t:ℝ) ≤ 32*((D.good t i).card:ℝ)*(log t)^2 ∧
        (D.good t i).Nonempty ∧ ∀ p ∈ D.good t i, valid D ⟨t,i,p⟩ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.1
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [drought_bound h 1 b,he.eventually_ge_atTop 2,eventually_ge_atTop (N+1)]
    with t hd hl ht
  change 2 ≤ log t at hl
  refine ⟨drought D t 1,hd,?_⟩
  intro i hi hf
  have hs : survives D t i := by
    intro k
    have hc : loss D t i k * (log t)^1 ≤ 1 :=
      le_of_not_gt (fun hg => hf (mem_filter.mpr ⟨hi,k,hg⟩))
    rw [pow_one,mul_comm] at hc
    exact le_trans (mul_le_mul_of_nonneg_right hl (loss_nn ..)) hc
  have ht' : 0 < t := by omega
  have ha := hN t (by omega)
  exact ⟨(ha i hi (survives_safe hs)).1,pos_good ht' ha hi (survives_safe hs),
    fun _ hp => ⟨ht',hi,hp,hs,fun u hu => hN u (by change t ≤ u at hu;omega)⟩⟩

#print axioms keep_one
#print axioms infinite_run
#print axioms starts

end
end Barycenter.Flow

-- barycenter-paths/Cylinder.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped ENNReal


def place (k : ℕ) (x : ℝ) := ⌊(2:ℝ)^k*x⌋₊

def cylinder (k i : ℕ) : Set ℝ := Set.Ico ((i:ℝ)/2^k) (((i:ℝ)+1)/2^k)

def strikes (D : Rules) (k : ℕ) : Set ℝ :=
  ⋃ i ∈ D.bad (2^k), cylinder k i

lemma cell_mass (k i : ℕ) :
    volume (cylinder k i) = ENNReal.ofReal (1/(2:ℝ)^k) := by
  rw [cylinder,Real.volume_Ico,←sub_div,add_sub_cancel_left]

lemma strike_mass (D : Rules) (k : ℕ) :
    volume (strikes D k) ≤ ENNReal.ofReal (((D.bad (2^k)).card:ℝ)/2^k) := by
  unfold strikes
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp_rw [cell_mass]
  rw [sum_const,nsmul_eq_mul,one_div,div_eq_mul_inv,ENNReal.ofReal_mul
    (by positivity : (0:ℝ) ≤ ((D.bad (2^k)).card:ℝ)),ENNReal.ofReal_natCast]

lemma place_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (place k x:ℝ) ≤ (2:ℝ)^k*x ∧ (2:ℝ)^k*x < (place k x:ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

lemma at_place (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ∈ cylinder k (place k x) := by
  obtain ⟨h1,h2⟩ := place_bounds k hx
  rw [cylinder,Set.mem_Ico,div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  exact ⟨by linarith,by linarith⟩

lemma place_in (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (4:ℝ) 5) :
    place k x ∈ block (2^k) := by
  obtain ⟨hl,hu⟩ := hx
  have hw : 0 ≤ x := by linarith
  rw [block,mem_Ico,place,Nat.le_floor_iff (by positivity),
    Nat.floor_lt (by positivity)]
  push_cast
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · rw [mul_comm (5:ℝ)]
    exact mul_lt_mul_of_pos_left hu (by positivity)

lemma digit_step (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2*place k x ≤ place (k+1) x ∧ place (k+1) x ≤ 2*place k x+1 := by
  obtain ⟨h1,h2⟩ := place_bounds k hx
  obtain ⟨h3,h4⟩ := place_bounds (k+1) hx
  rw [pow_succ] at h3 h4
  have hu : ((2*place k x:ℕ):ℝ) < (place (k+1) x:ℝ)+1 := by
    push_cast;linarith only [h1,h4]
  have hv : (place (k+1) x:ℝ) < 2*(place k x:ℝ)+2 := by
    linarith only [h2,h3]
  have hm : 2*place k x < place (k+1) x+1 := by exact_mod_cast hu
  have hn : place (k+1) x < 2*place k x+2 := by exact_mod_cast hv
  omega

#print axioms strike_mass
#print axioms place_in
#print axioms digit_step

end
end Barycenter.Flow

-- barycenter-paths/AlmostSafe.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped ENNReal


lemma growing : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma summable_loss {D : Rules} (h : strong D) :
    Summable (fun k : ℕ => ((D.bad (2^k)).card:ℝ)/2^k) := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)).mul_right
    (1/(log 2)^2)
  apply Summable.of_norm_bounded_eventually_nat hs
  filter_upwards [growing.eventually (h.2 2),eventually_ge_atTop (1:ℕ)] with k hk ht
  have hp : 0 < (k:ℝ) := by exact_mod_cast ht
  change ((D.bad (2^k)).card:ℝ)*(log ((2^k:ℕ):ℝ))^2 ≤ ((2^k:ℕ):ℝ) at hk
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_pow] at hk
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hk

theorem almost_safe {D : Rules} (h : strong D) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ico (4:ℝ) 5 →
      ∀ᶠ k : ℕ in atTop, place k x ∈ block (2^k) ∧
        place k x ∉ D.bad (2^k) ∧ active D (2^k) := by
  have h1 := (summable_loss h).tsum_ofReal_ne_top
  have h2 : (∑' k, volume (strikes D k)) ≠ ∞ :=
    ne_of_lt ((tsum_le_tsum (strike_mass D)).trans_lt (lt_top_iff_ne_top.mpr h1))
  filter_upwards [ae_eventually_notMem h2] with x hx
  intro hi
  filter_upwards [hx,growing.eventually h.1] with k hk ha
  refine ⟨place_in k hi,?_,ha⟩
  intro hbad
  exact hk (Set.mem_iUnion.mpr ⟨place k x,Set.mem_iUnion.mpr
    ⟨hbad,at_place k (by linarith [hi.1])⟩⟩)

#print axioms summable_loss
#print axioms almost_safe

end
end Barycenter.Flow

-- barycenter-paths/MovingRows.lean
namespace Barycenter.Flow
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped ENNReal


def nextBit (k : ℕ) (x : ℝ) := place (k+1) x - 2*place k x

lemma next_ok {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    nextBit k x ≤ 1 ∧ place (k+1) x = 2*place k x + nextBit k x := by
  have := digit_step k hx
  unfold nextBit;omega

def walk (f : Policy) (x : ℝ) (K p : ℕ) : ℕ → ℕ
  | 0 => p
  | j+1 => f (2^(K+j)) (place (K+j) x) (walk f x K p j) (nextBit (K+j) x)

def tailGood (D : Rules) (x : ℝ) (K : ℕ) :=
  ∀ k ≥ K, place k x ∈ block (2^k) ∧ place k x ∉ D.bad (2^k) ∧ active D (2^k)

def pathOK (D : Rules) (x : ℝ) (K p : ℕ) (f : Policy) (j : ℕ) : Prop :=
  let k := K+j
  let q := walk f x K p j
  let e := nextBit k x
  q ∈ D.good (2^k) (place k x) ∧
    walk f x K p (j+1) ∈ options D (2^k) (place k x) q e ∧
    ((2^k:ℕ):ℝ) ≤ 2*((options D (2^k) (place k x) q e).card:ℝ)*(log ((2^k:ℕ):ℝ))^12

variable {D : Rules} {x : ℝ} {K p : ℕ} {f : Policy}

lemma run_good (hs : tailGood D x K) (hx : 0 ≤ x) (hf : compliant D f)
    (hp : p ∈ D.good (2^K) (place K x)) (j : ℕ) :
    pathOK D x K p f j := by
  have step (m : ℕ)
      (hq : walk f x K p m ∈ D.good (2^(K+m)) (place (K+m) x)) :
      pathOK D x K p f m := by
    obtain ⟨hi,hu,ha⟩ := hs (K+m) (by omega)
    have hv := (hs (K+m+1) (by omega)).2.1
    obtain ⟨he,he'⟩ := next_ok hx (K+m)
    rw [he',pow_succ'] at hv
    refine ⟨hq,?_,(ha _ hi hu).2 _ hq _ he hv⟩
    rw [walk]
    exact hf _ _ _ _ (pos_options (by positivity) ha hi hu hq he hv)
  induction j with
  | zero => exact step 0 hp
  | succ j ih =>
    apply step
    have hq := (mem_inter.mp ih.2.1).2
    rw [←(next_ok hx (K+j)).2,←pow_succ'] at hq
    exact hq

theorem almost_walk (h : strong D) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ico (4:ℝ) 5 →
    ∀ᶠ K : ℕ in atTop,
      ((2^K:ℕ):ℝ) ≤ 32*((D.good (2^K) (place K x)).card:ℝ)*(log ((2^K:ℕ):ℝ))^2 ∧
      (D.good (2^K) (place K x)).Nonempty ∧
      ∀ p ∈ D.good (2^K) (place K x), ∀ f : Policy, compliant D f →
        ∀ j : ℕ, pathOK D x K p f j := by
  filter_upwards [almost_safe h] with x hx
  intro hi
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx hi)
  filter_upwards [eventually_ge_atTop N] with K hK
  obtain ⟨hr,hu,ha⟩ := hN K hK
  exact ⟨(ha _ hr hu).1,pos_good (by positivity) ha hr hu,
    fun _ hp _ hf => run_good (fun k hk => hN k (by omega)) (by linarith [hi.1]) hf hp⟩

#print axioms run_good
#print axioms almost_walk

end
end Barycenter.Flow

-- barycenter-paths/Relay.lean
namespace Barycenter.Relay
open Finset Real Filter Barycenter.Flow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000


abbrev parents := P2Rows.parents
abbrev mid := Barycenter.Mid

structure Model where
  drop : ℕ → ℕ → Finset ℕ
  rows : ℕ → Finset ℕ
  children : ℕ → ℕ → ℕ → ℕ → Finset ℕ

def run (A : Model) : Rules where
  good t i := parents (2*i) \ A.drop t i
  bad := A.rows
  link := A.children

def few (F : ℕ → Finset ℕ) :=
  ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, ((F t).card:ℝ)*(log t)^b ≤ t

def ready (A : Model) (t : ℕ) : Prop :=
  ∀ i ∈ Flow.block t, i ∉ A.rows t →
    (t:ℝ) ≤ 16*((parents (2*i)).card:ℝ)*(log t)^2 ∧
    ((A.drop t i).card:ℝ)*(log t)^13 ≤ t ∧
    ∀ p ∈ (run A).good t i, ∀ e : ℕ, e ≤ 1 →
      A.children t i p e ⊆ parents (2*(2*i+e)) ∧
      (t:ℝ) ≤ (((A.children t i p e).card:ℝ)+1)*(log t)^12

def suitable (A : Model) := few A.rows ∧ ∀ᶠ t : ℕ in atTop, ready A t

lemma gain_margin {T P D G L : ℝ} (hl : 32 ≤ L) (hd : 0 ≤ D)
    (hp : T ≤ 16*P*L^2) (hm : D*L^13 ≤ T) (h : P ≤ G+D) :
    T ≤ 32*G*L^2 := by
  have hx : 32*L^2 ≤ L^13 := calc
    _ ≤ L*L^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = L^3 := by ring
    _ ≤ L^13 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [hp,hm,mul_le_mul_of_nonneg_left hx hd,
    mul_le_mul_of_nonneg_right h (sq_nonneg L)]

lemma move_margin {T C D G L U : ℝ} (hl : 32 ≤ L) (hu : L ≤ U)
    (hd : 0 ≤ D) (ht : L^13 ≤ T) (hc : T ≤ (C+1)*L^12)
    (hm : D*U^13 ≤ 2*T) (h : C ≤ G+D) :
    T ≤ 2*G*L^12 := by
  have hp : 0 ≤ L := by linarith
  have hx : 32*L^12 ≤ L^13 := by
    rw [pow_succ L 12,mul_comm (L^12)]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have hy := hx.trans (pow_le_pow_left₀ hp hu _)
  linarith only [hc,hm,ht,hx,mul_le_mul_of_nonneg_left hy hd,
    mul_le_mul_of_nonneg_right h (pow_nonneg hp 12),
    show 0 ≤ L^12 by positivity]

lemma card_margin {C P D : Finset ℕ} (hc : C ⊆ P) :
    C.card ≤ (C ∩ (P \ D)).card + D.card := by
  have hh : C \ D ⊆ C ∩ (P \ D) := by
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨hm,mem_sdiff.mpr ⟨hc hm,hn⟩⟩
  exact le_trans (card_le_card_sdiff_add_card (s:=C) (t:=D))
    (Nat.add_le_add_right (card_le_card hh) _)

lemma make_active {A : Model} {t : ℕ} (hr : ready A t) (hs : ready A (2*t))
    (ht : 1 ≤ t) (hl : 32 ≤ log t) (hp : (log t)^13 ≤ (t:ℝ)) :
    active (run A) t := by
  intro i hi hf
  obtain ⟨hm,hd,hc⟩ := hr i hi hf
  constructor
  · exact gain_margin hl (Nat.cast_nonneg _) hm hd (by
      change _ ≤ (((parents (2*i) \ A.drop t i).card:ℝ)) + _
      exact_mod_cast card_le_card_sdiff_add_card)
  intro p hu e he hn
  obtain ⟨hq,ht'⟩ := hc p hu e he
  have hh := (hs _ (next_index hi he) hn).2.1
  have hh' : log t ≤ log ((2*t:ℕ):ℝ) := log_le_log
    (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast (show t ≤ 2*t by omega))
  have ht'' : ↑(2*t:ℕ) = 2*(t:ℝ) := by push_cast;rfl
  have hw : ((A.drop (2*t) (2*i+e)).card:ℝ) * (log ((2*t:ℕ):ℝ))^13 ≤ 2*(t:ℝ) :=
    hh.trans_eq ht''
  refine move_margin hl hh' (Nat.cast_nonneg _) hp ht' hw ?_
  change _ ≤ ((A.children t i p e ∩ (parents (2*(2*i+e)) \ A.drop (2*t) (2*i+e))).card:ℝ) + _
  exact_mod_cast (card_margin (D:=A.drop (2*t) (2*i+e)) hq)

lemma high_power (a : ℕ) : ∀ᶠ t : ℕ in atTop, (log t)^a ≤ (t:ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n:=a)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h] with t ht
  simp only [id,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t),one_mul] at ht
  exact (le_abs_self _).trans ht

theorem strong_of_suitable {A : Model} (h : suitable A) : strong (run A) := by
  refine ⟨?_,h.1⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.2
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [he.eventually_ge_atTop 32,high_power 13,eventually_ge_atTop (N+1)]
    with t hl hp ht
  exact make_active (hN _ (by omega)) (hN _ (by omega)) (by omega) hl hp

#print axioms make_active
#print axioms strong_of_suitable

end
end Barycenter.Relay

-- barycenter-paths/Slices.lean
namespace Barycenter.Relay
open Finset Real Filter Barycenter.Flow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000


def slice (E : Finset (ℕ × ℕ)) (i : ℕ) :=
  (E.filter fun x => x.1=2*i).image Prod.snd

def overloaded (F : ℕ → Finset (ℕ × ℕ)) (t : ℕ) := (Flow.block t).filter fun i =>
  (t:ℝ) < ((slice (F t) i).card:ℝ)*(log t)^13

lemma slice_contains {n p : ℕ} {E : Finset (ℕ × ℕ)} (h : (2*n,p) ∈ E) :
    p ∈ slice E n :=
  mem_image.mpr ⟨(2*n,p),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma slice_budget (E : Finset (ℕ × ℕ)) (W : Finset ℕ) :
    (∑ i ∈ W, (slice E i).card) ≤ E.card := by
  let f : ℕ → ℕ := fun i => 2*i
  have hf : Function.Injective f := by intro i j h;unfold f at h;omega
  have hh := sum_card_fiberwise_eq_card_filter E (W.image f) Prod.fst
  rw [sum_image hf.injOn] at hh
  refine le_trans (b:=∑ i ∈ W, (E.filter fun x : ℕ × ℕ => x.1 = f i).card)
    (sum_le_sum fun i _ => by unfold slice f;exact card_image_le) ?_
  rw [hh]
  exact card_le_card (filter_subset _ _)

lemma few_overloaded {F : ℕ → Finset (ℕ × ℕ)}
    (hf : ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, ((F t).card:ℝ)*(log t)^b ≤ (t:ℝ)^2) :
    few (overloaded F) := by
  intro b
  filter_upwards [hf (13+b),eventually_ge_atTop (1:ℕ)] with t hh ht
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have hl : 0 ≤ log t := log_natCast_nonneg _
  have ho : ((overloaded F t).card:ℝ)*t ≤ ((F t).card:ℝ)*(log t)^13 := by
    rw [←nsmul_eq_mul,←sum_const]
    have hc : (∑ i ∈ overloaded F t, ((slice (F t) i).card:ℝ)) ≤ ((F t).card:ℝ) := by
      exact_mod_cast slice_budget (F t) (overloaded F t)
    exact (sum_le_sum (g:=fun i => ((slice (F t) i).card:ℝ)*(log t)^13)
      fun i hi => (mem_filter.mp hi).2.le).trans
      (by rw [←sum_mul];exact mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pow_add] at hh
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh,mul_le_mul_of_nonneg_right ho (pow_nonneg hl b)]

def rowExclusions (F : ℕ → Finset (ℕ × ℕ)) (t : ℕ) :=
  (Twin.holes (8*t)).image (fun x => x/2) ∪ overloaded F t

lemma few_rowExclusions {F : ℕ → Finset (ℕ × ℕ)}
    (hf : ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, ((F t).card:ℝ)*(log t)^b ≤ (t:ℝ)^2) :
    few (rowExclusions F) :=
  by
    intro b
    have hh : P2Rows.Sparse 1 (overloaded F) := by
      intro a
      simpa only [pow_one] using few_overloaded hf a
    have hu := (P2Rows.sparse_holes.map (fun x => x/2)).union hh
    simpa only [pow_one,rowExclusions] using hu b

#print axioms slice_budget
#print axioms few_rowExclusions

end
end Barycenter.Relay

-- barycenter-paths/SieveRelay.lean
namespace Barycenter.Relay
open Finset Real Filter Barycenter.Flow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000


abbrev Filter4 := ℕ → ℕ → Prop

def steps (T : Filter4) (t i p e : ℕ) :=
  let m := 2*(2*i+e)
  (parents m).filter fun q => ∃ r : ℕ, r < m ∧ r.Prime ∧ q ≠ r ∧
    Nat.dist (q+r) (4*p+2*e) ≤ 2 ∧ T t (m-r)

def boundedModel (T : Filter4) (F : ℕ → Finset (ℕ × ℕ)) : Model where
  drop t i := slice (F t) i
  rows := rowExclusions F
  children := steps T

def seats (T : Filter4) (t m y : ℕ) :=
  (range m).filter fun q => ∃ r : ℕ,
    (q < m ∧ q.Prime ∧ (m-q).Prime) ∧ r < m ∧ r.Prime ∧ q ≠ r ∧
    mid m q ∧ q+r=y ∧ T t (m-r)

def wide (T : Filter4) (t m y : ℕ) :=
  (t:ℝ)/(log t)^12 < ((seats T t m y).card:ℝ)+1

lemma to_steps {T : Filter4} {t i p e y : ℕ} (hd : Nat.dist y (4*p+2*e) ≤ 2) :
    seats T t (2*(2*i)+2*e) y ⊆ steps T t i p e := by
  rw [show 2*(2*i)+2*e = 2*(2*i+e) by omega]
  intro q hq
  obtain ⟨_,r,hq,hr,hp,hne,hm,he,hu⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨P2Rows.parent_mem.mpr ⟨hq,hm⟩,r,hr,hp,hne,he.symm ▸ hd,hu⟩

def plenty_at (T : Filter4) (F : ℕ → Finset (ℕ × ℕ)) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → mid n p → (n,p)∉F t →
    ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧
      wide T t (2*n+2*e) y

theorem from_sieve {T : Filter4} {F : ℕ → Finset (ℕ × ℕ)}
    (hf : ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, ((F t).card:ℝ)*(log t)^b ≤ (t:ℝ)^2)
    (hw : plenty_at T F) : suitable (boundedModel T F) := by
  refine ⟨few_rowExclusions hf,?_⟩
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hw,he.eventually_ge_atTop 32,eventually_ge_atTop (32:ℕ)] with t h hl ht
  change 32 ≤ log t at hl
  intro i hi hu
  have hf' : 2*i ∉ Twin.holes (8*t) := fun hf' =>
    hu (mem_union_left _ (mem_image.mpr ⟨2*i,hf',by omega⟩))
  have hdrop : ((slice (F t) i).card:ℝ)*(log t)^13 ≤ t :=
    le_of_not_gt (fun h' => hu (mem_union_right _ (mem_filter.mpr ⟨hi,h'⟩)))
  have hb' := mem_Ico.mp hi
  refine ⟨P2Rows.parents_lower ht (by omega) (by omega) (even_two_mul _) hf',hdrop,?_⟩
  intro p hp e he'
  have hb := mem_Ico.mp hi
  have hpm := (P2Rows.parent_mem.mp (mem_sdiff.mp hp).1).2
  have hpf : (2*i,p) ∉ F t := fun h' => (mem_sdiff.mp hp).2 (slice_contains h')
  obtain ⟨y,hd,_,hr⟩ := h (2*i) p (by omega) (by omega) hpm hpf e he'
  have hs := to_steps (T:=T) (t:=t) (i:=i) hd
  have hp' : 0 < log t := by linarith
  refine ⟨filter_subset _ _,(div_le_iff₀ (by positivity : 0 < (log t)^12)).mp ?_⟩
  unfold wide at hr
  exact hr.le.trans (add_le_add_left (Nat.cast_le.mpr (card_le_card hs)) 1)

#print axioms from_sieve

end
end Barycenter.Relay

-- barycenter-paths/Chains.lean
namespace Barycenter.Relay
open Finset Real Filter Barycenter.Flow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000


/-- An infinite sequence of central Goldbach labels. T tests the fourth entry. -/
def chain (T : Filter4) (t i p : ℕ) : Prop :=
  ∃ n P e : ℕ → ℕ, n 0 = 2*i ∧ P 0 = p ∧ ∀ k : ℕ,
    8*(2^k*t) ≤ n k ∧ n k < 10*(2^k*t) ∧ Even (n k) ∧ P k ∈ parents (n k) ∧
    e k ≤ 1 ∧ n (k+1) = 2*n k+2*e k ∧
    ∃ r : ℕ, r < n (k+1) ∧ r.Prime ∧ P (k+1) ≠ r ∧
      Nat.dist (P (k+1)+r) (4*P k+2*e k) ≤ 2 ∧ T (2^k*t) (n (k+1)-r)

lemma give_chain {A : Model} {T : Filter4} (ha : A.children = steps T)
    {t i p : ℕ} (hs : valid (run A) ⟨t,i,p⟩) : chain T t i p := by
  obtain ⟨S,h0,hw⟩ := infinite_run (pick_ok _) hs
  have ht (k : ℕ) : (S k).time = 2^k*t := by
    induction k with
    | zero => rw [h0];simp
    | succ k ih =>
      rw [(hw k).2.1]
      dsimp only [advance]
      rw [ih,pow_succ]
      ring
  let e := fun k => digit (run A) (S k).time (S k).row
  refine ⟨fun k => 2*(S k).row,fun k => (S k).label,e,?_,?_,?_⟩
  · simp only [h0]
  · simp only [h0]
  intro k
  dsimp only
  obtain ⟨⟨_,hi,hp,_,_⟩,he,hl⟩ := hw k
  have hm := mem_Ico.mp hi
  rw [ht k] at hm
  have hr : (S (k+1)).row = 2*(S k).row+e k := by rw [he];rfl
  refine ⟨by omega,by omega,even_two_mul _,(mem_sdiff.mp hp).1,
    digit_small _ _ _,by omega,?_⟩
  change (S (k+1)).label ∈ A.children (S k).time (S k).row (S k).label (e k) at hl
  rw [ha,ht k] at hl
  obtain ⟨r,hr',h1,h2,h3,h4⟩ := (mem_filter.mp hl).2
  rw [hr]
  exact ⟨r,hr',h1,h2,h3,h4⟩

theorem recurring {A : Model} {T : Filter4} (ha : A.children = steps T)
    (h : strong (run A)) (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)*(log t)^b ≤ t ∧
      ∀ i ∈ Flow.block t, i ∉ E → ∃ G ⊆ parents (2*i), G.Nonempty ∧
        (t:ℝ) ≤ 32*(G.card:ℝ)*(log t)^2 ∧ ∀ p ∈ G, chain T t i p := by
  filter_upwards [starts h b] with t ht
  obtain ⟨E,hE,he⟩ := ht
  refine ⟨E,hE,?_⟩
  intro i hi hf
  obtain ⟨h1,h2,h3⟩ := he i hi hf
  exact ⟨(run A).good t i,sdiff_subset,h2,h1,fun p hp => give_chain ha (h3 p hp)⟩

#print axioms give_chain
#print axioms recurring

end
end Barycenter.Relay

-- barycenter-paths/Rays.lean
namespace Barycenter.Relay
open Finset Real Filter Barycenter.Flow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

open MeasureTheory

def row (k : ℕ) (x : ℝ) := 2*place k x

def fullRay (T : Filter4) (f : Policy) (x : ℝ) (K p : ℕ) : Prop :=
  ∀ j : ℕ,
            let k := K+j
            let n := row k x
            let m := row (k+1) x
            let q := walk f x K p (j+1)
            let e := nextBit k x
            e ≤ 1 ∧ m = 2*n+2*e ∧
            walk f x K p j ∈ parents n ∧ q ∈ parents m ∧
            ∃ r : ℕ, r < m ∧ r.Prime ∧ q ≠ r ∧
              Nat.dist (q+r) (4*walk f x K p j + 2*e) ≤ 2 ∧ T (2^k) (m-r)

def along (T : Filter4) (f : Policy) :=
  ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ico (4:ℝ) 5 →
    ∀ᶠ K : ℕ in atTop,
      ∃ G ⊆ parents (row K x), G.Nonempty ∧
        ((2^K:ℕ):ℝ) ≤ 32*(G.card:ℝ)*(log ((2^K:ℕ):ℝ))^2 ∧
        ∀ p ∈ G, fullRay T f x K p

lemma trace_proof {A : Model} {T : Filter4} (ha : A.children = steps T)
    {x : ℝ} {K p : ℕ} {f : Policy} (hx : 0 ≤ x)
    (h : ∀ j : ℕ, pathOK (run A) x K p f j) : fullRay T f x K p := by
  intro j
  dsimp only [row]
  obtain ⟨he,he'⟩ := next_ok hx (K+j)
  have hp := (mem_sdiff.mp (h j).1).1
  have hq := (mem_inter.mp (h j).2.1).1
  change walk f x K p (j+1) ∈ A.children (2^(K+j)) (place (K+j) x)
    (walk f x K p j) (nextBit (K+j) x) at hq
  rw [ha] at hq
  rw [he']
  exact ⟨he,by omega,hp,mem_filter.mp hq⟩

theorem metric_relay {A : Model} {T : Filter4} (ha : A.children = steps T)
    (h : strong (run A)) : along T (pick (run A)) := by
  filter_upwards [almost_walk h] with x hx
  intro hi
  filter_upwards [hx hi] with K hK
  exact ⟨(run A).good (2^K) (place K x),sdiff_subset,hK.2.1,hK.1,fun _ hp =>
    trace_proof ha (by linarith [hi.1]) (hK.2.2 _ hp _ (pick_ok _))⟩

#print axioms trace_proof
#print axioms metric_relay

end
end Barycenter.Relay

-- barycenter-p2/TreeTwo.lean
namespace Barycenter.Relay
open Finset Real Filter Barycenter.Flow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000


def viaTwo := boundedModel Barycenter.Chen.Strict2 BranchTwo.excluded

theorem suitableTwo : suitable viaTwo := by
  apply from_sieve (BranchTwo.few_excluded Barycenter.Frequencies.Grid.input3 Barycenter.Chen.signal)
  exact BranchTwo.rich_distance

theorem strongTwo : strong (run viaTwo) := strong_of_suitable suitableTwo

theorem treeTwo (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log t)^b ≤ t ∧
      ∀ i ∈ block t, i ∉ E →
        (t:ℝ) ≤ 32*(((run viaTwo).good t i).card:ℝ)*(log t)^2 ∧
        ((run viaTwo).good t i).Nonempty ∧
        ∀ k : ℕ, ∃ W : Finset (List Bool),
          ((2:ℝ)^k-(W.card:ℝ))*(log t)^(a+1) ≤ 2^k ∧
          ∀ w ∈ W, w.length=k ∧ ∀ p ∈ (run viaTwo).good t i, ∀ f : Policy,
            compliant (run viaTwo) f → follows (run viaTwo) f t i p w :=
  uniform_depth strongTwo a b

#print axioms suitableTwo
#print axioms treeTwo

end
end Barycenter.Relay

-- barycenter-p2/RayTwo.lean
namespace Barycenter.Relay
open Finset Real Filter Barycenter.Flow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000


theorem raysTreeTwo  : along Barycenter.Chen.Strict2 (pick (run viaTwo)) :=
  metric_relay (A:=viaTwo) rfl (strongTwo)

theorem infiniteTreeTwo  (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)*(log t)^b ≤ t ∧
      ∀ i ∈ Flow.block t, i ∉ E → ∃ G ⊆ parents (2*i), G.Nonempty ∧
        (t:ℝ) ≤ 32*(G.card:ℝ)*(log t)^2 ∧ ∀ p ∈ G, chain Barycenter.Chen.Strict2 t i p :=
  recurring (A:=viaTwo) rfl (strongTwo) b

#print axioms raysTreeTwo
#print axioms infiniteTreeTwo

end
end Barycenter.Relay
