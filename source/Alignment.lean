-- Permanent paths with simultaneous prefixwise Hamming bounds for arbitrary targets.
-- Partial result for L-goldbach-gn11-central-barycenter. See ALIGNMENT.md.
-- Depends on the companion Pad and its recursively checked prerequisites.
import Pad

-- alignCharge
namespace Barycenter.Alignment
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}


def allowance (g r : ℕ) : ℝ := (2*(r:ℝ)+1-g)^2-g
def slack (D : SetN) (b t : ℕ) (X : Finset ℕ) (g r : ℕ) :=
  ∀ d : ℕ, load D b t X d < X.card * allowance g r

lemma identity (g r : ℕ) :
    allowance (g+1) (r+1) + allowance (g+1) r = 2*allowance g r := by
  unfold allowance
  push_cast
  ring

lemma slack_start (hi : i∈block t) (hv : i∉fence D b t) :
    slack D b t {i} 0 0 := by
  intro d
  have h := light_start hi hv d
  rw [card_singleton,Nat.cast_one] at h
  norm_num [allowance]
  linarith only [h]

lemma slack_sum (hs : slack D b t X g r) (d : ℕ) :
    load D b (2*t) (both X) d < X.card * (2*allowance g r) := by
  have hh := hs (d+1)
  unfold load at hh ⊢
  rw [sum_both]
  simp only [potential] at hh
  rw [sum_add_distrib,←sum_div] at hh
  have hc : 0 ≤ ∑ i∈X, charge D b t i := by
    apply sum_nonneg
    intro i _
    unfold charge
    split <;> positivity
  linarith only [hh,hc]

lemma slack_both (hs : slack D b t X g r) :
    slack D b (2*t) (both X) g r := by
  intro d
  rw [both_count,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [slack_sum hs d]

lemma fork_load (he : e ≤ 1) (D : SetN) (b t d : ℕ) (X : Finset ℕ) :
    load D b (2*t) (fork X e) d + load D b (2*t) (fork X (1-e)) d =
      load D b (2*t) (both X) d := by
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · exact two_loads D b t d X
  rw [Nat.sub_self,add_comm]
  exact two_loads D b t d X

lemma slack_pick (he : e≤1) (hs : slack D b t X g r) :
    slack D b (2*t) (fork X e) (g+1) (r+1) ∨
    slack D b (2*t) (fork X (1-e)) (g+1) r := by
  by_contra hn
  unfold slack at hn
  push Not at hn
  obtain ⟨⟨d,hd⟩,⟨k,hk⟩⟩ := hn
  rw [fork_count] at hd hk
  have hh := slack_sum hs (max d k)
  rw [←fork_load he,←identity,mul_add] at hh
  linarith only [hh,hd,hk,load_mono D b (2*t) (fork X e) (le_max_left d k),
    load_mono D b (2*t) (fork X (1-e)) (le_max_right d k)]

lemma slack_pos (hs : slack D b t X g r) : 0 < allowance g r := by
  by_contra! h
  have hh := hs 0
  simp only [load,potential,sum_const_zero] at hh
  exact hh.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)

#print axioms identity
#print axioms slack_pick
#print axioms slack_pos
end
end Barycenter.Alignment

-- alignState
namespace Barycenter.Alignment
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}


def openSteps (M : Mask) : ℕ → ℕ
  | 0 => 0
  | k+1 => if M k then openSteps M k else openSteps M k + 1

def hits (M : Mask) (E σ : Bits) : ℕ → ℕ
  | 0 => 0
  | k+1 => if M k then hits M E σ k
    else hits M E σ k + if σ k = E k then 1 else 0

def pickBit (D : SetN) (b t : ℕ) (X : Finset ℕ) (g r e : ℕ) :=
  if slack D b (2*t) (fork X e) (g+1) (r+1) then e else 1-e

lemma pick_binary (he : e ≤ 1) (D : SetN) (b t : ℕ) (X : Finset ℕ) (g r : ℕ) :
    pickBit D b t X g r e ≤ 1 := by
  unfold pickBit
  split <;> omega

lemma pick_slack (he : e ≤ 1) (hs : slack D b t X g r) :
    let y := pickBit D b t X g r e
    slack D b (2*t) (fork X y) (g+1) (r + if y=e then 1 else 0) := by
  dsimp only [pickBit]
  split
  next h => simpa using h
  next h =>
    rw [ite_eq_right (by omega : 1-e ≠ e),add_zero]
    exact (slack_pick he hs).resolve_left h

def state (D : SetN) (M : Mask) (E : Bits) (b t i : ℕ) : ℕ → Finset ℕ × ℕ
  | 0 => ({i},0)
  | k+1 =>
    let z := state D M E b t i k
    let y := pickBit D b (scale t k) z.1 (openSteps M k) z.2 (E k)
    if M k then (both z.1,z.2)
    else (fork z.1 y,z.2 + if y=E k then 1 else 0)

def guide (D : SetN) (M : Mask) (E : Bits) (b t i k : ℕ) :=
  let z := state D M E b t i k
  pickBit D b (scale t k) z.1 (openSteps M k) z.2 (E k)

lemma guide_binary (he : binary E) (D : SetN) (M : Mask) (b t i : ℕ) :
    binary (guide D M E b t i) := fun k => pick_binary (he k) ..

lemma state_slack (hi : i∈block t) (hv : i∉fence D b t)
    (he : binary E) (M : Mask) (k : ℕ) :
    let z := state D M E b t i k
    slack D b (scale t k) z.1 (openSteps M k) z.2 := by
  induction k with
  | zero => simpa only [state,scale,openSteps,pow_zero,one_mul] using slack_start hi hv
  | succ k ih =>
    rw [scale_succ,state,openSteps]
    dsimp only
    split
    · exact slack_both ih
    exact pick_slack (he k) ih

lemma state_card (D : SetN) (M : Mask) (E : Bits) (b t i k : ℕ) :
    (state D M E b t i k).1.card = width M k := by
  induction k with
  | zero => simp [state,width]
  | succ k ih =>
    rw [state,width]
    split <;> simp only [both_count,fork_count,ih]

lemma state_hits (hs : follows M (guide D M E b t i) σ) (k : ℕ) :
    hits M E σ k = (state D M E b t i k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,hits]
    split
    · exact ih
    next h =>
      rw [ih,(hs k).2 (by simpa using h)]
      rfl

lemma state_contains (hs : follows M (guide D M E b t i) σ) (k : ℕ) :
    branch i σ k ∈ (state D M E b t i k).1 := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih =>
    rw [branch,state]
    split
    · have he := (hs k).1
      rcases (show σ k = 0 ∨ σ k = 1 by omega) with hh|hh
      · rw [hh]
        exact mem_union_left _ (mem_image.mpr ⟨_,ih,rfl⟩)
      rw [hh]
      exact mem_union_right _ (mem_image.mpr ⟨_,ih,rfl⟩)
    next h =>
      rw [(hs k).2 (by simpa using h)]
      exact mem_image.mpr ⟨_,ih,rfl⟩

#print axioms state_slack
#print axioms state_hits
#print axioms state_contains
end
end Barycenter.Alignment

-- alignHits
namespace Barycenter.Alignment
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}


lemma open_card (M : Mask) (k : ℕ) :
    openSteps M k = ((range k).filter fun u => M u = false).card := by
  induction k with
  | zero => simp [openSteps]
  | succ k ih =>
    rw [openSteps,range_add_one,filter_insert]
    cases h : M k <;> simp [ih]

lemma hit_card (M : Mask) (E σ : Bits) (k : ℕ) :
    hits M E σ k = ((range k).filter fun u => M u=false ∧ σ u=E u).card := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [hits,range_add_one,filter_insert]
    cases h : M k <;> by_cases hu : σ k = E k <;> simp [ih,hu]

lemma hit_range (M : Mask) (E σ : Bits) (k : ℕ) :
    hits M E σ k ≤ openSteps M k ∧ openSteps M k ≤ k := by
  rw [open_card,hit_card]
  refine ⟨card_le_card (fun u hu => ?_), (card_filter_le _ _).trans_eq (card_range _)⟩
  obtain ⟨hu,hm,_⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,hm⟩

def accurate (M : Mask) (E σ : Bits) :=
  ∀ k, (openSteps M k:ℝ) + Real.sqrt (openSteps M k) < 2*(hits M E σ k:ℝ)+1

lemma trend (hh : ∀ k, 0 < allowance (openSteps M k) (hits M E σ k)) (k : ℕ) :
    openSteps M k ≤ 2 * hits M E σ k := by
  induction k with
  | zero => simp [hits,openSteps]
  | succ k ih =>
    by_contra! hfail
    have he : openSteps M (k+1) = 2 * hits M E σ (k+1) + 1 := by
      have hv : openSteps M (k+1) ≤ openSteps M k + 1 := by
        rw [openSteps]
        split <;> omega
      have hw : hits M E σ k ≤ hits M E σ (k+1) := by
        rw [hits]
        split <;> omega
      omega
    have hp := hh (k+1)
    rw [he,allowance] at hp
    push_cast at hp
    have hq := Nat.cast_nonneg (α:=ℝ) (hits M E σ (k+1))
    nlinarith only [hp,hq]

lemma accuracy (hh : ∀ k, 0 < allowance (openSteps M k) (hits M E σ k)) :
    accurate M E σ := by
  intro k
  have hu : (openSteps M k:ℝ) ≤ 2*(hits M E σ k:ℝ) := by exact_mod_cast trend hh k
  have hv := hh k
  unfold allowance at hv
  have he := sq_sqrt (Nat.cast_nonneg (α:=ℝ) (openSteps M k))
  have hp := sqrt_nonneg (openSteps M k)
  nlinarith only [hu,hv,he,hp]

theorem guide_accuracy (hi : i∈block t) (hv : i∉fence D b t)
    (he : binary E) (hs : follows M (guide D M E b t i) σ) :
    accurate M E σ := by
  apply accuracy
  intro k
  rw [state_hits hs]
  exact slack_pos (state_slack hi hv he M k)

#print axioms open_card
#print axioms hit_card
#print axioms guide_accuracy
end
end Barycenter.Alignment

-- alignPair
namespace Barycenter.Alignment
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}


lemma allowance_upper (hl : 4 ≤ log t) (hr : r ≤ g) (hg : g ≤ k) :
    allowance g r ≤ (log (scale t k))^3 := by
  have hk : (k:ℝ)+1 ≤ 2*log (scale t k) := by linarith only [scale_log hl k]
  have hL : 4 ≤ log (scale t k) := by
    linarith only [scale_log hl k,Nat.cast_nonneg (α:=ℝ) k]
  have hr' : (r:ℝ) ≤ g := Nat.cast_le.mpr hr
  have hg' : (g:ℝ) ≤ k := Nat.cast_le.mpr hg
  have hu : (2*(r:ℝ)+1-g)^2 ≤ (2*log (scale t k))^2 := by
    apply sq_le_sq'
    · linarith only [hk,hg',Nat.cast_nonneg (α:=ℝ) r]
    linarith only [hk,hr',hg']
  have hw := mul_le_mul_of_nonneg_left hL (sq_nonneg (log (scale t k)))
  unfold allowance
  linarith only [hu,hw,Nat.cast_nonneg (α:=ℝ) g]

lemma slack_safe (hs : slack D (b+3) t X g r)
    (ha : allowance g r ≤ (log t)^3) (hw : (X.card:ℝ) ≤ (log t)^b) (hi : i∈X) :
    i ∉ D t := by
  intro hh
  have hp : (log t)^(b+3) ≤ load D (b+3) t X 1 := by
    have he : (log t)^(b+3) = potential D (b+3) t i 1 := by
      simp [potential,charge,hh]
    rw [he]
    exact single_le_sum (f:=fun j => potential D (b+3) t j 1)
      (fun _ _ => potential_nonneg ..) hi
  have hle := mul_le_mul hw ha (slack_pos hs).le (pow_nonneg (log_natCast_nonneg t) b)
  rw [← pow_add] at hle
  exact (hs 1).not_ge (hle.trans hp)

theorem guide_clear (hl : 4 ≤ log t) (hi : i∈block t)
    (hv : i∉fence D (b+3) t) (he : binary E) (hm : allowed M b t)
    (hs : follows M (guide D M E (b+3) t i) σ) :
    Shadow.clear D t i σ := by
  intro k
  have hr := hit_range M E σ k
  rw [state_hits hs] at hr
  exact slack_safe (state_slack hi hv he M k)
    (allowance_upper hl hr.1 hr.2) (by rw [state_card];exact hm k)
    (state_contains hs k)

#print axioms allowance_upper
#print axioms guide_clear
end
end Barycenter.Alignment
namespace Barycenter.Alignment
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}


def aligned (b c d t i : ℕ) :=
  ∀ M : Mask, allowed M b t → ∀ E : Bits, binary E →
  ∃ x : Bits, binary x ∧ ∀ σ : Bits, follows M x σ →
    accurate M E σ ∧ ∀ τ : Bits, binary τ → changes t c d σ τ →
    ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log t)^c →
      secure c t j τ ∧ strongZone c t j τ

theorem aligned_of (ht : 1 ≤ t) (hl : 4 ≤ log t) (hr : ∀ s≥t, ready s)
    (hi : i∈block t) (hv : i∉avoid (b+3) c d t) : aligned b c d t i := by
  let D := layers c guarded (d+2)
  have hv' : i∉D t := light_safe (light_start hi hv)
    (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ (by linarith only [hl]))
    (mem_singleton_self _)
  intro M hm E he
  refine ⟨guide D M E (b+3) t i,guide_binary he D M (b+3) t i,?_⟩
  intro σ hσ
  refine ⟨guide_accuracy hi hv he hσ,?_⟩
  intro τ hτ hd j hj
  have h₁ : Shadow.clear D t i σ := guide_clear hl hi hv he hm hσ
  have h₂ : Shadow.clear (layers c guarded (d+1)) t j σ := relocate ht hl hj h₁
  have h₃ := patches_safe ht hl (fun k => (hσ k).1) hd h₂
  obtain ⟨h₄,_⟩ := quiet ht hl hi (skip_extra (d:=d+1) hv') hj
  have hz := zone_of ht hl h₄ hτ h₃
  have hh := zone_healthy hr hτ hz
  exact ⟨⟨hz,hh,fun _ hp => walk_track hh hp⟩,region hr hz⟩

theorem all_targets (a b c d : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((avoid (b+3) c d t).card:ℝ)*(log t)^a ≤ t ∧
      ∀ i∈block t, i∉avoid (b+3) c d t → aligned b c d t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp prepared
  filter_upwards [avoid_small (b+3) c d a,eventually_ge_atTop (N+1),log_event 4]
    with t he ht hl
  rw [pow_one] at he
  exact ⟨he,fun _ hi hv => aligned_of (by omega) hl (fun s hs => hN s (by omega)) hi hv⟩

theorem every_even_near (a b c d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧ aligned b c d (n/8) i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sparse_near (avoid_small (b+3) c d) a).and (all_targets a b c d))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n ht he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ block (n/8) := mem_Ico.mpr ⟨by omega,by omega⟩
  have hn := hN (n/8) (by omega)
  obtain ⟨j,hj,hv,hd⟩ := hn.1 _ hi
  rw [show 2*(n/2) = n by omega] at hd
  exact ⟨j,hj,hd,hn.2.2 j hj hv⟩

#print axioms aligned_of
#print axioms all_targets
#print axioms every_even_near
end
end Barycenter.Alignment

-- alignPrefix
namespace Barycenter.Alignment
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}

variable {h : ℕ}

def first (h : ℕ) : Mask := fun k => decide (k<h)

theorem nonanticipating {F : Bits} (D : SetN) (M : Mask) (b t i : ℕ)
    (he : ∀ j≤k, E j = F j) : guide D M E b t i k = guide D M F b t i k := by
  have hs (u : ℕ) (hu : u≤k) : state D M E b t i u = state D M F b t i u := by
    induction u with
    | zero => rfl
    | succ u ih => rw [state,state,ih (by omega),he u (by omega)]
  unfold guide
  rw [hs k le_rfl,he k le_rfl]

#print axioms nonanticipating

lemma first_width (h k : ℕ) : width (first h) k = 2^(min h k) := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    by_cases hk : k<h
    · simp only [width,first,decide_eq_true_eq,hk,ite_true]
      rw [ih,show min h k = k by omega,show min h (k+1)=k+1 by omega,pow_succ']
    simp only [width,first,decide_eq_true_eq,hk,ite_false]
    rw [ih,show min h k = h by omega,show min h (k+1)=h by omega]

lemma first_allowed (ht : 1 ≤ t) (hh : (2:ℝ)^h ≤ (log t)^b) :
    allowed (first h) b t := by
  intro k
  rw [first_width,Nat.cast_pow,Nat.cast_ofNat]
  have hg := growing_log (k:=k) (m:=0) ht (Nat.zero_le _)
  rw [scale,pow_zero,one_mul] at hg
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (min_le_left h k)).trans
    (hh.trans (pow_le_pow_left₀ (log_natCast_nonneg _) hg b))

lemma unmasked (h k : ℕ) : openSteps (first h) k = k-h := by
  have he : ((range k).filter fun u => first h u=false) = Ico h k := by
    ext u
    simp only [mem_filter,first,mem_range,decide_eq_false_iff_not,mem_Ico]
    omega
  rw [open_card,he,Nat.card_Ico]

lemma suffix_hits (h k : ℕ) (E σ : Bits) :
    hits (first h) E σ k = ((Ico h k).filter fun u => σ u=E u).card := by
  rw [hit_card]
  congr 1
  ext u
  simp only [mem_filter,first,mem_range,decide_eq_false_iff_not,mem_Ico,not_lt]
  tauto

def shadows (h : ℕ) (E σ : Bits) :=
  (∀ k<h, σ k = E k) ∧
    ∀ k, ((k-h:ℕ):ℝ) + Real.sqrt ((k-h:ℕ):ℝ) <
      2*((((Ico h k).filter fun u => σ u=E u).card):ℝ)+1

theorem exact_prefix (ht : 1 ≤ t) (ha : aligned b c d t i)
    (hh : (2:ℝ)^h ≤ (log t)^b) (he : binary E) :
    ∃ σ : Bits, binary σ ∧ shadows h E σ ∧
      ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log t)^c →
        secure c t j σ ∧ strongZone c t j σ := by
  obtain ⟨x,hx,hdata⟩ := ha _ (first_allowed ht hh) E he
  let σ := overwrite (first h) x E
  have hs := overwrite_ok hx he (first h)
  obtain ⟨h₁,h₂⟩ := hdata _ hs
  have hv : binary σ := fun k => (hs k).1
  refine ⟨σ,hv,⟨?_,?_⟩,h₂ σ hv (changes.same d σ)⟩
  · intro k hk
    simp only [σ,overwrite,first,decide_eq_true_eq,hk,ite_true]
  intro k
  simpa only [unmasked,suffix_hits] using h₁ k

theorem shadow_near (a b c : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧
        ∀ h, (2:ℝ)^h ≤ (log ((n/8:ℕ):ℝ))^b → ∀ E : Bits, binary E →
          ∃ σ : Bits, binary σ ∧ shadows h E σ ∧
            ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log ((n/8:ℕ):ℝ))^c →
              secure c (n/8) j σ ∧ strongZone c (n/8) j σ := by
  filter_upwards [every_even_near a b c 0,eventually_ge_atTop 8] with n hn ht he
  obtain ⟨i,hi,hd,ha⟩ := hn he
  exact ⟨i,hi,hd,fun _ hh _ hv => exact_prefix (by omega) ha hh hv⟩

#print axioms first_allowed
#print axioms exact_prefix
#print axioms shadow_near
end
end Barycenter.Alignment
