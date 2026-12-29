-- Binary paths with simultaneously programmable positions and unconditional local recovery.
-- Partial result for L-goldbach-gn11-central-barycenter. See SHADOW.md.
-- Depends on the companion P2Rows and its recursively checked prerequisites.
import P2Rows

-- shadowT
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


def labels (t i : ℕ) := rowGood 8 t (2*i)
def bad (t : ℕ) := (range (5*t)).filter fun i => 2*i ∈ blockedRows excluded 8 t
def block (t : ℕ) := Ico (4*t) (5*t)

def pool (t i e y : ℕ) :=
  tickets t (2*(2*i)+2*e) y ∩ labels (2*t) (2*i+e)
def count (t i e y : ℕ) :=
  (t:ℝ) < 4000000000000*((pool t i e y).card:ℝ)*(log t)^4

def success (t i p e : ℕ) :=
  (∀ j : ℕ, j ≤ 6 →
     ((2*(2*i)+2*e)%3=0 ∨ (2*(2*i)+2*e)%3=(4*p+2*e+2*j-6)%3) →
      count t i e (4*p+2*e+2*j-6)) ∧
  (∃ y : ℕ, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*(2*i)+2*e)%3=y%3 ∧
      count t i e y)

lemma bad_sparse : Sparse 1 bad := by
  intro A
  filter_upwards [sparse_rows sparse_excluded 8 A] with t ht
  have hc : (bad t).card ≤ (blockedRows excluded 8 t).card := by
    apply card_le_card_of_injOn (fun i => 2*i) (fun _ hi => (mem_filter.mp hi).2)
    intro x _ y _ h
    dsimp only at h;omega
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (pow_nonneg (log_natCast_nonneg t) _)).trans ht

lemma next_row (h : i ∈ block t) (he : e ≤ 1) : 2*i+e ∈ block (2*t) := by
  simp only [block,mem_Ico] at *
  omega

lemma not_blocked (hi : i ∈ block t) (hb : i ∉ bad t) :
    2*i ∉ blockedRows excluded 8 t :=
  fun h => hb (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hi).2,h⟩)

lemma pool_mass (ht : 80000000000000 ≤ log t) (hi : i ∈ block t)
    (he : e ≤ 1)
    (hu : ample (parents (2*(2*i+e))) (labels (2*t) (2*i+e)) (2*t) 2 5)
    {y : ℕ}
    (hc : (t:ℝ) < 2000000000000*((tickets t (2*(2*i)+2*e) y).card:ℝ)*(log t)^4) :
    count t i e y := by
  let U := tickets t (2*(2*i)+2*e) y
  let V := labels (2*t) (2*i+e)
  let S := parents (2*(2*i+e))
  have hx : U ⊆ S := by
    intro q hq
    obtain ⟨_,_,hp,_,_,_,hm,_⟩ := mem_filter.mp hq
    apply parent_mem.mpr
    rw [show 2*(2*i+e)=2*(2*i)+2*e by omega]
    exact ⟨hp,hm⟩
  have hm : U \ V ⊆ S \ V := sdiff_subset_sdiff hx (Subset.refl _)
  have hs : S.card ≤ 20*t := by
    have hh : S.card ≤ 2*(2*i+e) := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have := mem_Ico.mp hi
    omega
  have ht' : 0<t := by
    by_contra! h
    have hz : t=0 := by omega
    rw [hz,Nat.cast_zero,Real.log_zero] at ht
    norm_num at ht
  have hl : log t ≤ log ((2*t:ℕ):ℝ) := log_le_log (by positivity)
    (by exact_mod_cast (show t ≤ 2*t by omega))
  have hd : ((U \ V).card:ℝ)*(log t)^5 ≤ 20*t :=
    (mul_le_mul (Nat.cast_le.mpr (card_le_card hm))
      (pow_le_pow_left₀ (log_natCast_nonneg _) hl 5) (by positivity) (by positivity)).trans
      (hu.2.1.trans (by exact_mod_cast hs))
  have ha : ((U \ V).card:ℝ) + (U ∩ V).card = U.card := by
    exact_mod_cast card_sdiff_add_card_inter U V
  change (t:ℝ) < 2000000000000*(U.card:ℝ)*(log t)^4 at hc
  change (t:ℝ) < 4000000000000*((U ∩ V).card:ℝ)*(log t)^4
  have hr := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ ((U \ V).card:ℝ)*(log t)^4 by positivity)
  linarith only [hd,hc,hr,congrArg (fun z : ℝ => z*(log t)^4) ha]

#print axioms pool_mass
end
end Barycenter.Shadow

-- shadowStep
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


def ready (t : ℕ) :=
  ∀ i∈block t, i∉bad t →
    262144 ≤ 2*i ∧ (labels t i).Nonempty ∧
    ample (parents (2*i)) (labels t i) t 2 5 ∧
    ∀ p∈labels t i, ∀ e : ℕ, e≤1 → 2*i+e ∉ bad (2*t) → success t i p e

theorem prepared : ∀ᶠ t : ℕ in atTop, ready t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (dense_core 5 0)
  filter_upwards [log_event 80000000000000,eventually_ge_atTop (N+32768)]
    with t hl ht i hi hb
  have hh := mem_Ico.mp hi
  obtain ⟨ha,h⟩ := (hN t (by omega)).2.2.1 (2*i) (by omega) (by omega)
    (even_two_mul _) (not_blocked hi hb)
  have hne : (labels t i).Nonempty := by
    by_contra hn
    have hs : (t:ℝ) ≤ 32*((labels t i).card:ℝ)*(log t)^2 := ha.2.2
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hs
    exact (not_lt_of_ge hs) (by exact_mod_cast (show 0<t by omega))
  refine ⟨by omega,hne,ha,fun p hp e he hu => ?_⟩
  have hi' := next_row hi he
  have hv := mem_Ico.mp hi'
  have h₁ := ((hN (2*t) (by omega)).2.2.1 (2*(2*i+e)) (by omega) (by omega)
      (even_two_mul _) (not_blocked hi' hu)).1
  have h₂ := (h p hp).1.2.2.2.2.2.2.2.1
  refine ⟨fun j hj h₃ => pool_mass hl hi he h₁ (h₂.1 e j he hj h₃),?_⟩
  obtain ⟨y,hy,hm,hc⟩ := h₂.2 e he
  exact ⟨y,hy,hm,pool_mass hl hi he h₁ hc⟩

def move (t i p e : ℕ) (q : ℕ) : Prop :=
  q ∈ labels (2*t) (2*i+e) ∧
  ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*(2*i)+2*e)%3=y%3 ∧
       q ∈ tickets t (2*(2*i)+2*e) y

def policy (t i p e : ℕ) : ℕ :=
  if h : ∃ q, move t i p e q then Classical.choose h else 0

lemma chosen (h : success t i p e) : move t i p e (policy t i p e) := by
  obtain ⟨y,hy,h₁,h₂⟩ := h.2
  have hne : (pool t i e y).Nonempty := by
    by_contra hn
    unfold count at h₂
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,zero_mul] at h₂
    exact h₂.not_ge (Nat.cast_nonneg _)
  obtain ⟨q,hq⟩ := hne
  obtain ⟨hq,hp⟩ := mem_inter.mp hq
  have hex : ∃ q, move t i p e q := ⟨q,hp,y,hy,h₁,hq⟩
  rw [policy,dite_eq_left hex]
  exact Classical.choose_spec hex

#print axioms prepared
#print axioms chosen
end
end Barycenter.Shadow

-- shadowPotential
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


-- Block split and dyadic telescope adapted from the local FlowTypes and DyadicLoss modules.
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


def charge (D : SetN) (b t i : ℕ) : ℝ :=
  if i ∈ D t then (log t)^b else 0

def potential (D : SetN) (b t i : ℕ) : ℕ → ℝ
  | 0 => 0
  | d+1 => charge D b t i +
    (potential D b (2*t) (2*i) d + potential D b (2*t) (2*i+1) d)/2

def load (D : SetN) (b t : ℕ) (X : Finset ℕ) (d : ℕ) :=
  ∑ i∈X,potential D b t i d

lemma potential_mono (D : SetN) (b t i : ℕ) : Monotone (potential D b t i) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing t i with
  | zero =>
    simp only [potential,charge,add_zero,zero_div]
    split <;> positivity
  | succ d ih =>
    rw [potential,potential]
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (add_le_add (ih _ _) (ih _ _)) (by norm_num))

lemma potential_nonneg (D : SetN) (b t i d : ℕ) : 0 ≤ potential D b t i d :=
  (potential_mono D b t i (Nat.zero_le d) : potential D b t i 0 ≤ _)

lemma load_mono (D : SetN) (b t : ℕ) (X : Finset ℕ) :
    Monotone (load D b t X) :=
  fun _ _ h => sum_le_sum fun i _ => potential_mono D b t i h

lemma load_step (D : SetN) (b t d : ℕ) :
    load D b t (block t) (d+1) ≤ ((D t).card:ℝ)*(log t)^b +
      load D b (2*t) (block (2*t)) d / 2 := by
  unfold load
  simp only [potential]
  rw [sum_add_distrib,←sum_div,
    block_sum t (fun j => potential D b (2*t) j d)]
  refine add_le_add ?_ le_rfl
  unfold charge
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card fun _ hi => (mem_filter.mp hi).2)) (by positivity)

lemma load_bound (h : Sparse 1 D) (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ d : ℕ, load D b t (block t) d ≤ (t:ℝ)/(log t)^(a+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((h (b+(a+1+2))).and ((log_event 4).and (eventually_ge_atTop (1:ℕ))))
  refine eventually_atTop.mpr ⟨N,fun t ht d => ?_⟩
  induction d generalizing t with
  | zero => simp only [load,potential,sum_const_zero];positivity
  | succ d ih =>
    obtain ⟨hc,hl,hp⟩ := hN t ht
    rw [pow_add,pow_one,←mul_assoc] at hc
    have hs : 0 < log t := by linarith only [hl]
    refine (load_step D b t d).trans (le_trans ?_ (dyadic_budget hp hl))
    exact add_le_add ((le_div_iff₀ (by positivity)).mpr hc)
      (div_le_div_of_nonneg_right (ih (2*t) (by omega)) (by norm_num))

#print axioms load_bound
end
end Barycenter.Shadow

-- shadowFence
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


def fence (D : SetN) (b t : ℕ) :=
  (block t).filter fun i => ∃ d : ℕ, 1 < 2*potential D b t i d

lemma fence_count (D : SetN) (b t : ℕ) :
    ∃ d : ℕ, ((fence D b t).card:ℝ) ≤ 2*load D b t (block t) d := by
  have hu : ∀ i∈fence D b t, ∀ᶠ d : ℕ in atTop, 1 < 2*potential D b t i d := by
    intro i hi
    obtain ⟨d,hd⟩ := (mem_filter.mp hi).2
    exact eventually_atTop.mpr ⟨d,fun m hm => hd.trans_le <|
      mul_le_mul_of_nonneg_left (potential_mono D b t i hm) (by norm_num)⟩
  obtain ⟨d,hd⟩ := (eventually_all_finset (fence D b t) |>.mpr hu).exists
  have hc := sum_le_sum fun i hi => (hd i hi).le
  rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at hc
  exact ⟨d,hc.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => potential_nonneg ..))
    (by norm_num))⟩

theorem sparse_fence (h : Sparse 1 D) (b : ℕ) : Sparse 1 (fence D b) := by
  intro a
  filter_upwards [load_bound h a b, log_event 2] with t ht hl
  have hp : 0 < log t := by linarith only [hl]
  obtain ⟨d,hd⟩ := fence_count D b t
  have hh := (le_div_iff₀ (by positivity)).mp (ht d)
  rw [pow_succ] at hh
  rw [pow_one]
  linarith only [hh,mul_le_mul_of_nonneg_right hd (show 0 ≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_left hl
      (show 0 ≤ ((fence D b t).card:ℝ)*(log t)^a by positivity)]

def light (D : SetN) (b t : ℕ) (X : Finset ℕ) :=
  ∀ d : ℕ, 2*load D b t X d ≤ X.card

lemma light_start (hi : i∈block t) (hv : i ∉ fence D b t) : light D b t {i} := by
  intro d
  rw [load,sum_singleton,card_singleton,Nat.cast_one]
  exact le_of_not_gt fun h => hv (mem_filter.mpr ⟨hi,d,h⟩)

lemma light_safe (h : light D b t X) (hB : (X.card:ℝ) ≤ (log t)^b) (hi : i∈X) :
    i ∉ D t := by
  intro hm
  have hs : (log t)^b ≤ load D b t X 1 := by
    have ht : (log t)^b = potential D b t i 1 := by
      simp [potential,charge,hm]
    rw [ht]
    exact single_le_sum (f:=fun j => potential D b t j 1) (fun _ _ => potential_nonneg ..) hi
  have hp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr (show X.Nonempty from ⟨i,hi⟩)
  linarith only [h 1,hp,hB,hs]

#print axioms sparse_fence
#print axioms light_safe
end
end Barycenter.Shadow

-- shadowFork
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


def fork (X : Finset ℕ) (e : ℕ) := X.image fun i => 2*i+e
def both (X : Finset ℕ) := fork X 0 ∪ fork X 1

lemma fork_inj (e : ℕ) : Function.Injective (fun i : ℕ => 2*i+e) := by
  intro x y h
  dsimp only at h
  omega

lemma fork_count (X : Finset ℕ) (e : ℕ) : (fork X e).card = X.card :=
  card_image_of_injective X (fork_inj e)

lemma disjoint_forks (X : Finset ℕ) : Disjoint (fork X 0) (fork X 1) := by
  refine disjoint_left.mpr fun _ h₁ h₂ => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
  obtain ⟨j,_,h⟩ := mem_image.mp h₂
  omega

lemma both_count (X : Finset ℕ) : (both X).card = 2*X.card := by
  rw [both,card_union_of_disjoint (disjoint_forks X),fork_count,fork_count,two_mul]

lemma sum_both (X : Finset ℕ) (f : ℕ → ℝ) :
    ∑ i∈both X,f i = ∑ i∈X,(f (2*i)+f (2*i+1)) := by
  rw [both,sum_union (disjoint_forks X),fork,fork,sum_image (fork_inj 0).injOn,
    sum_image (fork_inj 1).injOn,sum_add_distrib]
  simp

lemma two_loads (D : SetN) (b t d : ℕ) (X : Finset ℕ) :
    load D b (2*t) (fork X 0) d + load D b (2*t) (fork X 1) d =
      load D b (2*t) (both X) d :=
  (sum_union (disjoint_forks X)).symm

lemma submean (h : light D b t X) (d : ℕ) :
    load D b (2*t) (both X) d ≤ X.card := by
  have hh := h (d+1)
  unfold load at hh ⊢
  rw [sum_both]
  simp only [potential] at hh
  rw [sum_add_distrib,← sum_div] at hh
  have hc : 0 ≤ ∑ i∈X, charge D b t i := by
    apply sum_nonneg
    intro i _
    unfold charge; split <;> positivity
  linarith only [hh,hc]

lemma light_both (h : light D b t X) : light D b (2*t) (both X) := by
  intro d
  rw [both_count,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (submean h d) (by norm_num)

lemma light_choice (h : light D b t X) :
    light D b (2*t) (fork X 0) ∨ light D b (2*t) (fork X 1) := by
  by_contra hn
  unfold light at hn
  push Not at hn
  obtain ⟨⟨d,hd⟩,⟨k,hk⟩⟩ := hn
  rw [fork_count] at hd hk
  have hh := submean h (max d k)
  rw [←two_loads] at hh
  linarith only [hh,hd,hk,load_mono D b (2*t) (fork X 0) (le_max_left d k),
    load_mono D b (2*t) (fork X 1) (le_max_right d k)]

def pick (D : SetN) (b t : ℕ) (X : Finset ℕ) :=
  if light D b (2*t) (fork X 0) then (0:ℕ) else 1

lemma pick_ok (D : SetN) (b t : ℕ) (X : Finset ℕ) : pick D b t X ≤ 1 := by
  unfold pick; split <;> omega

lemma light_pick (h : light D b t X) : light D b (2*t) (fork X (pick D b t X)) := by
  unfold pick
  split
  next he => exact he
  next he => exact (light_choice h).resolve_left he

#print axioms light_both
#print axioms light_pick
end
end Barycenter.Shadow

-- shadowRoute
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


abbrev Mask := ℕ → Bool
abbrev Bits := ℕ → ℕ

def scale (t k : ℕ) := 2^k*t
lemma scale_succ (t k : ℕ) : scale t (k+1) = 2*scale t k := by
  rw [scale,scale,pow_succ']
  ring

def width (M : Mask) : ℕ → ℕ
  | 0 => 1
  | k+1 => if M k then 2*width M k else width M k

def allowed (M : Mask) (b t : ℕ) := ∀ k, (width M k:ℝ) ≤ (log (scale t k))^b
def follows (M : Mask) (base σ : Bits) := ∀ k, σ k ≤ 1 ∧ (M k = false → σ k = base k)

def nodes (D : SetN) (M : Mask) (b t i : ℕ) : ℕ → Finset ℕ
  | 0 => {i}
  | k+1 =>
    let X := nodes D M b t i k
    if M k then both X else fork X (pick D b (scale t k) X)

def base (D : SetN) (M : Mask) (b t i k : ℕ) :=
  pick D b (scale t k) (nodes D M b t i k)

def branch (i : ℕ) (σ : Bits) : ℕ → ℕ
  | 0 => i
  | k+1 => 2*branch i σ k + σ k

variable {M : Mask} {σ : Bits}

lemma nodes_count (D : SetN) (M : Mask) (b t i k : ℕ) :
    (nodes D M b t i k).card = width M k := by
  induction k with
  | zero => simp [nodes,width]
  | succ k ih =>
    rw [nodes,width]
    split <;> simp only [both_count,fork_count,ih]

lemma nodes_light (hi : i∈block t) (hv : i∉fence D b t) (M : Mask) (k : ℕ) :
    light D b (scale t k) (nodes D M b t i k) := by
  induction k with
  | zero => simpa only [nodes,scale,pow_zero,one_mul] using light_start hi hv
  | succ k ih =>
    rw [scale_succ,nodes]
    split
    · exact light_both ih
    exact light_pick ih

lemma in_nodes (hs : follows M (base D M b t i) σ) (k : ℕ) :
    branch i σ k ∈ nodes D M b t i k := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih =>
    rw [branch,nodes]
    split
    · have he := (hs k).1
      rcases (show σ k = 0 ∨ σ k = 1 by omega) with hh|hh
      · rw [hh]
        exact mem_union_left _ (mem_image.mpr ⟨_,ih,rfl⟩)
      rw [hh]
      exact mem_union_right _ (mem_image.mpr ⟨_,ih,rfl⟩)
    next hh =>
      have ha := (hs k).2 (by simpa using hh)
      rw [ha]
      exact mem_image.mpr ⟨_,ih,rfl⟩

lemma on_block (hi : i∈block t) (hv : follows M (base D M b t i) σ) (k : ℕ) :
    branch i σ k ∈ block (scale t k) := by
  induction k with
  | zero => simpa only [branch,scale,pow_zero,one_mul] using hi
  | succ k ih =>
    rw [branch,scale_succ]
    exact next_row ih (hv k).1

theorem all_changes (hi : i∈block t) (hv : i∉fence D b t)
    (h : allowed M b t) (hs : follows M (base D M b t i) σ) (k : ℕ) :
    branch i σ k ∈ block (scale t k) ∧ branch i σ k ∉ D (scale t k) :=
  ⟨on_block hi hs k,light_safe (nodes_light hi hv M k)
    (by rw [nodes_count];exact h k) (in_nodes hs k)⟩

#print axioms nodes_light
#print axioms all_changes
end
end Barycenter.Shadow

-- shadowMask
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


def spaced (M : Mask) :=
  ∀ k j, k<j → M k=true → M j=true → 2*(k+1) ≤ j+1

def powers : Mask := fun k => decide (∃ r : ℕ, k+1=2^r)

lemma powers_at (k : ℕ) : powers k = true ↔ ∃ r : ℕ, k+1=2^r :=
  decide_eq_true_iff

lemma powers_spaced : spaced powers := by
  intro k j h h₁ h₂
  obtain ⟨x,hx⟩ := (powers_at k).mp h₁
  obtain ⟨y,hy⟩ := (powers_at j).mp h₂
  have he : x<y := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) hh
    omega
  rw [hx,hy,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) he

lemma before_slot {M : Mask} (hm : spaced M) (k : ℕ) :
    ∀ j, k≤j → M j=true → width M k ≤ j+1 := by
  induction k with
  | zero => intro j _ _;rw [width];omega
  | succ k ih =>
    intro j hj hh
    rw [width]
    split
    next hk =>
      have h₀ := ih k le_rfl hk
      have h₁ := hm k j hj hk hh
      omega
    exact ih j (by omega) hh

lemma spaced_bound {M : Mask} (hm : spaced M) (k : ℕ) :
    width M k ≤ 2*(k+1) := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    rw [width]
    split
    next hk =>
      have := before_slot hm k k le_rfl hk
      omega
    omega

lemma scale_log (ht : 4 ≤ log t) (k : ℕ) : 4+(k:ℝ)/2 ≤ log (scale t k) := by
  have hp : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,Nat.cast_zero,log_zero] at ht
    norm_num at ht
  unfold scale
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow]
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith only [ht,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k)]

lemma spaced_allowed {M : Mask} (hm : spaced M) (ht : 4 ≤ log t) :
    allowed M 2 t := by
  intro k
  have hp : (width M k:ℝ) ≤ 2*((k:ℝ)+1) := by exact_mod_cast spaced_bound hm k
  exact hp.trans <| (show 2*((k:ℝ)+1) ≤ (4+(k:ℝ)/2)^2 by
    nlinarith [sq_nonneg (k:ℝ)]).trans
    (pow_le_pow_left₀ (by positivity) (scale_log ht k) 2)

lemma polynomial_allowed {M : Mask} (ht : 4 ≤ log t)
    (hm : ∀ k, width M k ≤ (k+1)^b) : allowed M (2*b) t := by
  intro k
  have hp : (width M k:ℝ) ≤ ((k:ℝ)+1)^b := by exact_mod_cast hm k
  rw [pow_mul]
  exact hp.trans <| pow_le_pow_left₀ (by positivity)
    ((show ((k:ℝ)+1) ≤ (4+(k:ℝ)/2)^2 by nlinarith [sq_nonneg (k:ℝ)]).trans
      (pow_le_pow_left₀ (by positivity) (scale_log ht k) 2)) b

#print axioms powers_spaced
#print axioms spaced_allowed
#print axioms polynomial_allowed
end
end Barycenter.Shadow

-- shadowEngine
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


variable {M : Mask} {σ : Bits}

/-- Every surviving label works at every layer, with many successors in each allowed cell. -/
def healthy (t i : ℕ) (σ : Bits) : Prop :=
  ∀ k,
    let s := scale t k
    let j := branch i σ k
    let e := σ k
    σ k ≤ 1 ∧ j∈block s ∧ 262144 ≤ 2*j ∧
    (labels s j).Nonempty ∧ ample (parents (2*j)) (labels s j) s 2 5 ∧
    ∀ p∈labels s j, success s j p e

def walk (t i p : ℕ) (σ : Bits) : ℕ → ℕ
  | 0 => p
  | k+1 => policy (scale t k) (branch i σ k) (walk t i p σ k) (σ k)

def track (t i p : ℕ) (σ : Bits) : Prop :=
  ∀ k,
    let s := scale t k
    let n := 2*branch i σ k
    let m := 2*branch i σ (k+1)
    let x := walk t i p σ k
    let q := walk t i p σ (k+1)
    8*s ≤ n ∧ n < 10*s ∧ 262144 ≤ n ∧ Even n ∧
    m = 2*n+2*σ k ∧ σ k ≤ 1 ∧ Pair n x ∧ Mid n x ∧ Pair m q ∧ Mid m q ∧
      ∃ r : ℕ, r < m ∧ r.Prime ∧ q ≠ r ∧
        Nat.dist (q+r) (4*x+2*σ k) ≤ 2 ∧ Chen.Strict2 s (m-r)

lemma walk_labels (h : healthy t i σ) (hp : p∈labels t i) (k : ℕ) :
    walk t i p σ k ∈ labels (scale t k) (branch i σ k) := by
  induction k with
  | zero => simpa only [walk,branch,scale,pow_zero,one_mul] using hp
  | succ k ih =>
    rw [walk,branch,scale_succ]
    exact (chosen ((h k).2.2.2.2.2 _ ih)).1

lemma walk_track (h : healthy t i σ) (hp : p∈labels t i) : track t i p σ := by
  intro k
  dsimp only
  have ih := walk_labels h hp k
  obtain ⟨he,hi,ht,_,_,hh⟩ := h k
  have hl := mem_Ico.mp hi
  obtain ⟨hx,hx'⟩ := parent_mem.mp ((mem_filter.mp ih).1)
  obtain ⟨_,y,hy,_,hr⟩ := chosen (hh _ ih)
  obtain ⟨_,r,hq₁,hr₁,hr₂,hd,hq₂,h₀,h₁⟩ := mem_filter.mp hr
  have hm : 2*branch i σ (k+1) = 2*(2*branch i σ k)+2*σ k := by rw [branch];omega
  rw [hm,walk]
  exact ⟨by omega,by omega,ht,even_two_mul _,rfl,he,hx,hx',hq₁,hq₂,r,hr₁,hr₂,hd,
    by rwa [h₀],h₁⟩

lemma safe_path (hr : ∀ s≥t, ready s) (hi : i∈block t) (hv : i∉fence bad b t)
    (h : allowed M b t) (hs : follows M (base bad M b t i) σ) :
    healthy t i σ := by
  intro k
  dsimp only
  obtain ⟨h₁,h₂⟩ := all_changes hi hv h hs k
  have h₃ := (all_changes hi hv h hs (k+1)).2
  rw [branch,scale_succ] at h₃
  have hl : t ≤ scale t k := Nat.le_mul_of_pos_left t (by positivity)
  obtain ⟨h₄,h₅,h₆,h₇⟩ := hr _ hl _ h₁ h₂
  exact ⟨(hs k).1,h₁,h₄,h₅,h₆,fun p hp => h₇ p hp _ (hs k).1 h₃⟩

def resilient (b t i : ℕ) :=
  (labels t i).Nonempty ∧ ample (parents (2*i)) (labels t i) t 2 5 ∧
  ∀ M : Mask, allowed M b t →
    ∃ x : Bits, (∀ k, x k ≤ 1) ∧
      ∀ σ : Bits, follows M x σ →
        healthy t i σ ∧ ∀ p∈labels t i, track t i p σ

lemma from_fence (hr : ∀ s≥t, ready s) (hl : 1 ≤ log t)
    (hi : i∈block t) (hv : i∉fence bad b t) : resilient b t i := by
  have hb : i∉bad t := light_safe (light_start hi hv)
    (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ hl) (mem_singleton_self i)
  obtain ⟨_,he,ha,_⟩ := hr t le_rfl i hi hb
  refine ⟨he,ha,fun M hm => ⟨base bad M b t i,fun _ => pick_ok ..,fun σ hs => ?_⟩⟩
  have h := safe_path hr hi hv hm hs
  exact ⟨h,fun _ hp => walk_track h hp⟩

#print axioms walk_track
#print axioms from_fence
end
end Barycenter.Shadow

-- shadowNear
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


lemma nearby {E : Finset ℕ} (hi : i∈block t) (he : E.card < t) :
    ∃ j ∈ block t, j ∉ E ∧ Nat.dist i j ≤ E.card := by
  let W := Icc (max (4*t) (i-E.card)) (min (5*t-1) (i+E.card))
  have h := mem_Ico.mp hi
  have hs : E.card < W.card := by
    unfold W
    rw [Nat.card_Icc]
    omega
  have hx : ¬ W ⊆ E := fun hb => hs.not_ge (card_le_card hb)
  obtain ⟨j,hj,hh⟩ := not_subset.mp hx
  have hl := mem_Icc.mp hj
  exact ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,hh,by unfold Nat.dist;omega⟩

lemma sparse_near (h : Sparse 1 D) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ i∈block t,
      ∃ j∈block t, j∉D t ∧ (Nat.dist (2*i) (2*j):ℝ)*(log ((2*i:ℕ):ℝ))^a ≤ (2*i:ℕ) := by
  filter_upwards [h (a+1),h 1,eventually_ge_atTop (16:ℕ),log_event 2,log_event (2^a)]
    with t ht h₁ hu hl hc i hi
  rw [pow_one,pow_one] at h₁
  have hi' := mem_Ico.mp hi
  have he : (D t).card < t := by
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
    exact_mod_cast (show ((D t).card:ℝ) < t by
      linarith only [ht',h₁,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (D t).card)])
  obtain ⟨j,hj,hh,hv⟩ := nearby hi he
  have hv' : (Nat.dist (2*i) (2*j):ℝ) ≤ 2*(D t).card := by
    exact_mod_cast (show Nat.dist (2*i) (2*j) ≤ 2*(D t).card by unfold Nat.dist at *;omega)
  have hi₂ : 0 < i := by omega
  have hl' : log ((2*i:ℕ):ℝ) ≤ 2 * log t := by
    have hh' : ((2*i:ℕ):ℝ) ≤ (t:ℝ)^2 := by
      exact_mod_cast (show 2*i ≤ t^2 by nlinarith [hi'.2])
    have h' := log_le_log (by positivity) hh'
    rwa [Real.log_pow,Nat.cast_ofNat] at h'
  refine ⟨j,hj,hh,(mul_le_mul hv' (pow_le_pow_left₀ (log_natCast_nonneg _) hl' a)
    (by positivity) (by positivity)).trans ?_⟩
  have hm : 2*(t:ℝ) ≤ (2*i:ℕ) := by exact_mod_cast (show 2*t ≤ 2*i by omega)
  rw [pow_succ,pow_one] at ht
  rw [mul_pow]
  linarith only [hm,ht,mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (D t).card*(log t)^a by positivity)]

#print axioms sparse_near
end
end Barycenter.Shadow

-- shadowFinal
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


def overwrite (M : Mask) (x v : Bits) : Bits := fun k => if M k then v k else x k

lemma overwrite_ok {x v : Bits} (hx : ∀ k, x k ≤ 1) (hv : ∀ k, v k ≤ 1) (M : Mask) :
    follows M x (overwrite M x v) := by
  intro k
  constructor
  · unfold overwrite; split
    · exact hv k
    exact hx k
  intro hk
  simp [overwrite,hk]

lemma start_ready (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ i∈block t, i∉fence bad b t → resilient b t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp prepared
  filter_upwards [log_event 1,eventually_ge_atTop N] with t ht hl i hi hv
  exact from_fence (fun _ hs => hN _ (hl.trans hs)) ht hi hv

theorem forest (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((fence bad b t).card:ℝ)*(log t)^a ≤ t ∧
      ∀ i∈block t, i∉fence bad b t → resilient b t i := by
  filter_upwards [sparse_fence bad_sparse b a,start_ready b] with t he ht
  rw [pow_one] at he
  exact ⟨he,ht⟩

theorem near_every_even (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ j∈block (n/8), (Nat.dist n (2*j):ℝ)*(log n)^a ≤ n ∧
        resilient b (n/8) j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sparse_near (sparse_fence bad_sparse b) a).and (start_ready b))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n ht he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ block (n/8) := mem_Ico.mpr ⟨by omega, by omega⟩
  have hn := hN (n/8) (by omega)
  obtain ⟨j,hj,hv,hd⟩ := hn.1 _ hi
  rw [show 2*(n/2) = n by omega] at hd
  exact ⟨j,hj,hd,hn.2 j hj hv⟩

theorem programmed (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ j∈block (n/8), (Nat.dist n (2*j):ℝ)*(log n)^a ≤ n ∧
        (labels (n/8) j).Nonempty ∧ ample (parents (2*j)) (labels (n/8) j) (n/8) 2 5 ∧
        ∀ M : Mask, spaced M →
          ∃ x : Bits, (∀ k, x k ≤ 1) ∧
          ∀ v : Bits, (∀ k, v k ≤ 1) →
            healthy (n/8) j (overwrite M x v) ∧
            ∀ p∈labels (n/8) j, track (n/8) j p (overwrite M x v) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_event 4)
  filter_upwards [near_every_even a 2,eventually_ge_atTop (8*N)] with n hn ht he
  obtain ⟨j,hj,hd,he,ha,hv⟩ := hn he
  refine ⟨j,hj,hd,he,ha,fun M hm => ?_⟩
  obtain ⟨x,hx,hs⟩ := hv M (spaced_allowed hm (hN _ (by omega)))
  exact ⟨x,hx,fun v h => hs _ (overwrite_ok hx h M)⟩

#print axioms forest
#print axioms near_every_even
#print axioms programmed
end
end Barycenter.Shadow

-- shadowCone
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


def descendants (i k : ℕ) := Ico (2^k*i) (2^k*(i+1))

lemma desc_inside (hi : i ∈ block t) {j : ℕ} (hj : j ∈ descendants i k) :
    j ∈ block (scale t k) := by
  have h := mem_Ico.mp hi
  have h' := mem_Ico.mp hj
  have h₁ := Nat.mul_le_mul_left (2^k) h.1
  have h₂ := Nat.mul_le_mul_left (2^k) h.2
  unfold scale block
  rw [mem_Ico]
  rw [show 4*(2^k*t) = 2^k*(4*t) by ring,show 5*(2^k*t) = 2^k*(5*t) by ring]
  exact ⟨h₁.trans h'.1,h'.2.trans_le h₂⟩

lemma desc_close {E : Finset ℕ} {j : ℕ}
    (hj : j ∈ descendants i k) (he : E.card < 2^k) :
    ∃ l ∈ descendants i k, l∉E ∧ Nat.dist j l ≤ E.card := by
  let W := Icc (max (2^k*i) (j-E.card)) (min (2^k*(i+1)-1) (j+E.card))
  have h := mem_Ico.mp hj
  rw [mul_add,mul_one] at h
  have hs : E.card < W.card := by
    unfold W
    rw [Nat.card_Icc,mul_add,mul_one]
    omega
  have hx : ¬ W ⊆ E := fun hb => hs.not_ge (card_le_card hb)
  obtain ⟨l,hl,hh⟩ := not_subset.mp hx
  have hv := mem_Icc.mp hl
  rw [mul_add,mul_one] at hv
  unfold descendants
  rw [mul_add,mul_one]
  exact ⟨l,mem_Ico.mpr ⟨by omega,by omega⟩,hh,by unfold Nat.dist;omega⟩

def recovery (a b t i k : ℕ) :=
  ∀ j ∈ descendants i k,
    ∃ l ∈ descendants i k, (Nat.dist j l:ℝ)*(log (scale t k))^a < 2^k ∧
      resilient b (scale t k) l

theorem all_cones (a b c : ℕ) :
    ∃ N, ∀ t i k, N ≤ scale t k → (t:ℝ) ≤ (log (scale t k))^c →
      i∈block t → recovery a b t i k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((sparse_fence bad_sparse b (a+(c+1))).and
    ((start_ready b).and (log_event 2)))
  refine ⟨N,fun t i k hs ht hi j hj => ?_⟩
  obtain ⟨he,hr,hl⟩ := hN (scale t k) hs
  let L := log (scale t k)
  let E := fence bad b (scale t k)
  change 2 ≤ L at hl
  change (t:ℝ) ≤ L^c at ht
  change (E.card:ℝ)*L^(a+(c+1)) ≤ (scale t k:ℝ)^1 at he
  have hl' : 1 ≤ L := by linarith only [hl]
  have hl₁ : 0 < L := by linarith only [hl]
  have hp : (0:ℝ)<2^k := by positivity
  have hr' : ((E.card:ℝ)*L^a) < 2^k := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ L^(c+1) by positivity)
    rw [pow_add,pow_one,scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
    rw [← mul_assoc] at he
    have hv : (t:ℝ) < L^(c+1) :=
      ht.trans_lt (pow_lt_pow_right₀ (by linarith only [hl]) (Nat.lt_succ_self c))
    exact he.trans_lt (mul_lt_mul_of_pos_left hv hp)
  have hc : E.card < 2^k := by
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hl' (n:=a))
      (Nat.cast_nonneg (α:=ℝ) E.card)
    rw [mul_one] at hh
    exact_mod_cast hh.trans_lt hr'
  obtain ⟨l,h₁,h₂,h₃⟩ := desc_close hj hc
  refine ⟨l,h₁,?_,hr l (desc_inside hi h₁) h₂⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₃) (by positivity : 0 ≤ L^a)).trans_lt hr'

theorem every_prefix (a b t i : ℕ) (hi : i∈block t) :
    ∀ᶠ k : ℕ in atTop, recovery a b t i k := by
  have ht : 1 ≤ t := by have := mem_Ico.mp hi;omega
  have hs : Tendsto (fun k => scale t k) atTop atTop :=
    tendsto_atTop_mono (fun k => show 2^k ≤ scale t k from Nat.le_mul_of_pos_right _ ht)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  obtain ⟨N,hN⟩ := all_cones a b 1
  filter_upwards [hs.eventually_ge_atTop N,hs.eventually (log_event t)] with k hu hl
  exact hN t i k hu (by rw [pow_one];exact hl) hi

#print axioms all_cones
#print axioms every_prefix
end
end Barycenter.Shadow

-- shadowLimit
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {t n p q i e k a b d : ℕ} {D : SetN} {X : Finset ℕ}


-- A logical countermodel for inferences from cardinal bounds alone. These are
-- abstract sets of rows, with no assertion about the actual arithmetic exceptions.

def tube (c : ℕ → ℕ) (α : ℝ) (t : ℕ) : Finset ℕ :=
  let r := ⌊(t:ℝ)^α⌋₊
  Icc (c t - r) (c t + r)

lemma tube_in (c : ℕ → ℕ) {α : ℝ} (h : (Nat.dist i (c t):ℝ) ≤ (t:ℝ)^α) :
    i ∈ tube c α t := by
  have hs := Nat.le_floor h
  unfold Nat.dist at hs
  apply mem_Icc.mpr
  omega

lemma tube_size (c : ℕ → ℕ) {α : ℝ} (ha : 0≤α) (ht : 1≤t) :
    ((tube c α t).card:ℝ) ≤ 3*(t:ℝ)^α := by
  have hh : (tube c α t).card ≤ 2*⌊(t:ℝ)^α⌋₊ + 1 := by
    unfold tube
    dsimp only
    rw [Nat.card_Icc]
    omega
  have h := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at h
  linarith only [h,Nat.floor_le (by positivity : 0 ≤ (t:ℝ)^α),
    Real.one_le_rpow (by exact_mod_cast ht : (1:ℝ) ≤ t) ha]

lemma tube_sparse (c : ℕ → ℕ) {α : ℝ} (ha : 0≤α) (hb : α < 1) :
    Sparse 1 (tube c α) := by
  intro a
  have h := (isLittleO_log_rpow_rpow_atTop (a:ℝ) (sub_pos.mpr hb)).tendsto_div_nhds_zero
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))),eventually_ge_atTop (1:ℕ)] with t h₀ ht
  change (log t)^(a:ℝ)/(t:ℝ)^(1-α) < 1/3 at h₀
  rw [Real.rpow_natCast,Real.rpow_sub (by positivity : 0 < (t:ℝ)),Real.rpow_one] at h₀
  have hp : 0 < (t:ℝ)^α := by positivity
  field_simp at h₀
  rw [pow_one]
  linarith only [h₀,mul_le_mul_of_nonneg_right (tube_size c ha ht)
    (pow_nonneg (log_natCast_nonneg t) a)]

theorem sparse_fixed_tube (t i : ℕ) (ht : 0<t) (σ : Bits)
    {α : ℝ} (ha : 0≤α) (hb : α<1) :
    ∃ D : SetN, Sparse 1 D ∧ ∀ k j : ℕ,
      (Nat.dist j (branch i σ k):ℝ) ≤ (scale t k:ℝ)^α → j ∈ D (scale t k) := by
  let c := fun s => branch i σ (Nat.log 2 (s/t))
  refine ⟨tube c α,tube_sparse c ha hb,fun k j h => tube_in _ ?_⟩
  have he : c (scale t k) = branch i σ k := by
    unfold c scale
    rw [Nat.mul_div_cancel _ ht,Nat.log_pow (by decide : 1<2)]
  rwa [he]

#print axioms sparse_fixed_tube
end
end Barycenter.Shadow
