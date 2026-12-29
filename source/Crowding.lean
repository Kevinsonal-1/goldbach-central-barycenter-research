-- Necessary local peaks and conditional unrestricted binary descent.
-- Partial result for L-goldbach-gn11-central-barycenter. See CROWDING.md.
-- Depends on the companion P2Rows and its recursively checked prerequisites.
import P2Rows

-- localRows
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


def target (i e : ℕ) := 4*i+2*e
def probe (t e i p : ℕ) :=
  ∃ y : ℕ, Nat.dist y (4*p+2*e) ≤ 2 ∧
    (t:ℝ) < 2000000000000*((tickets t (target i e) y).card:ℝ)*(log t)^4
def failed (t e i : ℕ) :=
  (Ico (i-2*t) (i+2*t)).filter fun p => 4*t ≤ i ∧ i < 5*t ∧ ¬probe t e i p
def score (t e i : ℕ) : ℝ := (failed t e i).card
def plentiful (t m : ℕ) :=
  (t:ℝ) < 2000000000000*((parents m).card:ℝ)*(log t)^4
def decomposes (m : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m

lemma probe_many (hp : probe t e i p) : plentiful t (target i e) := by
  obtain ⟨y,_,hy⟩ := hp
  have hs : tickets t (target i e) y ⊆ parents (target i e) := by
    intro q hq
    obtain ⟨_,_,ha,_,_,_,hb,_⟩ := mem_filter.mp hq
    exact parent_mem.mpr ⟨ha,hb⟩
  exact hy.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (by norm_num))
    (by positivity))

lemma plentiful_pair (hp : plentiful t n) : decomposes n := by
  have h : (parents n).Nonempty := by
    by_contra hn
    unfold plentiful at hp
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hp
    exact hp.not_ge (Nat.cast_nonneg _)
  obtain ⟨p,hp⟩ := h
  obtain ⟨⟨ha,h₁,h₂⟩,_⟩ := parent_mem.mp hp
  exact ⟨p,n-p,h₁,h₂,by omega⟩

lemma saturation (ht : 4*t ≤ i) (hu : i < 5*t)
    (h : ¬plentiful t (target i e)) : score t e i = 4*t := by
  have he : failed t e i = Ico (i-2*t) (i+2*t) := by
    refine Finset.Subset.antisymm (filter_subset _ _) (fun p hp => ?_)
    exact mem_filter.mpr ⟨hp,ht,hu,fun hh => h (probe_many hh)⟩
  rw [score,he,Nat.card_Ico,show i+2*t-(i-2*t)=4*t by omega]
  push_cast
  rfl

lemma cost_small :
    ∀ᶠ t : ℕ in atTop, ∀ e≤1, ∀ S : Finset ℕ,
      ∑ i∈S,score t e i ≤ ((excluded t).card:ℝ) := by
  filter_upwards [many_near 0] with t h e he S
  have hv (i : ℕ) : (failed t e i).card ≤
      ((excluded t).filter fun x => x.1 = 2*i).card := by
    apply card_le_card_of_injOn (fun p => (2*i,p))
    · intro p hp
      obtain ⟨hp,h₁,h₂,h₃⟩ := mem_filter.mp hp
      have := mem_Ico.mp hp
      refine mem_filter.mpr ⟨?_,rfl⟩
      by_contra hu
      obtain ⟨y,hy,_,hm⟩ := h.2.2 (2*i) p (by omega) (by omega)
        (by unfold Mid;omega) hu e he
      rw [show 2*(2*i)+2*e=target i e by unfold target;omega] at hm
      exact h₃ ⟨y,hy,hm⟩
    intro a _ b _ he
    exact congrArg Prod.snd he
  have hf : Function.Injective (fun i : ℕ => 2*i) := by intro a b hh;dsimp at hh; omega
  have hh := sum_card_fiberwise_eq_card_filter (excluded t) (S.image (fun i => 2*i)) Prod.fst
  rw [sum_image hf.injOn] at hh
  have hu := (sum_le_sum (s:=S) (fun i _ => hv i)).trans
    (hh.le.trans (card_le_card (filter_subset _ _)))
  unfold score
  exact_mod_cast hu

theorem arbitrary_support (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ e≤1, ∀ S : Finset ℕ,
      (∑ i∈S,score t e i)*(log t)^a ≤ (t:ℝ)^2 := by
  filter_upwards [many_near a,cost_small] with t ht hh e he S
  exact (mul_le_mul_of_nonneg_right (hh e he S)
    (pow_nonneg (log_natCast_nonneg t) a)).trans ht.2.1

#print axioms saturation
#print axioms arbitrary_support
end
end Barycenter.Crowding

-- localDyad
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


def span (j k : ℕ) := Ico j (j+2^k)
def average (f : ℕ → ℝ) (j k : ℕ) := (∑ u∈span j k,f u)/(2:ℝ)^k
def touches (j u k : ℕ) := u+2^k = j ∨ j+2^k = u

def island (f H : ℕ → ℝ) (j k : ℕ) :=
  H k ≤ average f j k ∧
  ∀ u, touches j u k → average f j k + average f u k < 2*H (k+1)

lemma avg_initial (f : ℕ → ℝ) (i : ℕ) : average f i 0 = f i := by
  simp [average,span]

lemma split_sum (f : ℕ → ℝ) (j k : ℕ) :
    (∑ u∈span j (k+1), f u) =
      (∑ u∈span j k,f u) + (∑ u∈span (j+2^k) k,f u) := by
  have ha : span j (k+1) = span j k ∪ span (j+2^k) k := by
    ext v
    simp only [span,mem_union,mem_Ico,pow_succ]
    omega
  have hd : Disjoint (span j k) (span (j+2^k) k) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    exact (mem_Ico.mp hu).2.not_ge (mem_Ico.mp hv).1
  rw [ha,sum_union hd]

lemma avg_double (f : ℕ → ℝ) (j k : ℕ) :
    average f j k + average f (j+2^k) k = 2*average f j (k+1) := by
  unfold average
  rw [split_sum,pow_succ]
  ring

lemma extend {f H : ℕ → ℝ} (hi : i∈span j k)
    (h : H k ≤ average f j k) (hn : ¬island f H j k) :
    ∃ l, i∈span l (k+1) ∧ H (k+1) ≤ average f l (k+1) := by
  have hg : ∃ u, touches j u k ∧ 2*H (k+1) ≤ average f j k + average f u k := by
    by_contra! hw
    exact hn ⟨h,hw⟩
  obtain ⟨u,hu,he⟩ := hg
  have hr := mem_Ico.mp hi
  rcases hu with hu|hu
  · subst j
    rw [add_comm (average _ _ _) (average _ _ _),avg_double] at he
    refine ⟨u,mem_Ico.mpr ?_,by linarith only [he]⟩
    rw [pow_succ]
    omega
  subst u
  rw [avg_double] at he
  exact ⟨j,mem_Ico.mpr (by rw [pow_succ];omega),by linarith only [he]⟩

theorem isolated_scale {f H : ℕ → ℝ} (hp : H 0 ≤ f i)
    (hm : ∀ j, i∈span j h → average f j h < H h) :
    ∃ k < h, ∃ j, i∈span j k ∧ island f H j k := by
  by_contra! hn
  have hb : ∀ k ≤ h, ∃ j, i∈span j k ∧ H k ≤ average f j k := by
    intro k hk
    induction k with
    | zero => exact ⟨i,by simp [span],by rwa [avg_initial]⟩
    | succ k ih =>
      obtain ⟨j,hj,hh⟩ := ih (by omega)
      exact extend hj hh (hn k hk j hj)
  obtain ⟨j,hj,hh⟩ := hb h le_rfl
  exact hh.not_gt (hm _ hj)

#print axioms isolated_scale
end
end Barycenter.Crowding

-- localProfile
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


variable {A C : ℝ} {f : ℕ → ℝ}

def bridge (f : ℕ → ℝ) (i h : ℕ) (A C : ℝ) :=
  ∃ H : ℕ → ℝ, H 0 ≤ A ∧ C ≤ H h ∧
    ∀ k < h, ∀ j, i∈span j k → ¬island f H j k

def budget (f : ℕ → ℝ) (i h : ℕ) (A C : ℝ) :=
  ∃ d : ℕ → ℝ, (∀ k, 0 ≤ d k) ∧ (∑ k∈range h, d k) ≤ 2*(A-C) ∧
    ∀ k < h, ∀ j, i∈span j k → C ≤ average f j k →
      ∃ u, touches j u k ∧ average f j k - average f u k ≤ d k

def ceiling (f : ℕ → ℝ) (i h : ℕ) (C : ℝ) :=
  ∀ j, i∈span j h → average f j h < C

theorem budget.bridge (hb : budget f i h A C) : bridge f i h A C := by
  obtain ⟨d,hd,hsum,hw⟩ := hb
  let H (k : ℕ) := A - (∑ w∈range k,d w)/2
  have hc (k : ℕ) (hk : k ≤ h) : C ≤ H k := by
    have ht := sum_le_sum_of_subset_of_nonneg (f:=d) (range_mono hk) (fun w _ _ => hd w)
    dsimp [H]
    linarith only [ht,hsum]
  refine ⟨H,by simp [H],hc h le_rfl,?_⟩
  intro k hk j hj hbad
  obtain ⟨h₁,h₂⟩ := hbad
  obtain ⟨u,hu,hdiff⟩ := hw k hk j hj ((hc k hk.le).trans h₁)
  have he := h₂ u hu
  dsimp only [H] at he h₁
  rw [sum_range_succ] at he
  linarith only [he,h₁,hdiff]

theorem bridge.below (hb : bridge f i h A C) (hm : ceiling f i h C) : f i < A := by
  obtain ⟨H,ha,hc,hb⟩ := hb
  by_contra! hf
  obtain ⟨k,hk,j,hj,hbad⟩ := isolated_scale (ha.trans hf)
    (fun j hj => (hm j hj).trans_le hc)
  exact hb k hk j hj hbad

theorem isolated_drop (hp : A ≤ f i) (hm : ceiling f i h C)
    (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (hsum : (∑ k∈range h, d k) ≤ 2*(A-C)) :
    ∃ k < h, ∃ j, i∈span j k ∧ C ≤ average f j k ∧
      ∀ u, touches j u k → d k < average f j k - average f u k := by
  by_contra! hw
  exact hp.not_gt (budget.bridge (f:=f) (i:=i) ⟨d,hd,hsum,hw⟩ |>.below hm)

#print axioms budget.bridge
#print axioms bridge.below
#print axioms isolated_drop
end
end Barycenter.Crowding

-- localScale
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


def wide (t a h : ℕ) : Prop := (t:ℝ) ≤ 2^h*(log t)^a
def height (t : ℕ) := Nat.log 2 t + 1

lemma height_wide (t : ℕ) : wide t 0 (height t) := by
  unfold wide height
  rw [pow_zero,mul_one]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) t).le

lemma whole_bound {f : ℕ → ℝ} {a : ℕ} (ht : 0 < t) (hl : 2 ≤ log t)
    (hs : ∀ S : Finset ℕ, (∑ i∈S,f i)*(log t)^(a+1) ≤ (t:ℝ)^2)
    (hw : wide t a h) : ceiling f i h t := by
  intro j _
  by_contra! hu
  rw [average,le_div_iff₀ (by positivity)] at hu
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h₁ := mul_le_mul_of_nonneg_right hu
    (pow_nonneg (log_natCast_nonneg t) (a+1))
  have h₂ := mul_le_mul_of_nonneg_left hw ht'.le
  have h₃ := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (t:ℝ)*(2^h*(log t)^a) by
      have := log_natCast_nonneg t
      positivity)
  rw [pow_succ] at h₁
  have h₄ := hs (span j h)
  rw [pow_succ] at h₄
  linarith only [h₁,h₂,h₃,h₄,sq_pos_of_pos ht']

theorem coarse (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ e≤1, ∀ h, wide t a h → ∀ i, ceiling (score t e) i h t := by
  filter_upwards [arbitrary_support (a+1),eventually_ge_atTop 1,log_event 2]
    with t hs ht hl e he h hw i
  exact whole_bound ht hl (hs e he) hw

theorem peak (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ e≤1, ∀ h, wide t a h → ∀ i, 4*t ≤ i → i < 5*t →
    ¬plentiful t (target i e) →
    ∀ d : ℕ → ℝ, (∀ k, 0 ≤ d k) → (∑ k∈range h,d k) ≤ 6*t →
    ∃ k < h, ∃ j, i∈span j k ∧ (t:ℝ) ≤ average (score t e) j k ∧
      ∀ u, touches j u k → d k < average (score t e) j k - average (score t e) u k := by
  filter_upwards [coarse a] with t hc e he h hw i hi hu hp d hd hsum
  exact isolated_drop (saturation hi hu hp).ge (hc e he h hw i) d hd
    (by linarith only [hsum])

theorem fixed_drop (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ e≤1, ∀ h, 0<h → wide t a h → ∀ i, 4*t ≤ i → i < 5*t →
    ¬plentiful t (target i e) →
    ∃ k < h, ∃ j, i∈span j k ∧ (t:ℝ) ≤ average (score t e) j k ∧
      ∀ u, touches j u k → 6*(t:ℝ)/h <
        average (score t e) j k - average (score t e) u k := by
  filter_upwards [peak a] with t hc e he h hh hw i hi hu hp
  refine hc e he h hw i hi hu hp (fun _ => 6*(t:ℝ)/h) (fun _ => by positivity) ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

#print axioms height_wide
#print axioms coarse
#print axioms peak
#print axioms fixed_drop
end
end Barycenter.Crowding

-- localTransfer
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


def center (m t i e : ℕ) := 4*t ≤ i ∧ i < 5*t ∧ e≤1 ∧ m = target i e

lemma centered {m : ℕ} (hm : 64 ≤ m) (he : Even m) :
    center m (m/16) (m/4) (m/2%2) := by
  rw [Nat.even_iff] at he
  unfold center target
  omega

def accessible (a m : ℕ) :=
  ∃ t i e h, center m t i e ∧ wide t a h ∧ budget (score t e) i h (4*t) t

lemma reach {m : ℕ} (hm : center m t i e) (hc : ceiling (score t e) i h t)
    (hb : budget (score t e) i h (4*t) t) : plentiful t m := by
  obtain ⟨hi,hu,_,rfl⟩ := hm
  by_contra hh
  exact (saturation hi hu hh).not_lt (hb.bridge.below hc)

lemma reachable (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ m i e h, center m t i e → wide t a h →
    budget (score t e) i h (4*t) t → plentiful t m := by
  filter_upwards [coarse a] with t hc m i e h hm hw hb
  exact reach hm (hc e hm.2.2.1 h hw i) hb

theorem near_goldbach {a : ℕ}
    (hl : ∀ᶠ m : ℕ in atTop, Even m → accessible a m) :
    ∀ᶠ m : ℕ in atTop, Even m → (∃ t i e, center m t i e ∧ plentiful t m) ∧ decomposes m := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (reachable a)
  filter_upwards [hl,eventually_ge_atTop (20*N+2)] with m hm hu he
  obtain ⟨t,i,e,h,hc,hw,hb⟩ := hm he
  have ht : N ≤ t := by unfold center target at hc;omega
  have hh := hN t ht m i e h hc hw hb
  exact ⟨⟨t,i,e,hc,hh⟩,plentiful_pair hh⟩

theorem exact_goldbach {M : ℕ}
    (base : ∀ m : ℕ, 4 ≤ m → m < M → Even m → decomposes m)
    (hb : ∀ m : ℕ, M ≤ m → Even m →
      ∃ t i e h, center m t i e ∧ ceiling (score t e) i h t ∧
        budget (score t e) i h (4*t) t) :
    ∀ m : ℕ, 4 ≤ m → Even m → decomposes m := by
  intro m hm he
  by_cases hu : m < M
  · exact base m hm hu he
  obtain ⟨t,i,e,h,hc,ht,hs⟩ := hb m (le_of_not_gt hu) he
  exact plentiful_pair (reach hc ht hs)

#print axioms centered
#print axioms reachable
#print axioms near_goldbach
#print axioms exact_goldbach
end
end Barycenter.Crowding

-- localFiber
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


-- All tested central INTEGER positions count here, including nonprimes.
def missing (t i : ℕ) := (range (2*i)).filter fun p =>
  4*t ≤ i ∧ i < 5*t ∧ Mid (2*i) p ∧ ¬full t (2*i) p

def load (t i : ℕ) : ℝ := ((missing t i).card:ℝ)*(log t)^5
def thin (t i : ℕ) := load t i < 2*t
def clean_rows (t : ℕ) := ∀ i, 4*t ≤ i → i < 5*t → thin t i

def smooth (a t : ℕ) := ∀ i, 4*t ≤ i → i < 5*t →
  ∃ h, wide t a h ∧ budget (load t) i h (2*t) t

lemma load_total (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ S : Finset ℕ, (∑ i∈S, load t i)*(log t)^a ≤ (t:ℝ)^2 := by
  filter_upwards [many_near (5+a),many_two 0] with t h g S
  have hv (i : ℕ) : (missing t i).card ≤
      ((excluded t).filter fun x => x.1 = 2*i).card := by
    apply card_le_card_of_injOn (fun p => (2*i,p))
    · intro p hp
      obtain ⟨_,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨?_,rfl⟩
      by_contra hu
      exact h₄ ⟨g.2.2 (2*i) p (by omega) (by omega) h₃ hu,
        h.2.2 (2*i) p (by omega) (by omega) h₃ hu⟩
    intro a _ b _ he
    exact congrArg Prod.snd he
  have hf : Function.Injective (fun i : ℕ => 2*i) := by intro a b hh;dsimp at hh;omega
  have hh := sum_card_fiberwise_eq_card_filter (excluded t) (S.image (fun i => 2*i)) Prod.fst
  rw [sum_image hf.injOn] at hh
  have hu := (sum_le_sum (s:=S) (fun i _ => hv i)).trans
    (hh.le.trans (card_le_card (filter_subset _ _)))
  have hc : (∑ i∈S,((missing t i).card:ℝ)) ≤ ((excluded t).card:ℝ) := by
    exact_mod_cast hu
  unfold load
  rw [← sum_mul,mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_right hc
    (pow_nonneg (log_natCast_nonneg _) (5+a))).trans h.2.1

theorem load_coarse (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ h, wide t a h → ∀ i, ceiling (load t) i h t := by
  filter_upwards [load_total (a+1),eventually_ge_atTop 1,log_event 2]
    with t hs ht hl h hw i
  exact whole_bound ht hl hs hw

theorem load_peak (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ h, wide t a h → ∀ i, ¬thin t i →
    ∀ d : ℕ → ℝ, (∀ k, 0 ≤ d k) → (∑ k∈range h,d k) ≤ 2*t →
    ∃ k < h, ∃ j, i∈span j k ∧ (t:ℝ) ≤ average (load t) j k ∧
      ∀ u, touches j u k → d k < average (load t) j k - average (load t) u k := by
  filter_upwards [load_coarse a] with t hc h hw i hp d hd hsum
  exact isolated_drop (le_of_not_gt hp) (hc h hw i) d hd (by linarith only [hsum])

theorem smooth_clean_rows (a : ℕ) : ∀ᶠ t : ℕ in atTop, smooth a t → clean_rows t := by
  filter_upwards [load_coarse a] with t hc hs i hi hu
  obtain ⟨h,hw,hb⟩ := hs i hi hu
  exact hb.bridge.below (hc h hw i)

#print axioms load_total
#print axioms load_coarse
#print axioms load_peak
#print axioms smooth_clean_rows
end
end Barycenter.Crowding

-- localEnable
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


def active (t i : ℕ) := (parents (2*i)).filter fun p =>
  p ≠ 2*i-p ∧ full t (2*i) p ∧ full t (2*i) (2*i-p)

lemma active_flip (hp : p ∈ active t i) : 2*i-p ∈ active t i := by
  obtain ⟨hp,hd,hf,hg⟩ := mem_filter.mp hp
  have hu := (parent_mem.mp hp).1.1
  have hi : 2*i-(2*i-p) = p := by omega
  exact mem_filter.mpr ⟨parent_flip hp,by omega,hg,by rwa [hi]⟩

lemma failed_full (hi : 4*t ≤ i) (hu : i < 5*t) (hp : p∈parents (2*i))
    (hf : ¬full t (2*i) p) : p ∈ missing t i := by
  obtain ⟨⟨hp,_,_⟩,hm⟩ := parent_mem.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr hp,hi,hu,hm,hf⟩

lemma active_cover (hi : 4*t ≤ i) (hu : i < 5*t) :
    (((parents (2*i) \ active t i).card):ℝ) ≤
      ((missing t i).card:ℝ) + ((missing t i).card:ℝ) + 1 := by
  have h : (((parents (2*i) \ active t i).card):ℝ) ≤
      ((∅ : Finset Edge).card:ℝ) +
        (((missing t i).card:ℝ) + ((missing t i).card:ℝ) + 1) := by
    apply cover_bound _ _ _ _ (fun x => (2*i,x)) id (fun x => 2*i-x) i
    · intro x _ y _ hxy
      exact congrArg Prod.snd hxy
    · exact Function.injective_id.injOn
    · intro x hx y hy hxy
      have h₁ := (parent_mem.mp (mem_sdiff.mp hx).1).1.1
      have h₂ := (parent_mem.mp (mem_sdiff.mp hy).1).1.1
      dsimp only at hxy
      omega
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    dsimp only [id]
    by_contra! hb
    exact hx' (mem_filter.mpr ⟨hx,by omega,
      Classical.byContradiction fun hf => hb.2.1 (failed_full hi hu hx hf),
      Classical.byContradiction fun hf => hb.2.2.1 (failed_full hi hu (parent_flip hx) hf)⟩)
  simpa using h

lemma active_cost (hi : 4*t ≤ i) (hu : i < 5*t)
    (ht : (log t)^5 ≤ t) (hh : thin t i) :
    (((parents (2*i) \ active t i).card):ℝ)*(log t)^5 ≤ 5*t := by
  unfold thin load at hh
  linarith only [hh,ht,mul_le_mul_of_nonneg_right (active_cover hi hu)
    (pow_nonneg (log_natCast_nonneg t) 5)]

#print axioms active_flip
#print axioms active_cost
end
end Barycenter.Crowding

-- localSource
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


lemma seed (hi : 4*t ≤ i) (hu : i < 5*t) (hl : 1 ≤ log t) (hh : thin t i) :
    ∃ p, full t (2*i) p := by
  by_contra! hb
  have hs : Ico (i-2*t) (i+2*t) ⊆ missing t i := by
    intro p hp
    have hw := mem_Ico.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hi,hu,by unfold Mid;omega,hb p⟩
  have hc := card_le_card hs
  rw [Nat.card_Ico,show i+2*t-(i-2*t)=4*t by omega] at hc
  have hm : 4*(t:ℝ) ≤ ((missing t i).card:ℝ) := by exact_mod_cast hc
  have hp := one_le_pow₀ hl (n:=5)
  unfold thin load at hh
  linarith only [hh,hm,Nat.cast_nonneg (α:=ℝ) t,
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (missing t i).card)]

def pool (t s i y : ℕ) := tickets t (2*i) y ∩ active s i
def stocked (t s i y : ℕ) :=
  (t:ℝ) < 4000000000000*((pool t s i y).card:ℝ)*(log t)^4

lemma transfer_pool {s y : ℕ} (ht : 0<t) (hl : 60000000000000 ≤ log t)
    (hst : t ≤ s) (hss : s ≤ 3*t)
    (hi : 4*s ≤ i) (hu : i < 5*s) (hc : (log s)^5 ≤ s) (hh : thin s i)
    (h : (t:ℝ) < 2000000000000*((tickets t (2*i) y).card:ℝ)*(log t)^4) :
    stocked t s i y := by
  let U := tickets t (2*i) y
  let V := active s i
  let S := parents (2*i)
  have hx : U ⊆ S := by
    intro q hq
    obtain ⟨_,_,hp,_,_,_,hm,_⟩ := mem_filter.mp hq
    exact parent_mem.mpr ⟨hp,hm⟩
  have hm : U \ V ⊆ S \ V := sdiff_subset_sdiff hx (Subset.refl _)
  have hs : log t ≤ log s :=
    log_le_log (by positivity) (by exact_mod_cast hst)
  have hd : ((U \ V).card:ℝ)*(log t)^5 ≤ 5*s :=
    (mul_le_mul (Nat.cast_le.mpr (card_le_card hm))
      (pow_le_pow_left₀ (log_natCast_nonneg _) hs 5)
      (pow_nonneg (log_natCast_nonneg _) _) (Nat.cast_nonneg _)).trans
        (active_cost hi hu hc hh)
  have ha : ((U \ V).card:ℝ) + (U ∩ V).card = U.card := by
    exact_mod_cast card_sdiff_add_card_inter U V
  change (t:ℝ) < 2000000000000*(U.card:ℝ)*(log t)^4 at h
  change (t:ℝ) < 4000000000000*((U ∩ V).card:ℝ)*(log t)^4
  have hr := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ ((U \ V).card:ℝ)*(log t)^4 by positivity)
  have hq : (s:ℝ) ≤ 3*t := by exact_mod_cast hss
  linarith only [hd,h,hr,hq,congrArg (fun z : ℝ => z*(log t)^4) ha]

lemma stocked_nonempty {s y : ℕ} (hh : stocked t s i y) : (pool t s i y).Nonempty := by
  by_contra hn
  unfold stocked at hh
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hh
  exact hh.not_ge (Nat.cast_nonneg _)

#print axioms seed
#print axioms transfer_pool
end
end Barycenter.Crowding

-- localRoot
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


def rich_root (t i : ℕ) :=
  (t:ℝ) < 12000000000000*((active t i).card:ℝ)*(log t)^4

def appropriate (t : ℕ) :=
  32 ≤ t ∧ 60000000000000 ≤ log t ∧ (log t)^5 ≤ t ∧ clean_rows t

lemma rooted {s : ℕ} (ha : appropriate t) (hb : appropriate s)
    (hst : t ≤ s) (hss : s ≤ 3*t)
    (hc : center (2*i) t j e) (hi : 4*s ≤ i) (hu : i < 5*s) :
    rich_root s i := by
  obtain ⟨ht,hl,_,hh⟩ := ha
  obtain ⟨_,_,ho,hm⟩ := hb
  obtain ⟨h₁,h₂,he,heq⟩ := hc
  obtain ⟨p,hp⟩ := seed h₁ h₂ (by linarith only [hl]) (hh _ h₁ h₂)
  obtain ⟨y,_,_,h⟩ := hp.2 e he
  rw [show 2*(2*j)+2*e=2*i by unfold target at heq;omega] at h
  have hp' := transfer_pool (by omega) hl hst hss hi hu ho (hm i hi hu) h
  have hs : log t ≤ log s := log_le_log (by positivity) (by exact_mod_cast hst)
  have hcard : ((pool t s i y).card:ℝ) ≤ ((active s i).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hg := mul_le_mul hcard (pow_le_pow_left₀ (log_natCast_nonneg t) hs 4)
    (by positivity) (by positivity)
  have hs' : (s:ℝ) ≤ 3*t := by exact_mod_cast hss
  unfold stocked at hp'
  unfold rich_root
  linarith only [hg,hp',hs']

lemma rich_nonempty (hh : rich_root t i) : (active t i).Nonempty := by
  by_contra hn
  unfold rich_root at hh
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hh
  exact hh.not_ge (Nat.cast_nonneg _)

lemma rich_decomposition (hh : rich_root t i) : decomposes (2*i) := by
  obtain ⟨p,hp⟩ := rich_nonempty hh
  obtain ⟨⟨h₁,h₂,h₃⟩,_⟩ := parent_mem.mp (mem_filter.mp hp).1
  exact ⟨p,2*i-p,h₂,h₃,by omega⟩

theorem ready_event {a : ℕ} (hs : ∀ᶠ t : ℕ in atTop, smooth a t) :
    ∀ᶠ t : ℕ in atTop, appropriate t := by
  filter_upwards [eventually_ge_atTop 32,log_event 60000000000000,
    Twin.slow 5,hs,smooth_clean_rows a] with t ht hl ho h hc
  exact ⟨ht,hl,ho,hc h⟩

theorem active_all {a : ℕ} (hs : ∀ᶠ t : ℕ in atTop, smooth a t) :
    ∀ᶠ t : ℕ in atTop, ∀ i, 4*t ≤ i → i < 5*t →
      rich_root t i ∧ (((parents (2*i) \ active t i).card):ℝ)*(log t)^5 ≤ 5*t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ready_event hs)
  filter_upwards [eventually_ge_atTop (3*N+32)] with t ht i hi hu
  have ha := hN t (by omega)
  have hb := hN (2*i/16) (by omega)
  exact ⟨rooted hb ha (by omega) (by omega)
    (centered (by omega) (even_two_mul i)) hi hu,
    active_cost hi hu ha.2.2.1 (ha.2.2.2 i hi hu)⟩

#print axioms rooted
#print axioms ready_event
#print axioms active_all
end
end Barycenter.Crowding

-- localStep
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


def shift (p e j : ℕ) := 4*p+2*e+2*j-6

def legal (i p e j : ℕ) :=
  j ≤ 6 ∧ (target i e%3 = 0 ∨ target i e%3 = (shift p e j)%3)

def neighbor (i p e y : ℕ) :=
  Nat.dist y (4*p+2*e) ≤ 2 ∧ target i e%3 = y%3

def responds (t s i p e : ℕ) :=
  (∀ j, legal i p e j → stocked t s (2*i+e) (shift p e j)) ∧
  (∃ y, neighbor i p e y ∧ stocked t s (2*i+e) y)

lemma successor {s : ℕ} (ha : appropriate t) (hb : appropriate s)
    (hst : t ≤ s) (hss : s ≤ 3*t)
    (hi : 4*s ≤ 2*i+e) (hu : 2*i+e < 5*s)
    (hp : p ∈ active t i) (he : e ≤ 1) : responds t s i p e := by
  obtain ⟨ht,hl,_,_⟩ := ha
  obtain ⟨_,_,ho,hm⟩ := hb
  have emit (y : ℕ) (h : (t:ℝ) <
      2000000000000*((tickets t (2*(2*i)+2*e) y).card:ℝ)*(log t)^4) :
      stocked t s (2*i+e) y := by
    rw [show 2*(2*i)+2*e=2*(2*i+e) by omega] at h
    exact transfer_pool (by omega) hl hst hss hi hu ho (hm _ hi hu) h
  have hh := (mem_filter.mp hp).2.2.1
  have hw : 2*(2*i)+2*e = target i e := by unfold target;omega
  constructor
  · intro j hj
    exact emit _ (hh.1 e j he hj.1 (by rw [hw];exact hj.2))
  obtain ⟨y,hy,ha,hc⟩ := hh.2 e he
  exact ⟨y,⟨hy,by rwa [← hw]⟩,emit _ hc⟩

def live (i : ℕ) := active (i/4) i

def stage (i : ℕ) :=
  rich_root (i/4) i ∧
  (((parents (2*i) \ live i).card):ℝ)*(log ((i/4:ℕ):ℝ))^5 ≤ 5*((i/4:ℕ):ℝ) ∧
  (∀ p∈live i, 2*i-p∈live i ∧ ∀ e≤1, responds (i/4) ((2*i+e)/4) i p e)

theorem stages {a : ℕ} (hs : ∀ᶠ t : ℕ in atTop, smooth a t) :
    ∀ᶠ i : ℕ in atTop, stage i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ready_event hs)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (active_all hs)
  filter_upwards [eventually_ge_atTop (4*(N+M+32))] with i hi
  obtain ⟨hr,hc⟩ := hM (i/4) (by omega) i (by omega) (by omega)
  refine ⟨hr,hc,fun p hp => ⟨active_flip hp,fun e he => ?_⟩⟩
  exact successor (hN _ (by omega)) (hN _ (by omega)) (by omega) (by omega)
    (by omega) (by omega) hp he

theorem every_even {a : ℕ} (hs : ∀ᶠ t : ℕ in atTop, smooth a t) :
    ∀ᶠ n : ℕ in atTop, Even n → stage (n/2) ∧ decomposes n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (stages hs)
  filter_upwards [eventually_ge_atTop (2*N)] with n hn he
  have h := hN (n/2) (by omega)
  have hp := rich_decomposition h.1
  rw [Nat.even_iff] at he
  rw [show 2*(n/2)=n by omega] at hp
  exact ⟨h,hp⟩

#print axioms successor
#print axioms stages
#print axioms every_even
end
end Barycenter.Crowding

-- localPolicy
namespace Barycenter.Crowding
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {t n i j p e k h w : ℕ}


def decision (i p e j : ℕ) (z : ℕ × ℕ) :=
  (if legal i p e j then z.1 = shift p e j else neighbor i p e z.1) ∧
  stocked (i/4) ((2*i+e)/4) (2*i+e) z.1 ∧
  z.2 ∈ pool (i/4) ((2*i+e)/4) (2*i+e) z.1

noncomputable def play (i p e j : ℕ) : ℕ × ℕ :=
  if h : ∃ z, decision i p e j z then Classical.choose h else (0,0)

lemma play_ok (hi : stage i) (hp : p∈live i) (he : e≤1) (j : ℕ) :
    decision i p e j (play i p e j) := by
  have h := (hi.2.2 p hp).2 e he
  have hx : ∃ z, decision i p e j z := by
    by_cases hj : legal i p e j
    · obtain ⟨q,hq⟩ := stocked_nonempty (h.1 j hj)
      exact ⟨(shift p e j,q),by rw [ite_eq_left hj],h.1 j hj,hq⟩
    obtain ⟨y,hy,hc⟩ := h.2
    obtain ⟨q,hq⟩ := stocked_nonempty hc
    exact ⟨(y,q),by rw [ite_eq_right hj];exact hy,hc,hq⟩
  rw [play,dite_eq_left hx]
  exact Classical.choose_spec hx

def walk (i p : ℕ) (E J : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (i,p)
  | k+1 =>
    let z := walk i p E J k
    (2*z.1+E k,(play z.1 z.2 (E k) (J k)).2)

def checked (i p : ℕ) (E J : ℕ → ℕ) (k : ℕ) :=
  let z := walk i p E J k
  let w := walk i p E J (k+1)
  i ≤ z.1 ∧ stage z.1 ∧ z.2 ∈ live z.1 ∧ w.1 = 2*z.1+E k ∧
  decision z.1 z.2 (E k) (J k) ((play z.1 z.2 (E k) (J k)).1,w.2)

theorem future (h : ∀ j≥i, stage j) (hp : p ∈ live i)
    (E J : ℕ → ℕ) (he : ∀ k, E k ≤ 1) : ∀ k, checked i p E J k := by
  have inv (k : ℕ) : i ≤ (walk i p E J k).1 ∧
      (walk i p E J k).2 ∈ live (walk i p E J k).1 := by
    induction k with
    | zero => exact ⟨le_rfl,hp⟩
    | succ k ih =>
      have hm := play_ok (h _ ih.1) ih.2 (he k) (J k)
      rw [walk]
      exact ⟨by dsimp only;omega,(mem_inter.mp hm.2.2).2⟩
  intro k
  obtain ⟨hi,hp'⟩ := inv k
  exact ⟨hi,h _ hi,hp',rfl,play_ok (h _ hi) hp' (he k) (J k)⟩

theorem arbitrary_path {a : ℕ} (hs : ∀ᶠ t : ℕ in atTop, smooth a t) :
    ∀ᶠ n : ℕ in atTop, Even n →
      stage (n/2) ∧ decomposes n ∧ (live (n/2)).Nonempty ∧
        ∀ p ∈ live (n/2), ∀ E J : ℕ → ℕ, (∀ k, E k ≤ 1) →
          ∀ k, checked (n/2) p E J k := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (stages hs)
  filter_upwards [every_even hs,eventually_ge_atTop (2*M)] with n hn hm he
  obtain ⟨hh,hd⟩ := hn he
  exact ⟨hh,hd,rich_nonempty hh.1,fun _ hp => future (fun j hj => hM j (by omega)) hp⟩

#print axioms play_ok
#print axioms future
#print axioms arbitrary_path
end
end Barycenter.Crowding
