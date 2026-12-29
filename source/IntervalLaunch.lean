-- Shared exact prime distances and two-mode continuation in every admissible progression window.
-- Partial result for L-goldbach-gn11-central-barycenter. See INTERVAL-LAUNCH.md.
-- Extends the short-family argument of PrimeIntervals and the routes of PrimeAlignment.
import PrimeAlignment
import PrimeIntervals

-- launchSeed
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


def source (t u h d r : ℕ) (x : ℕ → ℕ) (Q : Finset ℕ) :=
  ∀ p∈Q, p∈line u h d r ∧ p∈slice t ∧
    ∀ e≤1, x e ∈ distances (48*t) p e

-- Keep the common distances in PrimeIntervals.short_families.
theorem seeds (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
      ∃ x : ℕ → ℕ, ∃ Q, source t u h d r x Q ∧
        (t:ℝ) ≤ 8192*(log t)^(2*b+6)*(Q.card:ℝ) := by
  filter_upwards [RowSpectrum.long_count b,RowSpectrum.rare_loss (b*2+2),
    eventually_ge_atTop (8192:ℕ)] with t hl hr ht u h d r hu hu' hh hd hd' hc
  let P := line u h d r
  have hs : P ⊆ slice t := by
    intro i hi
    obtain ⟨hi₁,hp,_⟩ := mem_filter.mp hi
    have := mem_Ioc.mp hi₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩
  have hm := hl u h d r (by omega) (by omega) hh hd hd' hc
  obtain ⟨z,Q,hq,hsize,hg⟩ := RowSpectrum.popular_subset (t:=t) (by omega)
    (P ∩ rich t) inter_subset_right
  have he : (P.card:ℝ) ≤ (scarce (48*t)).card+256*(log (48*t:ℕ))^4*(Q.card:ℝ) := by
    have ha : (P \ rich t).card ≤ (scarce (48*t)).card :=
      (card_le_card (sdiff_subset_sdiff hs (Subset.refl _))).trans (RowSpectrum.lost_card (by omega))
    have hc₁ : (P.card:ℝ) ≤ ((scarce (48*t)).card:ℝ)+(P ∩ rich t).card := by
      exact_mod_cast (show P.card ≤ (scarce (48*t)).card+(P ∩ rich t).card by
        have := card_sdiff_add_card_inter P (rich t)
        omega)
    linarith only [hc₁,hsize]
  refine ⟨(fun e => if e=0 then z.1 else z.2),Q,?_,?_⟩
  · intro p hp
    have hp' := (mem_inter.mp (hq hp)).1
    refine ⟨hp',hs hp',fun e he => ?_⟩
    interval_cases e
    · exact (hg p hp).1
    exact (hg p hp).2
  have ht' : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  have hu₀ : log (48*t:ℕ) ≤ 2*log t := by
    have h := log_le_log (by positivity : 0 < ((48*t:ℕ):ℝ))
      (by exact_mod_cast (show 48*t ≤ t^2 by nlinarith) : ((48*t:ℕ):ℝ) ≤ (t:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  have hx := pow_le_pow_left₀ (log_natCast_nonneg _) hu₀ 4
  rw [show 2*b+6=(b*2+2)+4 by omega,pow_add]
  linarith only [hm,hr,mul_le_mul_of_nonneg_right he (pow_nonneg ht'.le (b*2+2)),
    mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (Q.card:ℝ)*(log t)^(b*2+2))]

#print axioms seeds
end
end Barycenter.IntervalLaunch

-- launchSafe
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


abbrev F := AbundantTwo.excluded

lemma crowded_in {axis : Edge → ℕ} (hl : 1 ≤ log t) (ha : 8 ≤ a) :
    crowded (together F) axis 8 t ⊆ crowded (together F) axis a t := by
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hp.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl ha) (Nat.cast_nonneg _))⟩

lemma labels_in (hl : 1 ≤ log t) (ha : 8 ≤ a) :
    rowGood a t (2*i) ⊆ labels t i := by
  intro q hq
  obtain ⟨hq,h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hq,?_,fun h => h₂ (crowded_in hl ha h),
    fun h => h₃ (crowded_in hl ha h),h₄,h₅⟩
  intro h
  exact h₁ ((union_subset_union (Subset.refl _) (crowded_in hl ha)) h)

lemma label_flip (hp : p∈labels t i) : 2*i-p∈labels t i := by
  obtain ⟨hp,hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨parent_flip hp,hs.flip (parent_mem.mp hp).1.1⟩

def trouble (a v B C D t : ℕ) :=
  Routes.excluded v (B+3) C D t ∪
    (blockedRows F (a+3) t).image (fun n => n/2)

def miss (t i : ℕ) := parents (2*i) \ labels t i

lemma trouble_sparse (a v B C D : ℕ) : Sparse 1 (trouble a v B C D) :=
  (Routes.excluded_sparse v (B+3) C D).union
    ((sparse_rows sparse_excluded (a+3)).map (fun n => n/2))

def fit (a v B C D t i : ℕ) :=
  Routes.alignedFour v B C D t i ∧ ((miss t i).card:ℝ)*(log t)^a ≤ 10*t

lemma fit_event (a v B C D : ℕ) (ha : 5 ≤ a) :
    ∀ᶠ t : ℕ in atTop, ∀ i∈block t, i∉trouble a v B C D t → fit a v B C D t i := by
  filter_upwards [dense_core a 0,Routes.almost_every 0 v B C D,log_event 1]
    with t ht hg hl i hi hv
  obtain ⟨hx,hy⟩ := not_or.mp (mt mem_union.mpr hv)
  have hn : 2*i ∉ blockedRows F (a+3) t :=
    fun h => hy (mem_image.mpr ⟨2*i,h,by omega⟩)
  have hi' := mem_Ico.mp hi
  have hm := (ht.2.2.1 (2*i) (by omega) (by omega) (even_two_mul _) hn).1
  have hs : miss t i ⊆ parents (2*i) \ rowGood (a+3) t (2*i) :=
    sdiff_subset_sdiff (Subset.refl _) (labels_in hl (by omega))
  have hp : (parents (2*i)).card ≤ 2*i := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  refine ⟨hg.2 i hi hx,?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
    (pow_nonneg (log_natCast_nonneg _) _)).trans
    (hm.2.1.trans (by exact_mod_cast (show (parents (2*i)).card ≤ 10*t by omega)))

#print axioms label_flip
#print axioms trouble_sparse
#print axioms fit_event
end
end Barycenter.IntervalLaunch

-- launchSum
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}

variable {w : ℕ → ℕ}

def plus (p e x : ℕ) := 2*p+e+x
def minus (p e x : ℕ) := 2*p+e-x

def exact_pair (n p e x : ℕ) :=
  let m := 2*(n+e)
  let q := plus p e x
  let s := minus p e x
  x < 2*p+e ∧ 0 < x ∧ q≠s ∧ q+s=4*p+2*e ∧
    q∈parents m ∧ s∈parents m

def parent (u h d r n p : ℕ) :=
  p∈line u h d r ∧ n-p∈line u h d r ∧ p ≠ n-p ∧ Pair n p ∧ Mid n p

lemma seed_geometry (hs : source t u h d r w Q)
    (hp : p∈RowSpectrum.labels Q n) :
    parent u h d r n p ∧ ∀ e≤1, exact_pair n p e (w e) := by
  obtain ⟨hp,hp',hneq,heq⟩ := RowSpectrum.label_info hp
  obtain ⟨hp₁,hp₂,hp₃⟩ := hs p hp
  obtain ⟨hs₁,hs₂,hs₃⟩ := hs (n-p) hp'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp₂
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hs₂
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h₁
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp h₃
  refine ⟨⟨hp₁,hs₁,hneq,⟨by omega,h₂,h₄⟩,by unfold Mid;omega⟩,?_⟩
  intro e he
  obtain ⟨hx,hq,hw,ha,hb⟩ := distance_info (hp₃ e he)
  obtain ⟨_,_,hw',hc,hd⟩ := distance_info (hs₃ e he)
  unfold exact_pair plus minus
  dsimp only
  refine ⟨hw,hx,by omega,by omega,parent_mem.mpr ⟨⟨by omega,ha,?_⟩,by unfold Mid;omega⟩,
    parent_mem.mpr ⟨⟨by omega,hb,?_⟩,by unfold Mid;omega⟩⟩
  · rwa [show 2*(n+e)-(2*p+e+w e)=2*(n-p)+e-w e by omega]
  rwa [show 2*(n+e)-(2*p+e-w e)=2*(n-p)+e+w e by omega]

def pass (t n e x p : ℕ) :=
  plus p e x ∈ labels t (n+e) ∧ minus p e x ∈ labels t (n+e)

def pass_both (t n : ℕ) (w : ℕ → ℕ) (p : ℕ) :=
  ∀ e≤1, pass t n e (w e) p

lemma filtered_loss (h : ∀ p∈J, exact_pair n p e x) (t : ℕ) :
    J.card ≤ (J.filter (pass t n e x)).card + 2*(miss t (n+e)).card := by
  let U := J.filter fun p => plus p e x∉labels t (n+e)
  let V := J.filter fun p => minus p e x∉labels t (n+e)
  have hs : U.card ≤ (miss t (n+e)).card := by
    apply card_le_card_of_injOn (fun p => plus p e x)
    · intro p hp
      obtain ⟨hp,hn⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨(h p hp).2.2.2.2.1,hn⟩
    intro p _ q _ he
    dsimp only [plus] at he
    omega
  have ht : V.card ≤ (miss t (n+e)).card := by
    apply card_le_card_of_injOn (fun p => minus p e x)
    · intro p hp
      obtain ⟨hp,hn⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨(h p hp).2.2.2.2.2,hn⟩
    intro p hp q hq he
    have hp' := (h p (mem_filter.mp hp).1).1
    have hq' := (h q (mem_filter.mp hq).1).1
    dsimp only [minus] at he
    omega
  have hu : J ⊆ J.filter (pass t n e x) ∪ (U ∪ V) := by
    intro p hp
    simp only [mem_union,mem_filter,U,V,hp,true_and,pass]
    tauto
  have := (card_le_card hu).trans (card_union_le _ _)
  have := card_union_le U V
  omega

lemma both_loss (h : ∀ p∈J, ∀ e≤1, exact_pair n p e (w e)) (t : ℕ) :
    J.card ≤ (J.filter (pass_both t n w)).card + 2*(miss t n).card +
      2*(miss t (n+1)).card := by
  let J₀ := J.filter (pass t n 0 (w 0))
  have hu := filtered_loss (fun p hp => h p hp 0 (by decide)) t
  have hv := filtered_loss (J:=J₀)
    (fun p hp => h p (mem_filter.mp hp).1 1 (by decide)) t
  have hh : J₀.filter (pass t n 1 (w 1)) ⊆ J.filter (pass_both t n w) := by
    intro p hp
    obtain ⟨hp,h₁⟩ := mem_filter.mp hp
    obtain ⟨hp,h₀⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp,fun e he => ?_⟩
    interval_cases e
    · exact h₀
    exact h₁
  have := card_le_card hh
  change J.card ≤ J₀.card + 2*(miss t n).card at hu
  omega

#print axioms seed_geometry
#print axioms both_loss
end
end Barycenter.IntervalLaunch
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}

variable {w : ℕ → ℕ}

lemma salvage {T X Y Z K M L : ℝ} (hL : 2*K*M ≤ L)
    (hl : 0 ≤ L) (hk : 0 ≤ K) (hm : 0 < M) (hz : 0 ≤ Z)
    (hx : T ≤ K*L^a*X) (hy : X ≤ Y+Z) (ht : Z*L^(a+1) ≤ M*T) :
    T ≤ (2*K)*L^a*Y := by
  rw [pow_succ] at ht
  have hc : 2*K*L^a*Z ≤ T := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [ht,mul_le_mul_of_nonneg_left hL (show 0 ≤ Z*L^a by positivity)]
  linarith only [hx,hc,mul_le_mul_of_nonneg_left hy (show 0 ≤ K*L^a by positivity)]

lemma scaled_log (ht : 1 ≤ t) :
    log t ≤ log ((8*t:ℕ):ℝ) :=
  log_le_log (by positivity) (by exact_mod_cast (show t ≤ 8*t by omega))

lemma miss_bound (ht : 1 ≤ t) (hf : fit a v B C D (8*t) i) :
    ((miss (8*t) i).card:ℝ)*(log t)^a ≤ 80*t := by
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (log_natCast_nonneg t) (scaled_log ht) a)
    (Nat.cast_nonneg (α:=ℝ) (miss (8*t) i).card)).trans hf.2
  push_cast at hh
  linarith only [hh]

lemma label_mass (ht : 1 ≤ t) (hl : 1000000000000 ≤ log t)
    (hm : (t:ℝ) ≤ 536870912*(log t)^(4*b+12)*(J.card:ℝ))
    (h : ∀ p∈J, ∀ e≤1, exact_pair n p e (w e))
    (hf : ∀ e≤1, fit (4*b+12+1) v B C D (8*t) (n+e)) :
    (t:ℝ) ≤ 1073741824*(log t)^(4*b+12)*((J.filter (pass_both (8*t) n w)).card:ℝ) := by
  let X := miss (8*t) n
  let Y := miss (8*t) (n+1)
  let Z : ℝ := 2*(X.card:ℝ)+2*(Y.card:ℝ)
  have h₁ : (J.card:ℝ) ≤ ((J.filter (pass_both (8*t) n w)).card:ℝ) + Z := by
    unfold Z X Y
    rw [← add_assoc]
    exact_mod_cast both_loss h (8*t)
  have h₂ : Z*(log t)^(4*b+12+1) ≤ 320*t := by
    have hx : (X.card:ℝ)*(log t)^(4*b+12+1) ≤ 80*t := miss_bound ht (hf 0 (by decide))
    have hy := miss_bound ht (hf 1 (by decide))
    change (Y.card:ℝ)*(log t)^(4*b+12+1) ≤ 80*t at hy
    unfold Z
    linarith only [hx,hy]
  rw [show (1073741824:ℝ)=2*536870912 by norm_num]
  exact salvage (by linarith only [hl]) (log_natCast_nonneg _)
    (by norm_num) (by norm_num) (by unfold Z;positivity) hm h₁ h₂

def screen (U R : Finset ℕ) := R \ (U ∪ U.image Nat.pred)

lemma screen_ok {U R : Finset ℕ} (hn : n∈screen U R) (he : e ≤ 1) : n+e∉U := by
  have hu := (mem_sdiff.mp hn).2
  intro h
  interval_cases e
  · exact hu (mem_union_left _ h)
  exact hu (mem_union_right _ (mem_image.mpr ⟨n+1,h,rfl⟩))

lemma screen_mass {U R : Finset ℕ} (hl : 1000000000000 ≤ log t)
    (hu : (U.card:ℝ)*(log ((8*t:ℕ):ℝ))^(2*b+6+1) ≤ ((8*t:ℕ):ℝ))
    (ht : 1 ≤ t) (hm : (t:ℝ) ≤ 32768*(log t)^(2*b+6)*(R.card:ℝ)) :
    (t:ℝ) ≤ 65536*(log t)^(2*b+6)*((screen U R).card:ℝ) := by
  have h₁ : (R.card:ℝ) ≤ ((screen U R).card:ℝ) + 2*(U.card:ℝ) := by
    have h := card_le_card_sdiff_add_card (s:=R) (t:=U ∪ U.image Nat.pred)
    have h' := card_union_le U (U.image Nat.pred)
    have h'' : (U.image Nat.pred).card ≤ U.card := card_image_le
    exact_mod_cast (show R.card ≤ (screen U R).card + 2*U.card by unfold screen;omega)
  have h₂ : 2*(U.card:ℝ)*(log t)^(2*b+6+1) ≤ 16*t := by
    have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (log_natCast_nonneg t) (scaled_log ht) _)
      (Nat.cast_nonneg (α:=ℝ) U.card)).trans hu
    push_cast at h
    linarith only [h]
  rw [show (65536:ℝ)=2*32768 by norm_num]
  exact salvage (by linarith only [hl]) (log_natCast_nonneg _)
    (by norm_num) (by norm_num) (by positivity) hm h₁ h₂

#print axioms label_mass
#print axioms screen_mass
end
end Barycenter.IntervalLaunch

-- launchLink
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}

variable {w : ℕ → ℕ} {σ : Bits}

def first_step (t n p e x : ℕ) :=
  let m := 2*(n+e)
  let q := plus p e x
  let s := minus p e x
  exact_pair n p e x ∧ q∈labels t (n+e) ∧ s∈labels t (n+e) ∧
    m-q∈labels t (n+e) ∧ m-s∈labels t (n+e)

def trail (v t i : ℕ) (σ : Bits) :=
  ∀ p∈labels t i, ∀ μ : ℕ → Bool, ∀ k,
    let s := scale t k
    let n := 2*branch i σ k
    let m := 2*branch i σ (k+1)
    let x := Routes.run v t i p σ μ k
    let q := Routes.run v t i p σ μ (k+1)
    8*s ≤ n ∧ n < 10*s ∧ 262144 ≤ n ∧ Even n ∧
    m = 2*n+2*σ k ∧ σ k ≤ 1 ∧ Pair n x ∧ Mid n x ∧ Pair m q ∧ Mid m q ∧
      ∃ r : ℕ, r < m ∧ r.Prime ∧ q ≠ r ∧
        if μ k then
          (m-r).Prime ∧ (Nat.dist (q+r) (4*x+2*σ k):ℝ)*(log s)^v ≤ s+2*(log s)^v
        else Chen.Strict2 s (m-r) ∧ Nat.dist (q+r) (4*x+2*σ k) ≤ 2

def joint (v B C D t n : ℕ) :=
  ∀ M : Mask, allowed M B t → ∀ E : Bits, binary E →
    ∃ x : Bits, binary x ∧ ∀ σ : Bits, follows M x σ →
      Alignment.accurate M E σ ∧ ∀ τ : Bits, binary τ → changes t C D σ τ →
        ∀ e≤1, Routes.twoModes v C t (n+e) τ ∧ trail v t (n+e) τ

lemma shared (ht : 1 ≤ t) (hl : 4 ≤ log t) (h : Routes.alignedFour v B C D t n) :
    joint v B C D t n := by
  intro M hm E he
  obtain ⟨x,hx,hh⟩ := h M hm E he
  refine ⟨x,hx,fun σ hσ => ⟨(hh σ hσ).1,?_⟩⟩
  intro τ hτ hd e he'
  have hu : (Nat.dist n (n+e):ℝ) ≤ (log t)^C := by
    refine le_trans ?_ (one_le_pow₀ (by linarith only [hl]))
    exact_mod_cast (show Nat.dist n (n+e) ≤ 1 by unfold Nat.dist;omega)
  have hf := (hh σ hσ).2 τ hτ hd (n+e) hu
  exact ⟨hf,fun _ hp => Routes.switch_path ht hl hf hp⟩

lemma relay {x : ℕ} (hx : exact_pair n p e x) (hp : pass t n e x p) :
    first_step t n p e x :=
  ⟨hx,hp.1,hp.2,label_flip hp.1,label_flip hp.2⟩

lemma mirror {x : ℕ} (hs : source t u h d r w Q)
    (hp : p∈RowSpectrum.labels Q n) (he : e ≤ 1) (hx : w e=x)
    (hh : pass (8*t) n e x p) : first_step (8*t) n (n-p) e x := by
  subst x
  obtain ⟨hp₁,hp₂,hne,hplus⟩ := RowSpectrum.label_info hp
  have hv : n-p∈RowSpectrum.labels Q n := mem_image.mpr
    ⟨(n-p,p),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp₂,hp₁,hne.symm⟩,by dsimp only;omega⟩,rfl⟩
  have ht := (seed_geometry hs hp).2 e he
  have ht' := (seed_geometry hs hv).2 e he
  have hv₁ := ht.1
  have hv₂ := ht'.1
  apply relay ht'
  refine ⟨?_,?_⟩
  · have := label_flip hh.2
    rwa [show plus (n-p) e (w e) = 2*(n+e)-minus p e (w e) by unfold plus minus;omega]
  have := label_flip hh.1
  rwa [show minus (n-p) e (w e) = 2*(n+e)-plus p e (w e) by unfold plus minus;omega]

#print axioms shared
#print axioms mirror
end
end Barycenter.IntervalLaunch

-- launchFinal
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}

variable {w : ℕ → ℕ}

def assembly (b v B C D t u h d r n : ℕ) (w : ℕ → ℕ) :=
  262144 ≤ n ∧ Even n ∧ n ≡ 2*r [MOD d] ∧ joint v B C D (8*t) n ∧
    ∃ J : Finset ℕ, (t:ℝ) ≤ 1073741824*(log t)^(4*b+12)*(J.card:ℝ) ∧
      ∀ p∈J, parent u h d r n p ∧
        ∀ e≤1, first_step (8*t) n p e (w e) ∧ first_step (8*t) n (n-p) e (w e)

lemma concentrated (ht : 8192 ≤ t) (hl : 1000000000000 ≤ log t)
    (hu : 16*t ≤ u) (hu' : u+h ≤ 17*t) (hs : source t u h d r w Q)
    (hq : 2 ≤ Q.card) (he : (t:ℝ) ≤ 8192*(log t)^(2*b+6)*(Q.card:ℝ))
    (hn : n∈RowSpectrum.loaded Q u h)
    (hf : ∀ e≤1, fit (4*b+12+1) v B C D (8*t) (n+e)) :
    assembly b v B C D t u h d r n w := by
  obtain ⟨hn',hv⟩ := mem_filter.mp hn
  have hn'' := mem_Ioc.mp hn'
  let J := RowSpectrum.labels Q n
  have h₀ (p : ℕ) (hp : p∈J) := seed_geometry hs hp
  have hx : (t:ℝ) ≤ 536870912*(log t)^(4*b+12)*(J.card:ℝ) := by
    have hj : (Q.card:ℝ)^2 ≤ 8*t*(J.card:ℝ) := by
      exact_mod_cast hv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show h ≤ t by omega)))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (t:ℝ))
    rw [show 4*b+12=(2*b+6)*2 by omega,pow_mul]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,
      mul_le_mul_of_nonneg_left hj (sq_nonneg ((log t)^(2*b+6)))]
  have hj : 0 < J.card := by
    by_contra! h₁
    change Q.card^2 ≤ 8*h*J.card at hv
    rw [show J.card=0 by omega,mul_zero] at hv
    nlinarith only [hv,hq]
  obtain ⟨p,hp⟩ := card_pos.mp hj
  obtain ⟨hp₁,hp₂,_,⟨_,hp₃,hp₄⟩,_⟩ := (h₀ p hp).1
  have heq := (RowSpectrum.label_info hp).2.2.2
  have hodd := hp₃.odd_of_ne_two (by have := mem_Ioc.mp (mem_filter.mp hp₁).1;omega)
  have hodd' := hp₄.odd_of_ne_two (by have := mem_Ioc.mp (mem_filter.mp hp₂).1;omega)
  refine ⟨by omega,?_,?_,
    shared (by omega) ((by linarith only [hl] : 4 ≤ log t).trans (scaled_log (by omega)))
      (hf 0 (by decide)).1,
    J.filter (pass_both (8*t) n w),label_mass (by omega) hl hx (fun p hp => (h₀ p hp).2) hf,?_⟩
  · exact heq ▸ hodd.add_odd hodd'
  · have hm := ((mem_filter.mp hp₁).2.2).add ((mem_filter.mp hp₂).2.2)
    rwa [heq,← two_mul] at hm
  intro i hi
  obtain ⟨hi,hpass⟩ := mem_filter.mp hi
  obtain ⟨hpi,hex⟩ := h₀ i hi
  exact ⟨hpi,fun e he' =>
    ⟨relay (hex e he') (hpass e he'),mirror hs hi he' rfl (hpass e he')⟩⟩

lemma launch_from_seed (b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      ∀ (w : ℕ → ℕ) (Q : Finset ℕ), source t u h d r w Q →
      (t:ℝ) ≤ 8192*(log t)^(2*b+6)*(Q.card:ℝ) →
      ∃ R ⊆ Ioc (2*u) (2*u+2*h),
        (t:ℝ) ≤ 65536*(log t)^(2*b+6)*(R.card:ℝ) ∧
        ∀ n∈R, assembly b v B C D t u h d r n w := by
  let a := 4*b+12+1
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((trouble_sparse a v B C D (2*b+6+1)).and (fit_event a v B C D (by unfold a;omega)))
  filter_upwards [Twin.slow (2*b+6+1),log_event 1000000000000,
    eventually_ge_atTop (N+8192)] with t hs hl ht u h d r hu hu' w Q hq he
  obtain ⟨htr,hfit⟩ := hN (8*t) (by omega)
  rw [pow_one] at htr
  have hp : 0 < log t := by linarith only [hl]
  have hk : 2 ≤ Q.card := by
    rw [pow_succ] at hs
    have hh₀ : log t ≤ 8192*(Q.card:ℝ) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (log t)^(2*b+6))
      linarith only [hs,he]
    exact_mod_cast (show (2:ℝ) ≤ Q.card by linarith only [hl,hh₀])
  have hsub : Q ⊆ Ioc u (u+h) := fun p h₀ => (mem_filter.mp (hq p h₀).1).1
  have hh' : 0 < h := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < Q.card by omega)
    have := mem_Ioc.mp (hsub hp)
    omega
  have hg := RowSpectrum.loaded_card hh' hsub hk
  have hr : (t:ℝ) ≤ 32768*(log t)^(2*b+6)*((RowSpectrum.loaded Q u h).card:ℝ) := by
    have h₀ : (Q.card:ℝ) ≤ 4*((RowSpectrum.loaded Q u h).card:ℝ) := by exact_mod_cast hg
    linarith only [he,mul_le_mul_of_nonneg_left h₀ (pow_nonneg hp.le (2*b+6))]
  refine ⟨screen (trouble a v B C D (8*t)) (RowSpectrum.loaded Q u h),
    sdiff_subset.trans (filter_subset _ _),screen_mass hl htr (by omega) hr,?_⟩
  intro n hn
  have hm := (mem_sdiff.mp hn).1
  have h₀ := mem_Ioc.mp (mem_filter.mp hm).1
  exact concentrated (by omega) hl hu hu' hq hk he hm (fun e he' =>
    hfit _ (mem_Ico.mpr ⟨by omega,by omega⟩) (screen_ok hn he'))

theorem interval_launch (b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
      ∃ w : ℕ → ℕ, ∃ R ⊆ Ioc (2*u) (2*u+2*h),
        (t:ℝ) ≤ 65536*(log t)^(2*b+6)*(R.card:ℝ) ∧
        ∀ n∈R, assembly b v B C D t u h d r n w := by
  filter_upwards [seeds b,launch_from_seed b v B C D] with t hs hl u h d r hu hu' hh hd hd' hc
  obtain ⟨w,Q,hq,he⟩ := hs u h d r hu hu' hh hd hd' hc
  exact ⟨w,hl u h d r hu hu' w Q hq he⟩

#print axioms launch_from_seed
#print axioms concentrated
#print axioms interval_launch
end
end Barycenter.IntervalLaunch
