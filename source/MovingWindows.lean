-- Exact partners on both sides of nearly every prime, uniformly in the chosen window.
-- Partial result for L-goldbach-gn11-central-barycenter. See MOVING-WINDOWS.md.
-- Extends LocalPartners by separating the two directions of the same symmetric relation.
import LocalPartners

-- frontProof
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}

variable {dir : Bool}

def before (dir : Bool) (p s : ℕ) := if dir then p ≤ s else s ≤ p
def side (dir : Bool) (P : Finset ℕ) (p : ℕ) := P.filter (before dir p)

def lateral (dir : Bool) (t : ℕ) (P : Finset ℕ) :=
  ∑ p∈P, degree t (side dir P p) p

lemma oriented (dir : Bool) (P : Finset ℕ) (t : ℕ) : edges t P ≤ 2*lateral dir t P := by
  let R (p s : ℕ) := before dir p s ∧ related t p s
  have h (p : ℕ) :
      degree t P p ≤ ((P.filter (R p)).card:ℝ)+
        ((P.filter (fun s => R s p)).card:ℝ) := by
    have hs : P.filter (related t p) ⊆ P.filter (R p) ∪ P.filter (fun s => R s p) := by
      intro s hs
      obtain ⟨hs,hr⟩ := mem_filter.mp hs
      by_cases hps : before dir p s
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,hps,hr⟩)
      have hsp : before dir s p := by
        cases dir <;> simp [before] at hps ⊢ <;> omega
      exact mem_union_right _ (mem_filter.mpr ⟨hs,hsp,(symmetric t p s).mp hr⟩)
    unfold degree
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hx := sum_le_sum (s:=P) fun p _ => h p
  have ht : (∑ p∈P, ((P.filter (R p)).card:ℝ)) =
      ∑ p∈P, ((P.filter (fun s => R s p)).card:ℝ) := by
    simp_rw [←sum_boole]
    rw [sum_comm]
  rw [sum_add_distrib,←ht,←two_mul] at hx
  unfold lateral degree side
  simp_rw [filter_filter]
  exact hx

lemma lateral_small (ht : 8192 ≤ t) (hl : 0 < log t) (hp : P ⊆ rich t)
    (h : ∀ p∈P, 67108864*(log t)^(a+9)*degree t (side dir P p) p ≤ t) :
    (P.card:ℝ)*(log t)^(a+1) ≤ t := by
  have hh := sum_le_sum (s:=P) h
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
  change 67108864*(log t)^(a+9)*lateral dir t P ≤ _ at hh
  apply pruned_bound ht hl hp
  linarith only [hh,mul_le_mul_of_nonneg_left (oriented dir P t)
    (show 0 ≤ 67108864*(log t)^(a+9) by positivity)]

#print axioms oriented
#print axioms lateral_small
end
end Barycenter.PartnerCore
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}

variable {dir : Bool}

def side_good (dir : Bool) (a t : ℕ) (P : Finset ℕ) (p : ℕ) :=
  (t:ℝ) ≤ 67108864*(log t)^(a+9)*degree t (side dir P p) p

def low (dir : Bool) (a t : ℕ) (P : Finset ℕ) := P.filter fun p => ¬side_good dir a t P p

lemma low_bound (ht : 8192 ≤ t) (hl : 0<log t) (hp : P⊆rich t) (a : ℕ) (dir : Bool) :
    ((low dir a t P).card:ℝ)*(log t)^(a+1) ≤ t := by
  apply lateral_small (dir:=dir) ht hl ((filter_subset _ _).trans hp)
  intro p hx
  have hs : side dir (low dir a t P) p ⊆ side dir P p :=
    filter_subset_filter _ (filter_subset _ _)
  exact (mul_le_mul_of_nonneg_left (degree_mono t p hs)
    (show 0 ≤ 67108864*(log t)^(a+9) by positivity)).trans
      (lt_of_not_ge (mem_filter.mp hx).2).le

def both_low (a t : ℕ) (P : Finset ℕ) := low true a t P ∪ low false a t P

lemma both_low_bound (ht : 8192 ≤ t) (hl : 2 ≤ log t) (hp : P⊆rich t) (a : ℕ) :
    ((both_low (a+1) t P).card:ℝ)*(log t)^(a+1) ≤ t := by
  have hl' : 0 < log t := by linarith only [hl]
  have hh : ((both_low (a+1) t P).card:ℝ) ≤ ((low true (a+1) t P).card:ℝ)+
      ((low false (a+1) t P).card:ℝ) := by exact_mod_cast card_union_le _ _
  have h₁ := mul_le_mul_of_nonneg_right hh (pow_nonneg hl'.le (a+1+1))
  have h₂ := low_bound ht hl' hp (a+1) true
  have h₃ := low_bound ht hl' hp (a+1) false
  rw [pow_succ] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hl
    (show 0 ≤ ((both_low (a+1) t P).card:ℝ)*(log t)^(a+1) by positivity)]

def side_test (a b t : ℕ) (U : Finset ℕ) (z : key) :=
  both_low (a+(3*b+1)+1) t (U ∩ strip b t z)

lemma side_test_small (ht : 8192 ≤ t) (hl : 144 ≤ log t)
    (hU : P ⊆ rich t) (a b : ℕ) :
    (((requests b t).biUnion (side_test a b t P)).card:ℝ)*(log t)^(a+1) ≤ t := by
  apply covered_bound (by linarith only [hl]) (requests_size b hl) _ (Subset.refl _)
  intro z _
  exact both_low_bound ht (by linarith only [hl]) (inter_subset_left.trans hU) _

lemma selected_direction (ht : 1 ≤ t)
    (hp : P ⊆ slice t) (hx : p∈P \ (requests b t).biUnion (side_test a b t P))
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ (log t)^b) (dir : Bool) :
    side_good dir (a+(3*b+1)+1) t (P ∩ strip b t (keyOf b t p d)) p := by
  obtain ⟨hx,hf⟩ := mem_sdiff.mp hx
  obtain ⟨h₁,h₂⟩ := request_ok ht (hp hx) hd hD
  by_contra hn
  apply hf
  apply mem_biUnion.mpr
  refine ⟨keyOf b t p d,h₁,?_⟩
  cases dir
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx,h₂⟩,hn⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx,h₂⟩,hn⟩)

#print axioms side_test_small
#print axioms selected_direction
end
end Barycenter.PartnerCore

-- frontResult
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


def on_side (a b v B C D t p d : ℕ) (P : Finset ℕ) (dir : Bool) :=
  ∃ S ⊆ P, (t:ℝ) ≤ 134217728*(log t)^(a+3*b+11)*(S.card:ℝ) ∧
    ∀ s∈S, (if dir then p < s else s < p) ∧ nearby b v B C D t p s d

def bilateral (a b v B C D t : ℕ) (P Q : Finset ℕ) :=
  ∀ p∈Q, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (log t)^b →
    ∀ dir : Bool, on_side a b v B C D t p d P dir

lemma exact_side (ht : 8192 ≤ t) (hl : 1000000000000 ≤ log t)
    (hu : ∀ p, ((hidden (trouble 9 v B C D (8*t)) p).card:ℝ)*
      (log t)^(a+(3*b+1)+1+9+1) ≤ 17*t)
    (hf : ∀ i∈block (8*t), i∉trouble 9 v B C D (8*t) → fit 9 v B C D (8*t) i)
    (hp : P ⊆ slice t) (hx : p∈P \ (requests b t).biUnion (side_test a b t P))
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ (log t)^b) (dir : Bool) :
    on_side a b v B C D t p d P dir := by
  let Q := side dir (P ∩ strip b t (keyOf b t p d)) p
  let U := trouble 9 v B C D (8*t)
  have hq : (t:ℝ) ≤ 67108864*(log t)^(a+(3*b+1)+1+9)*degree t Q p :=
    selected_direction (by omega) hp hx hd hD dir
  have hs := enough_partners hl hq (hu p)
  rw [show a+(3*b+1)+1+9=a+3*b+11 by omega] at hs
  have hh : Q ⊆ P := (filter_subset _ _).trans inter_subset_left
  refine ⟨Q.filter (related t p) \ hidden U p,
    sdiff_subset.trans ((filter_subset _ _).trans hh),hs,?_⟩
  intro s h
  obtain ⟨hs',hn⟩ := mem_sdiff.mp h
  obtain ⟨hs',hr⟩ := mem_filter.mp hs'
  have hc := connect ht hl (hp (mem_sdiff.mp hx).1) (hp (hh hs')) hr hf hn
  obtain ⟨hs₀,hpers⟩ := mem_filter.mp hs'
  have hne := hc.1
  refine ⟨?_,nearby_of (by omega) (mem_inter.mp hs₀).2 hc⟩
  cases dir <;> simp [before] at hpers ⊢ <;> omega

theorem two_sides (a b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ P ⊆ slice t, ∃ Q ⊆ P,
      ((P \ Q).card:ℝ)*(log t)^a ≤ t ∧ bilateral a b v B C D t P Q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (fit_event 9 v B C D (by decide))
  filter_upwards [RowSpectrum.rare_loss (a+1),hidden_budget (a+(3*b+1)+1) v B C D,
    eventually_ge_atTop (N+8192),log_event 1000000000000] with t hs hU ht hl P hp
  have hl' : 0 < log t := by linarith only [hl]
  let U := P ∩ rich t
  let V := (requests b t).biUnion (side_test a b t U)
  have hV : (V.card:ℝ)*(log t)^(a+1) ≤ t :=
    side_test_small (by omega) (by linarith only [hl]) inter_subset_right a b
  have hu : (P \ rich t).card ≤ (scarce (48*t)).card :=
    (card_le_card (sdiff_subset_sdiff hp (Subset.refl _))).trans (RowSpectrum.lost_card (by omega))
  have hx : P \ (U \ V) ⊆ (P \ rich t) ∪ V := by
    intro p h
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp h
    by_cases hm : p∈rich t
    · exact mem_union_right _ (Classical.byContradiction fun h => hp₂
        (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp₁,hm⟩,h⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp₁,hm⟩)
  have hw : ((P \ (U \ V)).card:ℝ) ≤ ((scarce (48*t)).card:ℝ) + (V.card:ℝ) := by
    exact_mod_cast (card_le_card hx).trans ((card_union_le _ _).trans (Nat.add_le_add_right hu _))
  refine ⟨U \ V,sdiff_subset.trans inter_subset_left,?_,?_⟩
  · have h₁ := mul_le_mul_of_nonneg_right hw (pow_nonneg hl'.le (a+1))
    have h₂ := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ ((P \ (U \ V)).card:ℝ)*(log t)^a by positivity)
    rw [pow_succ] at h₁ hs hV
    linarith only [hs,hV,h₁,h₂,Nat.cast_nonneg (α:=ℝ) t]
  intro p hx' d hd hD dir
  obtain ⟨S,hS,h₁,h₂⟩ := exact_side (by omega) hl hU (hN _ (by omega))
    (show U ⊆ slice t from inter_subset_left.trans hp) hx' hd hD dir
  exact ⟨S,hS.trans inter_subset_left,h₁,h₂⟩

#print axioms exact_side
#print axioms two_sides
end
end Barycenter.PartnerCore

-- frontWindow
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


lemma inside_half (hl : 2 ≤ log t) (hh : (t:ℝ) ≤ h*(log t)^b)
    (hx : (Nat.dist p s:ℝ)*(log t)^(b+1) < t) : 2*Nat.dist p s < h := by
  rw [pow_succ] at hx
  have hy := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (Nat.dist p s:ℝ)*(log t)^b by positivity)
  have hz : 2*(Nat.dist p s:ℝ)*(log t)^b < (h:ℝ)*(log t)^b := by
    linarith only [hx,hy,hh]
  exact_mod_cast (lt_of_mul_lt_mul_right hz (pow_nonneg (log_natCast_nonneg _) b))

def all_windows (a b v B C D t : ℕ) (P Q : Finset ℕ) :=
  ∀ p∈Q, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (log t)^b →
    ∀ u h : ℕ, u ≤ p → p ≤ u+h → (t:ℝ) ≤ h*(log t)^b →
      ∃ S ⊆ P ∩ Icc u (u+h), (t:ℝ) ≤ 134217728*(log t)^(a+3*b+14)*(S.card:ℝ) ∧
        ∀ s∈S, nearby (b+1) v B C D t p s d

lemma all_windows_of (hl : 2 ≤ log t) (hb : bilateral a (b+1) v B C D t P Q) :
    all_windows a b v B C D t P Q := by
  intro p hp d hd hD u h hu hu' hh
  have hD' : (d:ℝ) ≤ (log t)^(b+1) :=
    hD.trans (pow_le_pow_right₀ (by linarith only [hl]) (Nat.le_succ _))
  let dir := decide (2*p ≤ 2*u+h)
  obtain ⟨S,hS,hs,hz⟩ := hb p hp d hd hD' dir
  rw [show a+3*(b+1)+11=a+3*b+14 by omega] at hs
  refine ⟨S,?_,hs,fun s hi => (hz s hi).2⟩
  intro s hi
  obtain ⟨he,hn⟩ := hz s hi
  have hd' := inside_half hl hh hn.2.1
  unfold Nat.dist at hd'
  simp only [dir,decide_eq_true_eq] at he
  apply mem_inter.mpr
  refine ⟨hS hi,mem_Icc.mpr ?_⟩
  split at he <;> omega

theorem moving_windows (a b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ P ⊆ slice t, ∃ Q ⊆ P,
      ((P \ Q).card:ℝ)*(log t)^a ≤ t ∧
      bilateral a (b+1) v B C D t P Q ∧ all_windows a b v B C D t P Q := by
  filter_upwards [two_sides a (b+1) v B C D,log_event 2] with t ht hl P hp
  obtain ⟨Q,hQ,hs,hq⟩ := ht P hp
  exact ⟨Q,hQ,hs,hq,all_windows_of hl hq⟩

theorem all_primes (a b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ Q ⊆ slice t,
      ((slice t \ Q).card:ℝ)*(log t)^a ≤ (slice t).card ∧
      bilateral (a+2) (b+1) v B C D t (slice t) Q ∧
      all_windows (a+2) b v B C D t (slice t) Q := by
  filter_upwards [moving_windows (a+2) b v B C D,RowSpectrum.long_count 0,log_event 1]
    with t hc hh hl
  obtain ⟨Q,hQ,hs,hq⟩ := hc (slice t) (Subset.refl _)
  have he : line (16*t) t 1 0 = slice t := by
    ext p
    simp only [RowsPrime.line,Diagonal.slice,mem_filter,mem_Ioc,
      show 16*t+t=17*t by omega,Nat.ModEq,Nat.mod_one,and_true]
  have hm := hh (16*t) t 1 0 (by omega) (by omega) (by simp) (by decide)
    (by simp) (by decide)
  rw [he] at hm
  rw [pow_add,←mul_assoc] at hs
  have hp : 0<log t := by linarith only [hl]
  exact ⟨Q,hQ,le_of_mul_le_mul_right (hs.trans hm) (by positivity),hq⟩

#print axioms all_windows_of
#print axioms moving_windows
#print axioms all_primes
end
end Barycenter.PartnerCore
