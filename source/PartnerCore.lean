-- Exact four-prime transfer with many partners inside each surviving set.
-- Partial result for L-goldbach-gn11-central-barycenter. See PARTNER-CORE.md.
-- Uses the paired distances, label bounds and permanent continuation in IntervalOffsets.
import IntervalOffsets

-- partnerProof
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


def shared_set (t p s : ℕ) := rectangle (48*t) p ∩ rectangle (48*t) s

def density (t : ℕ) : ℝ := 2*(weight t)^2

def related (t p s : ℕ) :=
  ((offsets t).card:ℝ) ≤ density t*((shared_set t p s).card:ℝ)

lemma symmetric (t p s : ℕ) : related t p s ↔ related t s p := by
  unfold related shared_set
  rw [inter_comm]

lemma shared_range (t p s : ℕ) : shared_set t p s ⊆ offsets t := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_inter.mp hz).1
  have := distance_info h₁
  have := distance_info h₂
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩

lemma square_count (t : ℕ) (P : Finset ℕ) :
    ∑ p∈P, ∑ s∈P, ((shared_set t p s).card:ℝ) =
      ∑ z∈offsets t, ((group t P z).card:ℝ)^2 := by
  let f (p : ℕ) (z : ℕ × ℕ) : ℝ := if z∈rectangle (48*t) p then 1 else 0
  have he (p s : ℕ) :
      ((shared_set t p s).card:ℝ) = ∑ z∈offsets t, f p z * f s z := by
    have hg : (offsets t).filter (fun z => z∈shared_set t p s) = shared_set t p s :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (shared_range t p s))
    calc
      _ = (((offsets t).filter (fun z => z∈shared_set t p s)).card:ℝ) := by rw [hg]
      _ = _ := by
        rw [← sum_boole]
        apply sum_congr rfl
        intro z _
        simp only [shared_set,mem_inter,f]
        by_cases hx : z∈rectangle (48*t) p <;> by_cases hy : z∈rectangle (48*t) s <;> simp [hx,hy]
  have hf (z : ℕ × ℕ) : ((group t P z).card:ℝ) = ∑ p∈P,f p z := by
    rw [group,←sum_boole]
  simp_rw [he,hf,sq,mul_sum,sum_mul]
  rw [sum_comm (s:=offsets t)]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma shared_mean (ht : 1 ≤ t) (hp : P ⊆ rich t) :
    ((P.card:ℝ)^2)*((offsets t).card:ℝ) ≤
      (weight t)^2 * ∑ p∈P, ∑ s∈P, ((shared_set t p s).card:ℝ) := by
  rw [square_count]
  have hh := sum_le_sum (s:=P) (fun p h => weights t (hp h))
  rw [sum_const,nsmul_eq_mul,←mul_sum,←group_total] at hh
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  have hg := sq_sum_le_card_mul_sum_sq (s:=offsets t)
    (f:=fun z => ((group t P z).card:ℝ))
  have hn : (0:ℝ) < (offsets t).card := by
    rw [offsets,card_product,card_range]
    positivity
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs,mul_le_mul_of_nonneg_left hg (sq_nonneg (weight t))]

#print axioms square_count
#print axioms shared_mean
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


def degree (t : ℕ) (P : Finset ℕ) (p : ℕ) : ℝ := (P.filter (related t p)).card
def edges (t : ℕ) (P : Finset ℕ) := ∑ p∈P, degree t P p

lemma degree_mono (t p : ℕ) (hs : Q ⊆ P) : degree t Q p ≤ degree t P p :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))

lemma edge_add (hp : p∉Q) (t : ℕ) :
    edges t (insert p Q) ≤ edges t Q + 2*degree t (insert p Q) p := by
  have he (q : ℕ) : degree t (insert p Q) q =
      degree t Q q + if related t p q then 1 else 0 := by
    by_cases hh : related t q p
    · have h := (symmetric t q p).mp hh
      simp [degree,filter_insert,h,hh,hp]
    have h := mt (symmetric t p q).mp hh
    simp [degree,filter_insert,h,hh]
  have hs : ∑ q∈Q, degree t (insert p Q) q = edges t Q + degree t Q p := by
    rw [sum_congr rfl (fun q _ => he q),sum_add_distrib,sum_boole]
    rfl
  have hd := degree_mono t p (subset_insert p Q)
  rw [edges,sum_insert hp,hs]
  linarith only [hd]

theorem prune (P : Finset ℕ) (t : ℕ) {T K : ℝ} (hk : 0 ≤ K) :
    ∃ Q ⊆ P, (∀ p∈Q, T ≤ K*degree t Q p) ∧ K*edges t (P \ Q) ≤ 2*T*((P \ Q).card:ℝ) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hh : ∀ p∈P, T ≤ K*degree t P p
    · exact ⟨P,Subset.refl _,hh,by simp [edges]⟩
    push Not at hh
    obtain ⟨p,hp,h⟩ := hh
    obtain ⟨Q,hQ,hq,he⟩ := ih (P.erase p) (erase_ssubset hp)
    let E := (P.erase p) \ Q
    have hn : p∉E := fun h => notMem_erase _ _ (mem_sdiff.mp h).1
    have hv : p∉Q := fun h => notMem_erase _ _ (hQ h)
    have hf : P \ Q = insert p E := by
      ext q
      by_cases hu : q=p
      · subst q; simp [hp,hv]
      simp [E,hu]
    have hs : insert p E ⊆ P := insert_subset hp (sdiff_subset.trans (erase_subset _ _))
    have hp' := (mul_le_mul_of_nonneg_left (degree_mono t p hs) hk).trans h.le
    have hg := mul_le_mul_of_nonneg_left (edge_add hn t) hk
    refine ⟨Q,hQ.trans (erase_subset _ _),hq,?_⟩
    rw [hf,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    change K*edges t E ≤ 2*T*(E.card:ℝ) at he
    linarith only [hg,hp',he]

#print axioms edge_add
#print axioms prune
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


lemma density_bound (ht : 8192 ≤ t) :
    density t ≤ 33554432*(log t)^8 := by
  have hh := pow_le_pow_left₀ (show 0 ≤ weight t by unfold weight;positivity)
    (weight_limit ht) 2
  unfold density
  linarith only [hh]

lemma charge_bound (t p s : ℕ) :
    density t*((shared_set t p s).card:ℝ) ≤ ((offsets t).card:ℝ) +
      if related t p s then density t*((offsets t).card:ℝ) else 0 := by
  split
  · have hp : 0 ≤ density t := by unfold density;positivity
    have hx : ((shared_set t p s).card:ℝ) ≤ (offsets t).card :=
      Nat.cast_le.mpr (card_le_card (shared_range t p s))
    linarith only [mul_le_mul_of_nonneg_left hx hp,Nat.cast_nonneg (α:=ℝ) (offsets t).card]
  next h => rw [add_zero]; exact (lt_of_not_ge h).le

lemma total_bound (t : ℕ) (P : Finset ℕ) :
    density t*(∑ p∈P, ∑ s∈P, ((shared_set t p s).card:ℝ)) ≤
      (P.card:ℝ)^2*((offsets t).card:ℝ) +
        edges t P*(density t*((offsets t).card:ℝ)) := by
  have hh (p : ℕ) :
      density t*(∑ s∈P, ((shared_set t p s).card:ℝ)) ≤
        (P.card:ℝ)*((offsets t).card:ℝ) +
          degree t P p*(density t*((offsets t).card:ℝ)) := by
    have h := sum_le_sum (s:=P) fun s _ => charge_bound t p s
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at h
    exact h
  have hs := sum_le_sum (s:=P) (fun p _ => hh p)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,←mul_assoc,←sq] at hs
  exact hs

lemma hereditary (ht : 8192 ≤ t) (hp : P ⊆ rich t) :
    (P.card:ℝ)^2 ≤ 33554432*(log t)^8*edges t P := by
  have hn : (0:ℝ) < (offsets t).card := by
    rw [offsets,card_product,card_range]
    positivity
  have h₁ := shared_mean (by omega : 1≤t) hp
  have h₂ := total_bound t P
  have h₃ : 0 ≤ edges t P := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h₄ : (P.card:ℝ)^2 ≤ density t*edges t P := by
    unfold density at h₂ ⊢
    apply le_of_mul_le_mul_left _ hn
    linarith only [h₁,h₂]
  exact h₄.trans (mul_le_mul_of_nonneg_right (density_bound ht) h₃)

lemma pruned_bound (ht : 8192 ≤ t) (hl : 0 < log t) (hp : P ⊆ rich t)
    (he : 67108864*(log t)^(a+9)*edges t P ≤ 2*t*(P.card:ℝ)) :
    (P.card:ℝ)*(log t)^(a+1) ≤ t := by
  rcases eq_or_ne P ∅ with rfl|h
  · simp
  have hh : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have hs := mul_le_mul_of_nonneg_right (hereditary ht hp) (pow_nonneg hl.le (a+1))
  rw [show a+9=8+(a+1) by omega,pow_add] at he
  apply le_of_mul_le_mul_left _ hh
  linarith only [he,hs]

theorem core (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ P ⊆ slice t, ∃ Q ⊆ P, Q ⊆ rich t ∧
      ((P \ Q).card:ℝ)*(log t)^a ≤ t ∧
      ∀ p∈Q, (t:ℝ) ≤ 67108864*(log t)^(a+9)*degree t Q p := by
  filter_upwards [eventually_ge_atTop 8192,log_event 2,RowSpectrum.rare_loss (a+1)]
    with t ht hl hs P hp
  have hl' : 0 < log t := by linarith only [hl]
  let U := P ∩ rich t
  obtain ⟨Q,hQ,hq,he⟩ := prune U t (T:=(t:ℝ))
    (show 0 ≤ 67108864*(log t)^(a+9) by positivity)
  have hz := pruned_bound ht hl' (show U \ Q ⊆ rich t from sdiff_subset.trans inter_subset_right) he
  have hu : (P \ rich t).card ≤ (scarce (48*t)).card :=
    (card_le_card (sdiff_subset_sdiff hp (Subset.refl _))).trans (RowSpectrum.lost_card (by omega))
  have hx : P \ Q ⊆ (P \ rich t) ∪ (U \ Q) := by
    intro p h
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp h
    by_cases hx : p∈rich t
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp₁,hx⟩,hp₂⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp₁,hx⟩)
  have hw : ((P \ Q).card:ℝ) ≤ ((scarce (48*t)).card:ℝ) + ((U \ Q).card:ℝ) := by
    exact_mod_cast (card_le_card hx).trans ((card_union_le _ _).trans (Nat.add_le_add_right hu _))
  refine ⟨Q,hQ.trans inter_subset_left,hQ.trans inter_subset_right,?_,hq⟩
  have h₁ := mul_le_mul_of_nonneg_right hw (pow_nonneg hl'.le (a+1))
  have h₂ := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ ((P \ Q).card:ℝ)*(log t)^a by positivity)
  rw [pow_succ] at h₁ hs hz
  linarith only [hs,hz,h₁,h₂,Nat.cast_nonneg (α:=ℝ) t]

#print axioms hereditary
#print axioms core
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


def candidates (t p s e : ℕ) :=
  distances (48*t) p e ∩ distances (48*t) s e

lemma project (t p s : ℕ) (he : e ≤ 1) :
    (shared_set t p s).card ≤ (48*t)*(candidates t p s e).card := by
  have hs : (shared_set t p s).image (fun z => lookup z e) ⊆ candidates t p s e := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_product.mp h₂
    interval_cases e
    · exact mem_inter.mpr ⟨h₃,h₅⟩
    exact mem_inter.mpr ⟨h₄,h₆⟩
  exact (coordinate (shared_range t p s) he).trans (Nat.mul_le_mul_left _ (card_le_card hs))

lemma candidates_lower (ht : 8192 ≤ t) (hr : related t p s) (he : e ≤ 1) :
    (t:ℝ) ≤ 1048576*(log t)^8*((candidates t p s e).card:ℝ) := by
  have hc : ((shared_set t p s).card:ℝ) ≤ 48*t*((candidates t p s e).card:ℝ) := by
    exact_mod_cast project t p s he
  have hp : 0 ≤ density t := by unfold density;positivity
  have hs := (show ((offsets t).card:ℝ) ≤ _ from hr).trans
    (mul_le_mul (density_bound ht) hc (Nat.cast_nonneg _) (by positivity))
  rw [offsets,card_product,card_range,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hs
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ) by positivity)
  linarith only [hs,sq_nonneg (t:ℝ)]

lemma geometry (hp : p∈slice t) (hs : s∈slice t) (he : e ≤ 1)
    (hx : x∈candidates t p s e) : exact_pair (p+s) p e x := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  obtain ⟨hv,hq,hw,ha,hb⟩ := distance_info (mem_inter.mp hx).1
  obtain ⟨_,_,hw',hc,hd⟩ := distance_info (mem_inter.mp hx).2
  unfold exact_pair plus minus
  dsimp only
  refine ⟨hw,hv,by omega,by omega,parent_mem.mpr ⟨⟨by omega,ha,?_⟩,by unfold Mid;omega⟩,
    parent_mem.mpr ⟨⟨by omega,hb,?_⟩,by unfold Mid;omega⟩⟩
  · rwa [show 2*(p+s+e)-(2*p+e+x)=2*s+e-x by omega]
  rwa [show 2*(p+s+e)-(2*p+e-x)=2*s+e+x by omega]

def working (t p s e : ℕ) :=
  (candidates t p s e).filter fun x => pass (8*t) (p+s) e x p

lemma working_mirror (hp : p∈slice t) (hs : s∈slice t) (he : e ≤ 1)
    (hx : x∈working t p s e) :
    first_step (8*t) (p+s) p e x ∧ first_step (8*t) (p+s) s e x := by
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  have ht := geometry hp hs he hx
  have hm := geometry hs hp he (mem_inter.mpr (mem_inter.mp hx).symm)
  rw [add_comm s p] at hm
  have h₁ := ht.1
  have h₂ := hm.1
  refine ⟨relay ht hh,relay hm ⟨?_,?_⟩⟩
  · have := label_flip hh.2
    rwa [show plus s e x = 2*(p+s+e)-minus p e x by unfold plus minus;omega]
  have := label_flip hh.1
  rwa [show minus s e x = 2*(p+s+e)-plus p e x by unfold plus minus;omega]

lemma working_cost (hp : p∈slice t) (hs : s∈slice t) (he : e ≤ 1) :
    (candidates t p s e).card ≤ (working t p s e).card + 2*(miss (8*t) (p+s+e)).card := by
  let G := candidates t p s e
  let U := G.filter fun x => plus p e x∉labels (8*t) (p+s+e)
  let V := G.filter fun x => minus p e x∉labels (8*t) (p+s+e)
  have h (x) (hx : x∈G) := geometry hp hs he hx
  have h₁ : U.card ≤ (miss (8*t) (p+s+e)).card := by
    apply card_le_card_of_injOn (plus p e)
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨(h x hx).2.2.2.2.1,hn⟩
    intro x _ y _ hz
    unfold plus at hz
    omega
  have h₂ : V.card ≤ (miss (8*t) (p+s+e)).card := by
    apply card_le_card_of_injOn (minus p e)
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨(h x hx).2.2.2.2.2,hn⟩
    intro x hx y hy hz
    have ha := (h x (mem_filter.mp hx).1).1
    have hb := (h y (mem_filter.mp hy).1).1
    unfold minus at hz
    omega
  have hu : G ⊆ working t p s e ∪ (U ∪ V) := by
    intro x hx
    by_cases h₃ : plus p e x∈labels (8*t) (p+s+e)
    · by_cases h₄ : minus p e x∈labels (8*t) (p+s+e)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h₃,h₄⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,h₄⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,h₃⟩))
  have := (card_le_card hu).trans (card_union_le _ _)
  have := card_union_le U V
  change G.card ≤ _
  omega

#print axioms candidates_lower
#print axioms working_mirror
#print axioms working_cost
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


lemma working_lower (ht : 8192 ≤ t) (hl : 1000000000000 ≤ log t)
    (hp : p∈slice t) (hs : s∈slice t) (hr : related t p s) (he : e ≤ 1)
    (hf : fit 9 v B C D (8*t) (p+s+e)) :
    (t:ℝ) ≤ 2097152*(log t)^8*((working t p s e).card:ℝ) := by
  have h₁ : ((candidates t p s e).card:ℝ) ≤ ((working t p s e).card:ℝ) +
      2*((miss (8*t) (p+s+e)).card:ℝ) := by exact_mod_cast working_cost hp hs he
  have h₂ : 2*((miss (8*t) (p+s+e)).card:ℝ)*(log t)^(8+1) ≤ 160*t := by
    rw [show (8+1:ℕ)=9 by decide]
    linarith only [miss_bound (by omega : 1≤t) hf]
  rw [show (2097152:ℝ)=2*1048576 by norm_num]
  exact salvage (by linarith only [hl]) (log_natCast_nonneg _)
    (by norm_num) (by norm_num) (by positivity) (candidates_lower ht hr he) h₁ h₂

def hidden (U : Finset ℕ) (p : ℕ) :=
  insert p ((U.image (fun n => n-p)) ∪ (U.image (fun n => n-p-1)))

lemma hidden_avoided {U : Finset ℕ} (hs : s∉hidden U p) (he : e ≤ 1) :
    p+s+e∉U := by
  intro hx
  apply hs
  apply mem_insert_of_mem
  interval_cases e
  · exact mem_union_left _ (mem_image.mpr ⟨p+s+0,hx,by omega⟩)
  exact mem_union_right _ (mem_image.mpr ⟨p+s+1,hx,by omega⟩)

lemma hidden_size (U : Finset ℕ) (p : ℕ) :
    ((hidden U p).card:ℝ) ≤ 2*(U.card:ℝ)+1 := by
  let X := U.image (fun n => n-p)
  let Y := U.image (fun n => n-p-1)
  have h₁ : X.card ≤ U.card := card_image_le
  have h₂ : Y.card ≤ U.card := card_image_le
  have h₃ := card_union_le X Y
  have h₄ := card_insert_le p (X ∪ Y)
  exact_mod_cast (show (insert p (X ∪ Y)).card ≤ 2*U.card+1 by omega)

lemma hidden_budget (a v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ p,
      ((hidden (trouble 9 v B C D (8*t)) p).card:ℝ)*(log t)^(a+9+1) ≤ 17*t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (trouble_sparse 9 v B C D (a+9+1))
  filter_upwards [eventually_ge_atTop (N+1),Twin.slow (a+9+1)] with t ht hs p
  have h := hN (8*t) (by omega)
  rw [pow_one] at h
  let U := trouble 9 v B C D (8*t)
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (log_natCast_nonneg t) (scaled_log (by omega : 1 ≤ t)) (a+9+1))
    (Nat.cast_nonneg (α:=ℝ) U.card)).trans h
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  linarith only [hs,he,mul_le_mul_of_nonneg_right (hidden_size U p)
    (pow_nonneg (log_natCast_nonneg t) (a+9+1))]

lemma enough_partners {U : Finset ℕ} (hl : 1000000000000 ≤ log t)
    (hp : (t:ℝ) ≤ 67108864*(log t)^(a+9)*degree t Q p)
    (hu : ((hidden U p).card:ℝ)*(log t)^(a+9+1) ≤ 17*t) :
    (t:ℝ) ≤ 134217728*(log t)^(a+9)*(((Q.filter (related t p)) \ hidden U p).card:ℝ) := by
  have h : degree t Q p ≤ (((Q.filter (related t p)) \ hidden U p).card:ℝ) +
      ((hidden U p).card:ℝ) := by
    unfold degree
    exact_mod_cast card_le_card_sdiff_add_card (s:=Q.filter (related t p)) (t:=hidden U p)
  rw [show (134217728:ℝ)=2*67108864 by norm_num]
  exact salvage (by linarith only [hl]) (log_natCast_nonneg _)
    (by norm_num) (by norm_num) (by positivity) hp h hu

#print axioms working_lower
#print axioms hidden_budget
#print axioms enough_partners
end
end Barycenter.PartnerCore

-- partnerResult
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


def connection (v B C D t p s : ℕ) :=
  p≠s ∧ 262144 ≤ p+s ∧ Even (p+s) ∧
    p∈parents (p+s) ∧ s∈parents (p+s) ∧ joint v B C D (8*t) (p+s) ∧
    ∀ e≤1, ∃ X : Finset ℕ, (t:ℝ) ≤ 2097152*(log t)^8*(X.card:ℝ) ∧
      ∀ x∈X, first_step (8*t) (p+s) p e x ∧ first_step (8*t) (p+s) s e x

lemma reverse (h : connection v B C D t p s) : connection v B C D t s p := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  unfold connection
  rw [add_comm s p]
  refine ⟨h₁.symm,h₂,h₃,h₅,h₄,h₆,?_⟩
  intro e he
  obtain ⟨X,hX,hx⟩ := h₇ e he
  exact ⟨X,hX,fun x h => (hx x h).symm⟩

lemma connect (ht : 8192 ≤ t) (hl : 1000000000000 ≤ log t)
    (hp : p∈slice t) (hs : s∈slice t) (hr : related t p s)
    (hf : ∀ i∈block (8*t), i∉trouble 9 v B C D (8*t) → fit 9 v B C D (8*t) i)
    (hn : s∉hidden (trouble 9 v B C D (8*t)) p) : connection v B C D t p s := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  obtain ⟨h₃,h₄⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  have h₅ := (mem_filter.mp hp).2
  have h₆ := (mem_filter.mp hs).2
  have h (e) (he : e≤1) := hf (p+s+e) (mem_Ico.mpr ⟨by omega,by omega⟩)
    (hidden_avoided hn he)
  have hx : p∈parents (p+s) :=
    parent_mem.mpr ⟨⟨by omega,h₅,by simpa using h₆⟩,by unfold Mid;omega⟩
  have hy := parent_flip hx
  rw [Nat.add_sub_cancel_left] at hy
  have hne : p≠s := by
    intro hv
    subst s
    exact hn (mem_insert_self _ _)
  have ho := (h₅.odd_of_ne_two (by omega)).add_odd (h₆.odd_of_ne_two (by omega))
  refine ⟨hne,by omega,ho,hx,hy,
    shared (by omega) ((by linarith only [hl] : 4 ≤ log t).trans (scaled_log (by omega)))
      (h 0 (by decide)).1,fun e he => ?_⟩
  exact ⟨working t p s e,working_lower ht hl hp hs hr he (h e he),
    fun _ hg => working_mirror hp hs he hg⟩

def network (a v B C D t : ℕ) (Q : Finset ℕ) :=
  ∀ p∈Q, ∃ S ⊆ Q, (t:ℝ) ≤ 134217728*(log t)^(a+9)*(S.card:ℝ) ∧
    ∀ s∈S, connection v B C D t p s

theorem partner_core (a v B C D : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ P ⊆ slice t, ∃ Q ⊆ P,
      ((P \ Q).card:ℝ)*(log t)^a ≤ t ∧ network a v B C D t Q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (fit_event 9 v B C D (by decide))
  filter_upwards [core a,hidden_budget a v B C D,eventually_ge_atTop (N+8192),
    log_event 1000000000000] with t hh hu ht hl P hp
  obtain ⟨Q,hQ,_,hs,hq⟩ := hh P hp
  have hs' := hQ.trans hp
  let U := trouble 9 v B C D (8*t)
  refine ⟨Q,hQ,hs,fun p he =>
    ⟨(Q.filter (related t p)) \ hidden U p,sdiff_subset.trans (filter_subset _ _),
      enough_partners hl (hq p he) (hu p),?_⟩⟩
  intro s hs''
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hs''
  obtain ⟨hx,hr⟩ := mem_filter.mp hg
  exact connect (by omega) hl (hs' he) (hs' hx) hr (hN _ (by omega)) hn

theorem progression_core (a b v B C D : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
      let P := line u h d r
      ∃ Q ⊆ P, ((P \ Q).card:ℝ)*(log t)^a ≤ P.card ∧
        network (a+(b*2+2)) v B C D t Q := by
  filter_upwards [partner_core (a+(b*2+2)) v B C D,RowSpectrum.long_count b,
    log_event 1] with t hc hl ht u h d r hu hu' hh hd hd' hr
  let P := line u h d r
  have hs : P ⊆ slice t := by
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hp
    have := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,h₂⟩
  obtain ⟨Q,hQ,hv,hq⟩ := hc P hs
  have hm := hl u h d r (by omega) (by omega) hh hd hd' hr
  rw [pow_add,←mul_assoc] at hv
  have hp : 0<log t := by linarith only [ht]
  exact ⟨Q,hQ,le_of_mul_le_mul_right (hv.trans hm) (by positivity),hq⟩

#print axioms reverse
#print axioms connect
#print axioms partner_core
#print axioms progression_core
end
end Barycenter.PartnerCore
