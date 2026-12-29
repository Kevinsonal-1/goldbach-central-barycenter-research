-- Disjoint outputs throughout infinitely many layers of a prescribed forest of transitions.
-- Partial result for L-goldbach-gn11-central-barycenter. See FRESH-ROUTES.md.
-- The all-prime mode here allows a displacement. See outcome and never_repeat.
import DisjointReplies

-- freshTargets
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}

def regular (v t : ℕ) := 1 ≤ t ∧ 32 ≤ log t ∧ (log t)^(v+1) ≤ (t:ℝ)

lemma eventually_regular (v : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ s≥t, regular v s := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1:ℕ)).and ((log_event 32).and (Twin.slow (v+1))))
  filter_upwards [eventually_ge_atTop N] with t ht s hs
  exact hN s (ht.trans hs)

def supports (v t i e : ℕ) :=
  e ≤ 1 ∧ (∀ p∈labels t i, success t i p e) ∧ Routes.fourTargets (v+1) t i e

lemma supports_of {σ : Bits} (h : Routes.twoModes (v+1) C t i σ) (k : ℕ) :
    supports v (scale t k) (branch i σ k) (σ k) := by
  have hk := h.1.2.1 k
  exact ⟨hk.1,hk.2.2.2.2.2,h.2.2 k (branch i σ k)
    (by rw [Nat.dist_self,Nat.cast_zero];positivity) (σ k) hk.1
    (by rw [branch,Nat.dist_self,Nat.cast_zero];positivity)⟩

lemma alternative (hp : 2≤p) (e m : ℕ) :
    ∃ j≤6, m%3=(4*p+2*e+2*j-6)%3 ∧ Nat.dist (4*p+2*e+2*j-6) (4*p+2*e) ≤ 6 ∧
      m%12≠(4*p+2*e+2*j-6)%12 := by
  obtain ⟨j,hj,hm,hy⟩ := Routes.close_shift hp e m
  by_cases h : m%12=(4*p+2*e+2*j-6)%12
  · by_cases hj' : j ≤ 3
    · exact ⟨j+3,by omega,by omega,by unfold Nat.dist;omega,by omega⟩
    exact ⟨j-3,by omega,by omega,by unfold Nat.dist;omega,by omega⟩
  exact ⟨j,hj,hm,by omega,h⟩

lemma refined (ht : regular v t) (hz : (Nat.dist z y:ℝ)*(log t)^(v+1) ≤ t)
    (hy : Nat.dist y x ≤ 6) : (Nat.dist z x:ℝ)*(log t)^v ≤ t := by
  obtain ⟨_,hl,hs⟩ := ht
  have hd : (Nat.dist z x:ℝ) ≤ Nat.dist z y + (6:ℝ) := by
    exact_mod_cast (show Nat.dist z x ≤ Nat.dist z y + 6 by unfold Nat.dist at *;omega)
  have h₁ := mul_le_mul_of_nonneg_right hd (show 0 ≤ (log t)^v by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (log t)^v by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (Nat.dist z y:ℝ)*(log t)^v by positivity)
  rw [pow_succ] at hz hs
  linarith only [h₁,h₂,h₃,hz,hs,Nat.cast_nonneg (α:=ℝ) t]

def outcome (v t i p e : ℕ) (mode : Bool) (q r : ℕ) :=
  let m := 2*(2*i+e)
  q∈labels (2*t) (2*i+e) ∧ Pair m q ∧ Mid m q ∧ r < m ∧ r.Prime ∧ q≠r ∧
    if mode then (m-r).Prime ∧ (Nat.dist (q+r) (4*p+2*e):ℝ)*(log t)^v ≤ t
    else Chen.Strict2 t (m-r) ∧ Nat.dist (q+r) (4*p+2*e) ≤ 2

def menu (v t i p e : ℕ) (mode : Bool) :=
  ∃ z : ℕ, z ≠ 2*(2*i+e) ∧ ∃ X : Finset ℕ,
    (t:ℝ) ≤ 4000000000000*(log t)^4*X.card ∧
    ∀ q∈X, ∃ r, q+r=z ∧ outcome v t i p e mode q r

lemma options (ht : regular v t) (hs : supports v t i e) (hp : p∈labels t i) (mode : Bool) :
    menu v t i p e mode := by
  cases mode with
  | false =>
    obtain ⟨y,hy,_,hY⟩ := (hs.2.1 p hp).2
    have h₀ : p≠2*i-p := (mem_filter.mp hp).2.2.2.2.1
    have hne : y≠2*(2*i+e) := by unfold Nat.dist at hy;omega
    refine ⟨y,hne,pool t i e y,?_,?_⟩
    · unfold count at hY
      linarith only [hY]
    intro q hq
    obtain ⟨htk,hl⟩ := mem_inter.mp hq
    obtain ⟨_,r,hq₁,hr₁,hr₂,hd,hq₂,h₁,h₂⟩ := mem_filter.mp htk
    rw [show 2*(2*i)+2*e=2*(2*i+e) by omega] at hq₁ hr₁ hq₂ h₂
    exact ⟨r,h₁,hl,hq₁,hq₂,hr₁,hr₂,hd,h₂,by rwa [h₁]⟩
  | true =>
    obtain ⟨hpr,hmid⟩ := parent_mem.mp ((mem_filter.mp hp).1)
    obtain ⟨j,hj,hm,hy,hne⟩ := alternative hpr.2.1.two_le e (2*(2*i)+2*e)
    have hd : ((2:ℕ):ℝ) ≤ (log t)^(v+1) := by
      have hL := ht.2.1
      apply le_trans (b:=log t) (by norm_num;linarith only [hL])
      simpa using (pow_le_pow_right₀ (show 1 ≤ log t by linarith only [hL])
        (show 1 ≤ v+1 by omega))
    obtain ⟨z,hz,hz',Q,hQ,hn,hq⟩ := hs.2.2 p hmid j hj (Or.inr hm) 2 (by decide) hd
    have hk : z ≠ 2*(2*i+e) := by
      intro h
      apply hne
      rw [show 2*(2*i)+2*e=z by omega]
      exact hz'
    refine ⟨z,hk,Q,?_,?_⟩
    · apply hn.trans
      gcongr
      norm_num
    intro q hq'
    obtain ⟨r,hq₁,hr₁,hne,hq₂,hqr⟩ := hq _ hq'
    exact ⟨r,hqr,hQ hq',hq₁,hq₂,hr₁.1,hr₁.2.1,hne,hr₁.2.2,
      by rw [hqr];exact refined ht hz hy⟩

#print axioms eventually_regular
#print axioms supports_of
#print axioms alternative
#print axioms refined
#print axioms options
end
end Barycenter.Fresh

-- freshHits
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}

def values (m q r : ℕ) : Finset ℕ := [q,r,m-q,m-r].toFinset

def forbidden (m z : ℕ) (F : Finset ℕ) :=
  (F ∪ F.image (fun u => m-u)) ∪ (F.image (fun u => z-u) ∪ F.image (fun u => z-(m-u)))

lemma forbidden_card (m z : ℕ) (F : Finset ℕ) :
    (forbidden m z F).card ≤ 4*F.card := by
  let A := F.image (fun u => m-u)
  let B := F.image (fun u => z-u)
  let C := F.image (fun u => z-(m-u))
  have h₁ : A.card ≤ F.card := card_image_le
  have h₂ : B.card ≤ F.card := card_image_le
  have h₃ : C.card ≤ F.card := card_image_le
  have h₄ := card_union_le F A
  have h₅ := card_union_le B C
  have h₆ := card_union_le (F ∪ A) (B ∪ C)
  change ((F ∪ A) ∪ (B ∪ C)).card ≤ _
  omega

lemma avoid_values (hq : q < m) (hr : r < m) (hz : q+r=z) (hf : q∉forbidden m z F) :
    Disjoint (values m q r) F := by
  apply Finset.disjoint_left.mpr
  intro x hx hF
  simp only [values,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
  apply hf
  rcases hx with hx|hx|hx|hx
  · exact mem_union_left _ (mem_union_left _ (hx.symm ▸ hF))
  · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨x,hF,by omega⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,hF,by omega⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨x,hF,by omega⟩))

lemma no_repeat (hq : q < m) (hr : r < m) (hne : q≠r) (hz : q+r≠m)
    (hf : Disjoint (values m q r) (insert (m/2) F)) :
    (values m q r).card = 4 ∧ Disjoint (values m q r) F := by
  have hx : m/2∉values m q r := fun h =>
    Finset.disjoint_left.mp hf h (mem_insert_self _ _)
  simp only [values,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
  have ha : q ≠ m-q := by omega
  have hb : q ≠ m-r := by omega
  have hc : r ≠ m-q := by omega
  have hd : r ≠ m-r := by omega
  have he : m-q ≠ m-r := by omega
  have h : [q,r,m-q,m-r].Nodup := by simp [hne,ha,hb,hc,hd,he]
  exact ⟨List.toFinset_card_of_nodup h,
    Finset.disjoint_left.mpr (fun _ hy hY => Finset.disjoint_left.mp hf hy (mem_insert_of_mem hY))⟩

lemma get_pair (hm : menu v t i p e mode)
    (hc : 16000000000000*(log t)^4*((F.card:ℝ)+1) < t) :
    ∃ q r, outcome v t i p e mode q r ∧
      (values (2*(2*i+e)) q r).card = 4 ∧ Disjoint (values (2*(2*i+e)) q r) F := by
  obtain ⟨z,hz,X,hX,hx⟩ := hm
  let m := 2*(2*i+e)
  have hu : ¬X ⊆ forbidden m z (insert (m/2) F) := by
    intro hu
    have hk := (card_le_card hu).trans (forbidden_card m z _)
    have hw := hk.trans (Nat.mul_le_mul_left 4 (card_insert_le (m/2) F))
    have hw' : (X.card:ℝ) ≤ 4*(F.card+1:ℝ) := by exact_mod_cast hw
    have hh := mul_le_mul_of_nonneg_left hw' (show 0≤(log t)^4 by positivity)
    linarith only [hc,hX,hh]
  obtain ⟨q,hq,hf⟩ := not_subset.mp hu
  obtain ⟨r,he,hr⟩ := hx q hq
  have h₁ : q < m := hr.2.1.1
  have h₂ : r < m := hr.2.2.2.1
  exact ⟨q,r,hr,no_repeat h₁ h₂ hr.2.2.2.2.2.1 (fun h => hz (he.symm.trans h)) (avoid_values h₁ h₂ he hf)⟩

#print axioms forbidden_card
#print axioms avoid_values
#print axioms no_repeat
#print axioms get_pair
end
end Barycenter.Fresh

-- freshBatch
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {ι : Type} {I : Finset ι} {f g l : ι → ℕ} {μ : ι → Bool}
variable {w : ι → ℕ × ℕ}

def used (i e : ℕ) (x : ℕ × ℕ) := values (2*(2*i+e)) x.1 x.2

def packet (v t : ℕ) (I : Finset ι) (f g l : ι → ℕ) (μ : ι → Bool) (F : Finset ℕ)
    (w : ι → ℕ × ℕ) :=
  ∀ j∈I, outcome v t (f j) (g j) (l j) (μ j) (w j).1 (w j).2 ∧
    (used (f j) (l j) (w j)).card = 4 ∧ Disjoint (used (f j) (l j) (w j)) F ∧
      ∀ k∈I, j≠k → Disjoint (used (f j) (l j) (w j)) (used (f k) (l k) (w k))

lemma extend {i : ι} (hi : i∉I)
    (hw : outcome v t (f i) (g i) (l i) (μ i) q r)
    (hc : (used (f i) (l i) (q,r)).card = 4)
    (hF : Disjoint (used (f i) (l i) (q,r)) F)
    (hx : packet v t I f g l μ (F ∪ used (f i) (l i) (q,r)) w) :
    packet v t (insert i I) f g l μ F (fun j => if j=i then (q,r) else w j) := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · simp only [ite_true]
    refine ⟨hw,hc,hF,?_⟩
    intro k hk hjk
    have hki := Ne.symm hjk
    simp only [hki,ite_false]
    obtain ⟨_,_,hd,_⟩ := hx k ((mem_insert.mp hk).resolve_left hki)
    exact (Finset.disjoint_union_right.mp hd).2.symm
  have hji : j≠i := fun h => hi (h ▸ hj)
  simp only [hji,ite_false]
  obtain ⟨hr,hn,hd,hp⟩ := hx j hj
  refine ⟨hr,hn,(Finset.disjoint_union_right.mp hd).1,?_⟩
  intro k hk hjk
  rcases mem_insert.mp hk with rfl|hk
  · simp only [ite_true]
    exact (Finset.disjoint_union_right.mp hd).2
  have hki : k≠i := fun h => hi (h ▸ hk)
  simp only [hki,ite_false]
  exact hp k hk hjk

lemma packet_exists (hm : ∀ j∈I, menu v t (f j) (g j) (l j) (μ j))
    (hc : 16000000000000*(log t)^4*((F.card:ℝ)+1+4*I.card) < t) :
    ∃ w, packet v t I f g l μ F w := by
  induction I using Finset.induction_on generalizing F with
  | empty => exact ⟨fun _ => (0,0),fun i hi => by simp at hi⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hc
    have hz : 16000000000000*(log t)^4*((F.card:ℝ)+1) < t := by
      refine lt_of_le_of_lt ?_ hc
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨q,r,hw,hn,hF⟩ := get_pair (hm i (mem_insert_self i I)) hz
    let R := used (f i) (l i) (q,r)
    have hR : ((F ∪ R).card:ℝ) ≤ F.card+4 := by
      exact_mod_cast (card_union_le F R).trans (by rw [show R.card=4 from hn])
    have hh : 16000000000000*(log t)^4*(((F ∪ R).card:ℝ)+1+4*I.card) < t := by
      refine lt_of_le_of_lt ?_ hc
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hR]
    obtain ⟨w,hx⟩ := ih (fun j hj => hm j (mem_insert_of_mem hj)) hh
    exact ⟨_,extend hi hw hn hF hx⟩

def history (I : Finset ι) (f l : ι → ℕ) (w : ι → ℕ × ℕ) :=
  I.biUnion fun j => used (f j) (l j) (w j)

lemma history_card (h : packet v t I f g l μ F w) :
    (history I f l w).card = 4*I.card := by
  unfold history
  rw [card_biUnion (fun i hi j hj hn => (h i hi).2.2.2 j hj hn)]
  rw [sum_congr rfl (g:=fun _ => 4) (fun i hi => (h i hi).2.1),
    sum_const,smul_eq_mul,mul_comm]

#print axioms extend
#print axioms packet_exists
#print axioms history_card
end
end Barycenter.Fresh

-- freshSpace
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}

def space (t : ℕ) (F : Finset ℕ) :=
  32000000000000*(log t)^4*((F.card:ℝ)+1) ≤ t

def room (t K : ℕ) :=
  512000000000000*(log t)^4*K ≤ t

lemma log_ratio (ht : 1 ≤ t) (hl : 32 ≤ log t) :
    2*(log ↑(2*t:ℕ))^4 ≤ 3*(log t)^4 := by
  have hh : log ↑(2*t:ℕ) ≤ log t + 1 := by
    push_cast
    exact (log_shift ht).2
  have he : log ↑(2*t:ℕ) ≤ (33/32)*log t := by linarith only [hh,hl]
  have hm := pow_le_pow_left₀ (log_natCast_nonneg _) he 4
  rw [mul_pow] at hm
  linarith only [hm,show 0 ≤ (log t)^4 by positivity]

lemma enough (ht : 1 ≤ t) (hf : space t F) (hk : room t k) :
    16000000000000*(log t)^4*((F.card:ℝ)+1+4*k) < t := by
  unfold space at hf
  unfold room at hk
  linarith only [hf,hk,show 0 < (t:ℝ) by exact_mod_cast ht]

lemma more_space (ht : 1 ≤ t) (hl : 32 ≤ log t) (hf : space t F)
    (hk : room t k) (hg : G.card = 4*k) : space (2*t) (F ∪ G) := by
  have hu : ((F ∪ G).card:ℝ) ≤ F.card+4*k := by
    exact_mod_cast (card_union_le F G).trans (by rw [hg])
  have h₁ := mul_le_mul_of_nonneg_right (log_ratio ht hl)
    (show 0 ≤ ((F ∪ G).card:ℝ)+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (log t)^4 by positivity)
  unfold space at hf ⊢
  unfold room at hk
  push_cast at h₁ ⊢
  linarith only [hf,hk,h₁,h₂,Nat.cast_nonneg (α:=ℝ) t]

lemma more_room (ht : 1 ≤ t) (hl : 32 ≤ log t) (hk : room t k)
    (hj : 3*j ≤ 4*k) : room (2*t) j := by
  have h₁ := mul_le_mul_of_nonneg_right (log_ratio ht hl)
    (Nat.cast_nonneg (α:=ℝ) j)
  have h₂ := mul_le_mul_of_nonneg_left
    (show 3*(j:ℝ) ≤ 4*k by exact_mod_cast hj) (show 0 ≤ (log t)^4 by positivity)
  unfold room at hk ⊢
  push_cast at h₁ ⊢
  linarith only [hk,h₁,h₂]

#print axioms log_ratio
#print axioms enough
#print axioms more_space
#print axioms more_room
end
end Barycenter.Fresh

-- freshEngine
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}

structure Plan (ι : Type) where
  nodes : ℕ → Finset ι
  row : ℕ → ι → ℕ
  prior : ℕ → ι → ι
  bit : ℕ → ι → ℕ
  mode : ℕ → ι → Bool

abbrev State (ι : Type) := (ι → ℕ × ℕ) × Finset ℕ

variable {ι : Type} {H : Plan ι} {U V : State ι}
variable {R : ℕ → State ι} {w : ι → ℕ}

def inbound (H : Plan ι) (k : ℕ) (j : ι) := H.row k (H.prior k j)

def prepared (v t : ℕ) (H : Plan ι) :=
  ∀ k : ℕ, room (scale t k) (H.nodes (k+1)).card ∧
    ∀ j∈H.nodes (k+1), H.prior k j∈H.nodes k ∧
      H.row (k+1) j = 2*inbound H k j + H.bit k j ∧
      supports v (scale t k) (inbound H k j) (H.bit k j)

def intact (t : ℕ) (H : Plan ι) (k : ℕ) (U : State ι) :=
  space (scale t k) U.2 ∧ ∀ j∈H.nodes k, (U.1 j).1∈labels (scale t k) (H.row k j)

def incoming (H : Plan ι) (k : ℕ) (U : State ι) (j : ι) := (U.1 (H.prior k j)).1

def transfer (v t : ℕ) (H : Plan ι) (k : ℕ) (U V : State ι) :=
  packet v (scale t k) (H.nodes (k+1)) (inbound H k) (incoming H k U)
    (H.bit k) (H.mode k) U.2 V.1 ∧
  V.2 = U.2 ∪ history (H.nodes (k+1)) (inbound H k) (H.bit k) V.1

def launch (H : Plan ι) (w : ι → ℕ) (F : Finset ℕ) : State ι :=
  (fun j => (w j,w j), F ∪ (H.nodes 0).image w)

def trajectory (v t : ℕ) (H : Plan ι) (w : ι → ℕ) (F : Finset ℕ) (R : ℕ → State ι) :=
  R 0 = launch H w F ∧ (∀ k, intact t H k (R k)) ∧
    ∀ k, transfer v t H k (R k) (R (k+1))

lemma advance_exists (ht : regular v (scale t k)) (hh : prepared v t H)
    (hu : intact t H k U) : ∃ V, intact t H (k+1) V ∧ transfer v t H k U V := by
  obtain ⟨hr,hp⟩ := hh k
  have hm : ∀ j∈H.nodes (k+1), menu v (scale t k) (inbound H k j)
      (incoming H k U j) (H.bit k j) (H.mode k j) := by
    intro j hj
    exact options ht (hp j hj).2.2 (hu.2 _ (hp j hj).1) _
  obtain ⟨g,hg⟩ := packet_exists (f:=inbound H k) (g:=incoming H k U)
    (l:=H.bit k) (μ:=H.mode k) hm (enough ht.1 hu.1 hr)
  refine ⟨(g,U.2 ∪ history (H.nodes (k+1)) (inbound H k) (H.bit k) g),?_,hg,rfl⟩
  unfold intact
  rw [scale_succ]
  refine ⟨more_space ht.1 ht.2.1 hu.1 hr (history_card hg),?_⟩
  intro j hj
  rw [(hp j hj).2.1]
  exact (hg j hj).1.1

theorem simultaneous (ht : ∀ s≥t, regular v s) (hh : prepared v t H)
    (hf : space t (F ∪ (H.nodes 0).image w))
    (hw : ∀ j∈H.nodes 0, w j∈labels t (H.row 0 j)) :
    ∃ R, trajectory v t H w F R := by
  have h₀ : intact t H 0 (launch H w F) := by
    unfold intact
    rw [show scale t 0=t by simp [scale]]
    exact ⟨hf,hw⟩
  have h₁ : ∀ k, ∀ U : {U // intact t H k U},
      ∃ V : {V // intact t H (k+1) V}, transfer v t H k U.val V.val := by
    intro k U
    have hs : t ≤ scale t k := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨V,hV,h⟩ := advance_exists (ht _ hs) hh U.property
    exact ⟨⟨V,hV⟩,h⟩
  choose advance hadv using h₁
  let seq : ∀ k, {U // intact t H k U} :=
    Nat.rec (motive:=fun k => {U // intact t H k U}) ⟨_,h₀⟩ advance
  exact ⟨fun k => (seq k).val, rfl, fun k => (seq k).property, fun k => hadv k (seq k)⟩

#print axioms advance_exists
#print axioms simultaneous
end
end Barycenter.Fresh

-- freshAcross
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {ι : Type} {H : Plan ι} {U V : State ι}
variable {R : ℕ → State ι} {w : ι → ℕ}

def emitted (H : Plan ι) (R : ℕ → State ι) (k : ℕ) (j : ι) :=
  used (inbound H k j) (H.bit k j) ((R (k+1)).1 j)

lemma cumulative (h : trajectory v t H w F R) : Monotone (fun k => (R k).2) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [(h.2.2 k).2]
  exact subset_union_left

lemma include_values (h : trajectory v t H w F R) (k : ℕ) (j : ι) (hj : j∈H.nodes (k+1)) :
    emitted H R k j ⊆ (R (k+1)).2 := by
  rw [(h.2.2 k).2]
  intro x hx
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hx⟩)

lemma later (h : trajectory v t H w F R)
    {j r : ι} {k l : ℕ} (hj : j∈H.nodes (k+1)) (hr : r∈H.nodes (l+1)) (hk : k < l) :
    Disjoint (emitted H R k j) (emitted H R l r) := by
  have hs : emitted H R k j ⊆ (R l).2 :=
    (include_values h k j hj).trans (cumulative h hk)
  exact (((h.2.2 l).1 r hr).2.2.1.mono_right hs).symm

theorem never_repeat (h : trajectory v t H w F R) (k : ℕ) (j : ι)
    (hj : j∈H.nodes (k+1)) :
    outcome v (scale t k) (inbound H k j) (incoming H k (R k) j) (H.bit k j)
      (H.mode k j) ((R (k+1)).1 j).1 ((R (k+1)).1 j).2 ∧
    (emitted H R k j).card = 4 ∧ Disjoint (emitted H R k j) (F ∪ (H.nodes 0).image w) ∧
    ∀ l, ∀ r∈H.nodes (l+1), k≠l ∨ j≠r → Disjoint (emitted H R k j) (emitted H R l r) := by
  obtain ⟨hx,hc,hf,hd⟩ := (h.2.2 k).1 j hj
  have h₀ : F ∪ (H.nodes 0).image w ⊆ (R k).2 := by
    have hm : (R 0).2 ⊆ (R k).2 := cumulative h (Nat.zero_le k)
    rw [h.1] at hm
    exact hm
  refine ⟨hx,hc,hf.mono_right h₀,?_⟩
  intro l r hr hn
  rcases lt_trichotomy k l with hk|rfl|hk
  · exact later h hj hr hk
  · exact hd r hr (hn.resolve_left (not_not.mpr rfl))
  exact (later h hr hj hk).symm

#print axioms cumulative
#print axioms include_values
#print axioms later
#print axioms never_repeat
end
end Barycenter.Fresh

-- freshPaths
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {ι : Type} {H : Plan ι} {U V : State ι}
variable {R : ℕ → State ι} {w : ι → ℕ}

def lanes (I : Finset ι) (f : ι → ℕ) (σ : ι → Bits) (μ : ι → ℕ → Bool) : Plan ι where
  nodes _ := I
  row k j := branch (f j) (σ j) k
  prior _ j := j
  bit k j := σ j k
  mode k j := μ j k

variable {I : Finset ι} {f : ι → ℕ} {σ : ι → Bits}

lemma permanent_room (ht : ∀ s≥t, regular v s) (hi : room t I.card) (k : ℕ) :
    room (scale t k) I.card := by
  induction k with
  | zero => simpa [scale] using hi
  | succ k ih =>
    have h₁ := ht (scale t k) (Nat.le_mul_of_pos_left _ (by positivity))
    rw [scale_succ]
    exact more_room h₁.1 h₁.2.1 ih (by omega)

lemma lanes_ready (ht : ∀ s≥t, regular v s) (hi : room t I.card)
    (hs : ∀ j∈I, Routes.twoModes (v+1) C t (f j) (σ j))
    (μ : ι → ℕ → Bool) : prepared v t (lanes I f σ μ) := by
  intro k
  exact ⟨permanent_room ht hi k,fun j hj => ⟨hj,rfl,supports_of (hs j hj) k⟩⟩

theorem disjoint_paths (ht : ∀ s≥t, regular v s) (hi : room t I.card)
    (hs : ∀ j∈I, Routes.twoModes (v+1) C t (f j) (σ j))
    (hf : space t (F ∪ I.image w)) (hw : ∀ j∈I, w j∈labels t (f j))
    (μ : ι → ℕ → Bool) :
    ∃ R, trajectory v t (lanes I f σ μ) w F R :=
  simultaneous ht (lanes_ready ht hi hs μ) hf hw

theorem parallel (a v B C D : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((Routes.excluded (v+1) (B+3) C D t).card:ℝ)*(log t)^a ≤ t ∧
    ∀ i∈block t, i∉Routes.excluded (v+1) (B+3) C D t →
      ∀ M : Mask, allowed M B t → ∀ E : Bits, binary E →
        ∃ x : Bits, binary x ∧ (∀ σ, follows M x σ → Alignment.accurate M E σ) ∧
        ∀ (ι : Type) (I : Finset ι), room t I.card →
        ∀ (f w : ι → ℕ) (τ : ι → Bits) (F : Finset ℕ), space t (F ∪ I.image w) →
          (∀ j∈I, (Nat.dist i (f j):ℝ) ≤ (log t)^C ∧ w j∈labels t (f j) ∧
            binary (τ j) ∧ ∃ σ, follows M x σ ∧ changes t C D σ (τ j)) →
          ∀ μ : ι → ℕ → Bool, ∃ R, trajectory v t (lanes I f τ μ) w F R := by
  filter_upwards [Routes.almost_every a (v+1) B C D,eventually_regular v] with t hh ht
  refine ⟨hh.1,?_⟩
  intro i hi he M hm E hE
  obtain ⟨x,hx,hs⟩ := hh.2 i hi he M hm E hE
  refine ⟨x,hx,fun σ hσ => (hs σ hσ).1,?_⟩
  intro ι I hr f w τ F hf hu μ
  refine disjoint_paths (C:=C) ht hr ?_ hf (fun j hj => (hu j hj).2.1) μ
  intro j hj
  obtain ⟨hd,_,hb,σ,hσ,hc⟩ := hu j hj
  exact (hs σ hσ).2 (τ j) hb hc (f j) hd

#print axioms permanent_room
#print axioms lanes_ready
#print axioms disjoint_paths
#print axioms parallel
end
end Barycenter.Fresh
