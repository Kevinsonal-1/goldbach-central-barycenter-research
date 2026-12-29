-- Eight exact prime starts in one permanent forest with globally disjoint new outputs.
-- Partial result for L-goldbach-gn11-central-barycenter. See EIGHT-ROOTS.md.
-- Exactness applies to the launch. Later four-prime transitions allow the displacement in outcome.
import ChoiceTree

-- octPlan
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}
open Barycenter.IntervalLaunch Barycenter.Replies
variable {A : Finset Prefix} {w : ℕ → ℕ}

abbrev Address := Prefix × Prefix

def grove (A : Finset Prefix) (M : Mask) (α : Bits) (N : Mask) (β : Bits) (n : ℕ) :
    Plan Address where
  nodes k := A ×ˢ (levels M α 0 k ×ˢ levels N β 0 k)
  row k z := 2^k*(n+z.1.1)+z.2.1
  prior _ z := (z.1,z.2.1/2,z.2.2/2)
  bit _ z := z.2.1%2
  mode _ z := decide (z.2.2%2=1)

def seed (z : Address) := z.1.2

lemma affine (i : ℕ) (σ : Bits) (k : ℕ) :
    2^k*i+branch 0 σ k=branch i σ k := by
  induction k with
  | zero => simp [branch]
  | succ k ih =>
    rw [branch,branch,←ih,pow_succ]
    ring

lemma grove_room (ht : ∀ s≥t, adequate (B+1) s) (hm : allowed M B t)
    (ha : A.card ≤ 8) (k : ℕ) :
    room (scale t k) (A.card*(width M (k+1)*width (free (B+1) t) (k+1))) := by
  rw [←mul_assoc]
  refine room_of_permits (mask_works ht k) ?_
  have hw : width M (k+1) ≤ 2*width M k := by rw [width];split <;> omega
  have hw' : (width M (k+1):ℝ) ≤ 2*width M k := by exact_mod_cast hw
  have hu := hw'.trans (mul_le_mul_of_nonneg_left (hm k) (by norm_num))
  have hl := (ht (scale t k) (Nat.le_mul_of_pos_left _ (by positivity))).2.2.1
  have hn : (A.card:ℝ) ≤ log (scale t k) := by
    have hh : (A.card:ℝ) ≤ 8 := by exact_mod_cast ha
    push_cast at hl
    linarith only [hl,hh,Nat.cast_nonneg (α:=ℝ) B]
  rw [Nat.cast_mul,pow_succ]
  exact (mul_le_mul hn hu (by positivity) (log_natCast_nonneg _)).trans_eq (by ring)

lemma grove_ready (ht : ∀ s≥t, adequate (B+1) s) (hm : allowed M B t)
    (hα : binary α) (hβ : binary β) (ha : A.card ≤ 8)
    (hh : ∀ σ, follows M α σ → ∀ u∈A, Routes.twoModes (v+1) C t (n+u.1) σ) :
    prepared v t (grove A M α (free (B+1) t) β n) := by
  intro k
  constructor
  · simp only [grove,card_product,level_size]
    exact grove_room ht hm ha k
  intro z hz
  obtain ⟨hu,hv⟩ := mem_product.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hv
  refine ⟨mem_product.mpr ⟨hu,mem_product.mpr
    ⟨(previous hα h₁).1,(previous hβ h₂).1⟩⟩,?_,?_⟩
  · change 2^(k+1)*(n+z.1.1)+z.2.1 =
      2*(2^k*(n+z.1.1)+z.2.1/2)+z.2.1%2
    rw [pow_succ',mul_assoc]
    omega
  obtain ⟨σ,hσ,hs⟩ := attained hα h₁
  have he := (hσ k).1
  rw [branch] at hs
  change supports v (scale t k) (2^k*(n+z.1.1)+z.2.1/2) (z.2.1%2)
  rw [show z.2.1/2=branch 0 σ k by omega,show z.2.1%2=σ k by omega,affine]
  exact supports_of (hh σ hσ z.1 hu) k

#print axioms affine
#print axioms grove_room
#print axioms grove_ready
end
end Barycenter.Fresh

-- octLaunch
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}
open Barycenter.IntervalLaunch Barycenter.Replies
variable {A : Finset Prefix} {w : ℕ → ℕ}

def launch8 (p s : ℕ) (w : ℕ → ℕ) : Finset Prefix :=
  ({0} ×ˢ quartet p s 0 (w 0)) ∪ ({1} ×ˢ quartet p s 1 (w 1))

def distinct8 (t p s d : ℕ) (w : ℕ → ℕ) :=
  scheduled t (range 2) (fun _ => p) (fun _ => s) (fun _ => d) id {p,s} ∅ w

lemma launch_mem {u : Prefix} :
    u∈launch8 p s w ↔ u.1≤1 ∧ u.2∈quartet p s u.1 (w u.1) := by
  simp only [launch8,mem_union,mem_product,mem_singleton]
  constructor
  · rintro (⟨h,hq⟩|⟨h,hq⟩)
    · rw [h];exact ⟨by decide,hq⟩
    rw [h];exact ⟨by decide,hq⟩
  rintro ⟨h,hq⟩
  rcases (show u.1=0 ∨ u.1=1 by omega) with hu|hu
  · exact .inl ⟨hu,by rwa [hu] at hq⟩
  exact .inr ⟨hu,by rwa [hu] at hq⟩

lemma launch_card (h : distinct8 t p s d w) :
    (launch8 p s w).card = 8 ∧ ((launch8 p s w).image Prod.snd).card = 8 := by
  have h₁ := quartet_size (h 0 (by simp)).1.2.2
  have h₂ := quartet_size (h 1 (by simp)).1.2.2
  have hu : Disjoint ({0} ×ˢ quartet p s 0 (w 0) : Finset Prefix)
      ({1} ×ˢ quartet p s 1 (w 1)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have ha : u.1 = 0 := mem_singleton.mp (mem_product.mp hu).1
    have hb : u.1 = 1 := mem_singleton.mp (mem_product.mp hv).1
    omega
  have hc : (launch8 p s w).card = 8 := by
    simp only [id] at h₁ h₂
    rw [launch8,card_union_of_disjoint hu,card_product,card_product,h₁,h₂,
      card_singleton,card_singleton]
  refine ⟨hc,?_⟩
  rw [←hc]
  apply card_image_of_injOn
  intro u hu v hv he
  obtain ⟨ha,hm⟩ := launch_mem.mp hu
  obtain ⟨hb,hn⟩ := launch_mem.mp hv
  apply Prod.ext _ he
  by_contra hd
  have hz := (h u.1 (mem_range.mpr (by omega))).2.2.2 v.1 (mem_range.mpr (by omega)) hd
  exact Finset.disjoint_left.mp hz.1 hm (by rwa [he])

lemma launch_ok (h : distinct8 t p s d w) {u : Prefix} (hu : u∈launch8 p s w) :
    u.1 ≤ 1 ∧ u.2.Prime ∧ u.2∈labels (8*t) (p+s+u.1) ∧ u.2∉({p,s} : Finset ℕ) := by
  obtain ⟨he,hq⟩ := launch_mem.mp hu
  obtain ⟨hr,hf,_⟩ := h u.1 (mem_range.mpr (by omega))
  obtain ⟨hm,h₁⟩ := quartet_prime hr hq
  exact ⟨he,hm,h₁,Finset.disjoint_left.mp hf hq⟩

lemma exact_start (ht : adequate 4 t) (hl : 0<log t)
    (hr : PartnerCore.nearby b v B C D t p s d) :
    ∃ w, distinct8 t p s d w := by
  apply schedule (b:=b) (v:=v) (B:=B) (C:=C) (D:=D) hl
  · exact fun e he => ⟨hr,by have := mem_range.mp he;change e ≤ 1;omega⟩
  have hs := ht.2.2.2
  have hu : (({p,s} : Finset ℕ).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_insert_le p {s}).trans (by simp)
  rw [card_empty,card_range,Nat.cast_zero,Nat.cast_ofNat]
  unfold permits at hs
  rw [Nat.cast_one] at hs
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ (log t)^8 by positivity)
  rw [show 4+4=8 by decide] at hs
  linarith only [hs,hu',show 0 ≤ (log t)^8 by positivity]

#print axioms launch_mem
#print axioms launch_card
#print axioms launch_ok
#print axioms exact_start
end
end Barycenter.Fresh

-- octGrow
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}
open Barycenter.IntervalLaunch Barycenter.Replies
variable {A : Finset Prefix} {w : ℕ → ℕ}

lemma small_family (ht : adequate (B+1) t) (h : A.card ≤ 8) :
    space t (({p,s} : Finset ℕ) ∪
      ((grove A M α N β n).nodes 0).image seed) := by
  let X := ((grove A M α N β n).nodes 0).image seed
  have hx : X.card ≤ 8 := by
    apply (card_image_le (s:=((grove A M α N β n).nodes 0)) (f:=seed)).trans
    simpa [grove,levels] using h
  have hp : ({p,s} : Finset ℕ).card ≤ 2 := (card_insert_le p {s}).trans (by simp)
  have hc : ((({p,s} : Finset ℕ) ∪ X).card:ℝ) ≤ 10 := by
    exact_mod_cast (card_union_le ({p,s} : Finset ℕ) X).trans (by omega)
  have hL := ht.2.2.1
  have hl : 1 ≤ log t := by push_cast at hL;linarith only [hL,Nat.cast_nonneg (α:=ℝ) B]
  have hh := pow_le_pow_right₀ hl (show 5 ≤ B+1+4 by omega)
  have hs := ht.2.2.2
  unfold permits at hs
  rw [Nat.cast_one] at hs
  have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (log t)^4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show 10 ≤ log t by
    push_cast at hL;linarith only [hL,Nat.cast_nonneg (α:=ℝ) B]) (show 0 ≤ (log t)^4 by positivity)
  change 32000000000000*(log t)^4*(((({p,s} : Finset ℕ) ∪ X).card:ℝ)+1) ≤ t
  linarith only [h₁,h₂,hh,hs,show 0 ≤ (log t)^4 by positivity]

def eight (v B t p s d : ℕ) :=
  ∃ w, distinct8 t p s d w ∧ allowed (fixed (B+1) (8*t)) (B+5) (8*t) ∧
    ∀ M : Mask, allowed M B (8*t) → ∀ E : Bits, binary E →
      ∃ α : Bits, binary α ∧ (∀ σ, follows M α σ → Alignment.accurate M E σ) ∧
        ∀ β : Bits, binary β → ∃ R,
          trajectory v (8*t) (grove (launch8 p s w) M α (free (B+1) (8*t)) β (p+s))
            seed {p,s} R

theorem eight_of_nearby (ht : ∀ s≥8*t, adequate (B+1) s) (hm : adequate 4 t)
    (hr : ∀ s≥8*t, regular v s)
    (hn : PartnerCore.nearby b (v+1) B C D t p s d) :
    eight v B t p s d := by
  have hl := hm.2.2.1
  obtain ⟨w,hw⟩ := exact_start hm (by norm_num at hl;linarith only [hl]) hn
  refine ⟨w,hw,few_fixed ht,?_⟩
  intro M hM E hE
  obtain ⟨α,hα,hσ⟩ := hn.2.2.2.2.2.2.2.1 M hM E hE
  refine ⟨α,hα,fun σ hs => (hσ σ hs).1,?_⟩
  intro β hβ
  have hh : ∀ σ, follows M α σ → ∀ u∈launch8 p s w,
      Routes.twoModes (v+1) C (8*t) (p+s+u.1) σ := by
    intro σ hs u hu
    exact ((hσ σ hs).2 σ (fun k => (hs k).1) (changes.same D σ) u.1 (launch_ok hw hu).1).1
  have ha := (launch_card hw).1.le
  refine simultaneous hr (grove_ready ht hM hα hβ ha hh)
    (small_family (ht _ le_rfl) ha) ?_
  intro z hz
  obtain ⟨hu,hv⟩ := mem_product.mp hz
  have he : z.2.1 = 0 := mem_singleton.mp (mem_product.mp hv).1
  change z.1.2∈labels (8*t) (2^0*(p+s+z.1.1)+z.2.1)
  rw [pow_zero,one_mul,he,add_zero]
  exact (launch_ok hw hu).2.2.1

#print axioms small_family
#print axioms eight_of_nearby
end
end Barycenter.Fresh

-- octWindow
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}
open Barycenter.IntervalLaunch Barycenter.Replies
variable {A : Finset Prefix} {w : ℕ → ℕ}

theorem all_windows_eight (a b v B : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∃ Q ⊆ Diagonal.slice t, ((Diagonal.slice t \ Q).card:ℝ)*(log t)^a ≤ (Diagonal.slice t).card ∧
      ∀ p∈Q, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (log t)^b →
        ∀ u h : ℕ, u ≤ p → p ≤ u+h → (t:ℝ) ≤ h*(log t)^b →
          ∃ S ⊆ Diagonal.slice t ∩ Icc u (u+h),
            (t:ℝ) ≤ 134217728*(log t)^(a+3*b+16)*(S.card:ℝ) ∧
            ∀ s∈S, PartnerCore.nearby (b+1) (v+1) B 0 0 t p s d ∧ eight v B t p s d := by
  filter_upwards [PartnerCore.all_primes a b (v+1) B 0 0,adequate_late (B+1),
    adequate_late 4,eventually_regular v] with t ht ha hm hr
  obtain ⟨Q,hQ,hq,_,h₁⟩ := ht
  refine ⟨Q,hQ,hq,?_⟩
  intro p hp d hd hD u h hu hu' hh
  obtain ⟨S,hS,hs,h₂⟩ := h₁ p hp d hd hD u h hu hu' hh
  rw [show a+2+3*b+14=a+3*b+16 by omega] at hs
  refine ⟨S,hS,hs,?_⟩
  intro s h
  exact ⟨h₂ s h,eight_of_nearby (fun u hu => ha u (by omega)) (hm _ le_rfl)
    (fun u hu => hr u (by omega)) (h₂ s h)⟩

#print axioms all_windows_eight
end
end Barycenter.Fresh

-- octRead
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}
open Barycenter.IntervalLaunch Barycenter.Replies
variable {A : Finset Prefix} {w : ℕ → ℕ}
variable {R : ℕ → State Address}

def address (u : Prefix) (σ τ : Bits) (k : ℕ) : Address :=
  (u,code 0 σ τ k)

def reading (R : ℕ → State Address) (u : Prefix) (σ τ : Bits) (k : ℕ) :=
  (R k).1 (address u σ τ k)

lemma assigned {u : Prefix} (hu : u∈A) (hσ : follows M α σ) (hτ : follows N β τ) (n k : ℕ) :
    address u σ τ k∈(grove A M α N β n).nodes k :=
  mem_product.mpr ⟨hu,on_tree hσ hτ 0 k⟩

lemma initial_values (A : Finset Prefix) (M : Mask) (α : Bits) (N : Mask) (β : Bits) (n : ℕ) :
    ((grove A M α N β n).nodes 0).image seed = A.image Prod.snd := by
  ext p
  constructor
  · intro h
    obtain ⟨z,hz,h⟩ := mem_image.mp h
    exact mem_image.mpr ⟨z.1,(mem_product.mp hz).1,h⟩
  intro h
  obtain ⟨u,hu,h⟩ := mem_image.mp h
  exact mem_image.mpr ⟨(u,0,0),mem_product.mpr ⟨hu,mem_product.mpr
    ⟨mem_singleton_self _,mem_singleton_self _⟩⟩,h⟩

theorem read_grove {u : Prefix} (h : trajectory v t (grove A M α N β n) seed F R)
    (hu : u∈A) (hσ : follows M α σ) (hτ : follows N β τ) (k : ℕ) :
    (reading R u σ τ 0).1 = u.2 ∧
    (reading R u σ τ k).1∈labels (scale t k) (branch (n+u.1) σ k) ∧
    outcome v (scale t k) (branch (n+u.1) σ k) (reading R u σ τ k).1 (σ k) (decide (τ k=1))
      (reading R u σ τ (k+1)).1 (reading R u σ τ (k+1)).2 ∧
    (emitted (grove A M α N β n) R k (address u σ τ (k+1))).card = 4 ∧
    Disjoint (emitted (grove A M α N β n) R k (address u σ τ (k+1))) (F ∪ A.image Prod.snd) := by
  have hs := (h.2.1 k).2 _ (assigned hu hσ hτ n k)
  obtain ⟨hx,hc,hf,_⟩ := never_repeat h k _ (assigned hu hσ hτ n (k+1))
  obtain ⟨hp,he,hm⟩ := prior_code hσ hτ 0 k
  have hz : (grove A M α N β n).prior k (address u σ τ (k+1)) = address u σ τ k :=
    congrArg (fun z : Prefix => (u,z)) hp
  have hy : (grove A M α N β n).row k (address u σ τ k) = branch (n+u.1) σ k :=
    affine (n+u.1) σ k
  have h₁ : (grove A M α N β n).bit k (address u σ τ (k+1)) = σ k := he
  have h₂ : (grove A M α N β n).mode k (address u σ τ (k+1)) = decide (τ k=1) := hm
  unfold inbound incoming at hx
  rw [hz,hy,h₁,h₂] at hx
  rw [hy] at hs
  rw [initial_values] at hf
  refine ⟨?_,hs,hx,hc,hf⟩
  unfold reading
  rw [h.1]
  rfl

theorem separate {u u' : Prefix} {σ' τ' : Bits} {l : ℕ}
    (h : trajectory v t (grove A M α N β n) seed F R)
    (hu : u∈A) (hσ : follows M α σ) (hτ : follows N β τ)
    (hu' : u'∈A) (hσ' : follows M α σ') (hτ' : follows N β τ')
    (hd : k≠l ∨ u≠u' ∨ ∃ j≤k, σ j≠σ' j ∨ τ j≠τ' j) :
    Disjoint (emitted (grove A M α N β n) R k (address u σ τ (k+1)))
      (emitted (grove A M α N β n) R l (address u' σ' τ' (l+1))) := by
  refine (never_repeat h k _ (assigned hu hσ hτ n (k+1))).2.2.2 l _
    (assigned hu' hσ' hτ' n (l+1)) ?_
  by_cases hkl : k=l
  · subst l
    right
    intro he
    obtain ⟨h₀,hh⟩ := Prod.mk.inj he
    have h₁ := hd.resolve_left (not_not.mpr rfl)
    obtain ⟨j,hj,hne⟩ := h₁.resolve_left (not_not.mpr h₀)
    have hj' : j < k+1 := by omega
    rcases hne with h₂|h₃
    · exact h₂ (branch_injective (fun j => (hσ j).1) (fun j => (hσ' j).1)
        (show branch 0 σ (k+1)=branch 0 σ' (k+1) from congrArg Prod.fst hh) j hj')
    exact h₃ (branch_injective (fun j => (hτ j).1) (fun j => (hτ' j).1)
      (show branch 0 τ (k+1)=branch 0 τ' (k+1) from congrArg Prod.snd hh) j hj')
  exact .inl hkl

#print axioms assigned
#print axioms initial_values
#print axioms read_grove
#print axioms separate
end
end Barycenter.Fresh
