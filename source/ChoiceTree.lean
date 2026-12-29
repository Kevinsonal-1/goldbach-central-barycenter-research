-- Embed all allowed bit/mode prefixes in one permanent tree with globally disjoint outputs.
-- Partial result for L-goldbach-gn11-central-barycenter. See CHOICE-TREE.md.
-- The fixed mode positions have polylogarithmic width, and all other mode bits are free.
import FreshRoutes

-- treeNodes
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}

def levels (M : Mask) (α : Bits) (i : ℕ) : ℕ → Finset ℕ
  | 0 => {i}
  | k+1 => if M k then both (levels M α i k) else fork (levels M α i k) (α k)

lemma level_size (M : Mask) (α : Bits) (i k : ℕ) :
    (levels M α i k).card = width M k := by
  induction k with
  | zero => simp [levels,width]
  | succ k ih =>
    rw [levels,width]
    split <;> simp only [both_count,fork_count,ih]

lemma level_membership (h : follows M α σ) (i k : ℕ) :
    branch i σ k ∈ levels M α i k := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih =>
    rw [branch,levels]
    split
    · have he := (h k).1
      rcases (show σ k=0 ∨ σ k=1 by omega) with hu|hu
      · rw [hu]
        exact mem_union_left _ (mem_image.mpr ⟨_,ih,rfl⟩)
      rw [hu]
      exact mem_union_right _ (mem_image.mpr ⟨_,ih,rfl⟩)
    next hm =>
      rw [(h k).2 (by simpa using hm)]
      exact mem_image.mpr ⟨_,ih,rfl⟩

lemma previous (hα : binary α) (hj : j∈levels M α i (k+1)) :
    j/2∈levels M α i k ∧ (M k=false → j%2 = α k) := by
  rw [levels] at hj
  split at hj
  next hm =>
    rcases mem_union.mp hj with he|he
    · obtain ⟨x,hx,hz⟩ := mem_image.mp he
      exact ⟨by rw [show j/2=x by omega];exact hx, by simp [hm]⟩
    obtain ⟨x,hx,hz⟩ := mem_image.mp he
    exact ⟨by rw [show j/2=x by omega];exact hx,by simp [hm]⟩
  obtain ⟨x,hx,hz⟩ := mem_image.mp hj
  have he := hα k
  exact ⟨by rw [show j/2=x by omega];exact hx,fun _ => by omega⟩

lemma attained (hα : binary α) (hj : j∈levels M α i k) :
    ∃ σ, follows M α σ ∧ branch i σ k = j := by
  induction k generalizing j with
  | zero =>
    exact ⟨α,fun k => ⟨hα k,fun _ => rfl⟩,(mem_singleton.mp hj).symm⟩
  | succ k ih =>
    obtain ⟨hb,he⟩ := previous hα hj
    obtain ⟨σ,hσ,hs⟩ := ih hb
    let τ : Bits := fun l => if l=k then j%2 else σ l
    have ht : follows M α τ := by
      intro l
      by_cases hl : l=k
      · subst l
        simpa only [τ,ite_true] using And.intro (show j%2≤1 by omega) he
      simpa only [τ,hl,ite_false] using hσ l
    have hd : branch i τ k = branch i σ k := branch_prefix (fun l hl => by
      simp [τ,ne_of_lt hl]) i
    refine ⟨τ,ht,?_⟩
    rw [branch,hd,hs,show τ k=j%2 by simp [τ]]
    omega

lemma branch_injective (hσ : binary σ) (hτ : binary τ)
    (h : branch i σ k = branch i τ k) : ∀ j<k, σ j=τ j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [branch,branch] at h
    have h₁ := hσ k
    have h₂ := hτ k
    intro j hj
    by_cases he : j=k
    · subst j;omega
    exact ih (by omega) j (by omega)

#print axioms level_size
#print axioms level_membership
#print axioms previous
#print axioms attained
#print axioms branch_injective
end
end Barycenter.Fresh

-- treeSlack
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}

lemma power_step (ht : 1 ≤ t) (hl : 2*(a:ℝ) ≤ log t) :
    (log ↑(2*t:ℕ))^a ≤ 2*(log t)^a := by
  let x := log t
  have hx : 0 ≤ x := log_natCast_nonneg _
  have hp : 0 < x+1 := by positivity
  have hu : -2 ≤ -1/(x+1) := (le_div_iff₀ hp).mpr (by linarith only [hx])
  have hr : 1/2 ≤ 1+(a:ℝ)*(-1/(x+1)) := by
    rw [←mul_div_assoc]
    have hm : -(1/2) ≤ (a:ℝ)*(-1)/(x+1) := by
      apply (le_div_iff₀ hp).mpr
      change 2*(a:ℝ) ≤ x at hl
      linarith only [hl]
    linarith only [hm]
  have h := hr.trans (one_add_mul_le_pow hu a)
  rw [show 1+ -1/(x+1)=x/(x+1) by field_simp;ring,div_pow] at h
  have hh := (le_div_iff₀ (pow_pos hp a)).mp h
  have h' : log ↑(2*t:ℕ) ≤ x+1 := by push_cast;exact (log_shift ht).2
  apply (pow_le_pow_left₀ (log_natCast_nonneg _) h' a).trans
  change (x+1)^a ≤ 2*x^a
  linarith only [hh]

def permits (B t k : ℕ) :=
  1024000000000000*(log t)^(B+4)*k ≤ t

def adequate (B t : ℕ) :=
  1 ≤ t ∧ (8192000000000000:ℝ) ≤ t ∧ 2*((B+4:ℕ):ℝ) ≤ log t ∧ permits B t 1

lemma adequate_late (B : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ s≥t, adequate B s := by
  have hm : ∀ᶠ t : ℕ in atTop, adequate B t := by
    filter_upwards [eventually_ge_atTop 8192000000000000,
      log_event 1024000000000000,log_event (2*((B+4:ℕ):ℝ)),
      Twin.slow (B+4+1)] with t ht hl hh hs
    refine ⟨by omega,by exact_mod_cast ht,hh,?_⟩
    unfold permits
    rw [pow_succ] at hs
    have hd := mul_le_mul_of_nonneg_left hl (show 0 ≤ (log t)^(B+4) by positivity)
    rw [Nat.cast_one]
    linarith only [hd,hs]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_ge_atTop N] with t ht s hs
  exact hN _ (ht.trans hs)

lemma renew (ht : adequate B t) (hp : permits B t k) : permits B (2*t) k := by
  obtain ⟨h₁,_,h₂,_⟩ := ht
  have hh := mul_le_mul_of_nonneg_right (power_step h₁ h₂) (Nat.cast_nonneg (α:=ℝ) k)
  unfold permits at hp ⊢
  push_cast at hh ⊢
  linarith only [hp,hh]

lemma room_of_permits (hp : permits B t k) (hj : (j:ℝ) ≤ 2*(log t)^B) :
    room t (j*k) := by
  unfold room
  rw [Nat.cast_mul]
  apply le_trans _ hp
  calc
    _ ≤ 512000000000000*(log t)^4*(2*(log t)^B*k) := by gcongr
    _ = 1024000000000000*(log t)^(B+4)*k := by rw [pow_add];ring

#print axioms power_step
#print axioms adequate_late
#print axioms renew
#print axioms room_of_permits
end
end Barycenter.Fresh

-- treeMask
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}

def breadth (B t : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => if permits B (scale t k) (2*breadth B t k)
    then 2*breadth B t k else breadth B t k

def free (B t : ℕ) : Mask :=
  fun k => decide (permits B (scale t k) (2*breadth B t k))

def fixed (B t : ℕ) : Mask := fun k => !(free B t k)

lemma width_eq (B t k : ℕ) : width (free B t) k = breadth B t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [width,breadth,ih]
    simp only [free,decide_eq_true_eq]

lemma mask_works (ht : ∀ s≥t, adequate B s) (k : ℕ) :
    permits B (scale t k) (width (free B t) (k+1)) := by
  rw [width_eq]
  induction k with
  | zero =>
    rw [breadth]
    split
    · assumption
    simpa only [scale,pow_zero,one_mul,breadth] using (ht t le_rfl).2.2.2
  | succ k ih =>
    rw [breadth]
    split
    · assumption
    rw [scale_succ]
    exact renew (ht _ (Nat.le_mul_of_pos_left _ (by positivity))) ih

lemma complementary (B t k : ℕ) :
    width (fixed B t) k * width (free B t) k = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [width]
    rw [pow_succ,←ih]
    rw [show fixed B t k = !(free B t k) by rfl]
    cases free B t k <;> simp <;> ring

lemma active_width (M : Mask) (k : ℕ) : 1 ≤ width M k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [width]
    split <;> omega

lemma at_capacity (hk : free B t k = false) :
    (t:ℝ)*width (fixed B t) (k+1) < 4096000000000000*(log (scale t k))^(B+4) := by
  have h₀ : ¬permits B (scale t k) (2*width (free B t) k) := by
    rw [width_eq]
    simpa only [free,decide_eq_false_iff_not] using hk
  have he : (scale t k:ℝ) = width (fixed B t) k * (width (free B t) k:ℝ)*t := by
    exact_mod_cast (show scale t k=width (fixed B t) k * width (free B t) k*t by
      rw [complementary];rfl)
  unfold permits at h₀
  have hi := lt_of_not_ge h₀
  rw [Nat.cast_mul,Nat.cast_ofNat] at hi
  simp only [width,show fixed B t k=true by simp [fixed,hk],ite_true,Nat.cast_mul,Nat.cast_ofNat]
  have hp : 0 < (width (free B t) k:ℝ) := by exact_mod_cast active_width _ _
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hi,he]

lemma few_fixed (ht : ∀ s≥t, adequate B s) : allowed (fixed B t) (B+4) t := by
  intro k
  induction k with
  | zero =>
    rw [width,Nat.cast_one]
    have hl := (ht (scale t 0) (Nat.le_mul_of_pos_left _ (by positivity))).2.2.1
    have hh : (4:ℝ) ≤ ((B+4:ℕ):ℝ) := by exact_mod_cast (show 4≤B+4 by omega)
    exact one_le_pow₀ (by linarith only [hl,hh])
  | succ k ih =>
    have hu := growing_log (ht t le_rfl).1 (Nat.le_succ k)
    apply le_trans _ (pow_le_pow_left₀ (log_natCast_nonneg _) hu (B+4))
    by_cases hk : free B t k=false
    · have hx := at_capacity hk
      have ht' := (ht t le_rfl).2.1
      have hy := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ)
        (width (fixed B t) (k+1)))
      linarith only [hx,hy,Nat.cast_nonneg (α:=ℝ) (width (fixed B t) (k+1))]
    have hk' : free B t k=true := by simpa using hk
    rw [width,show fixed B t k=false by simp [fixed,hk']]
    simpa using ih

lemma open_prefix (ht : ∀ s≥t, adequate B s)
    (hk : 4096000000000000*(log (scale t k))^(B+4) ≤ (t:ℝ)) :
    ∀ j≤k, free B t j=true := by
  intro j hj
  by_contra hn
  have hx := at_capacity (show free B t j=false by simpa using hn)
  have hl := growing_log (ht t le_rfl).1 hj
  have hu := pow_le_pow_left₀ (log_natCast_nonneg _) hl (B+4)
  have hw : (1:ℝ) ≤ width (fixed B t) (j+1) := by exact_mod_cast active_width _ _
  have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [hx,hu,hk,h₁]

#print axioms width_eq
#print axioms mask_works
#print axioms complementary
#print axioms active_width
#print axioms at_capacity
#print axioms few_fixed
#print axioms open_prefix
end
end Barycenter.Fresh

-- treePlan
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}

abbrev Prefix := ℕ × ℕ

def tree (M : Mask) (α : Bits) (N : Mask) (β : Bits) (i : ℕ) : Plan Prefix where
  nodes k := levels M α i k ×ˢ levels N β 0 k
  row _ z := z.1
  prior _ z := (z.1/2,z.2/2)
  bit _ z := z.1%2
  mode _ z := decide (z.2%2=1)

lemma prepared_tree (ht : ∀ s≥t, adequate B s) (hm : allowed M B t)
    (hα : binary α) (hβ : binary β)
    (hh : ∀ σ, follows M α σ → Routes.twoModes (v+1) C t i σ) :
    prepared v t (tree M α (free B t) β i) := by
  intro k
  constructor
  · simp only [tree,card_product,level_size]
    refine room_of_permits (mask_works ht k) ?_
    have hw : width M (k+1) ≤ 2*width M k := by rw [width];split <;> omega
    have hw' : (width M (k+1):ℝ) ≤ 2*width M k := by exact_mod_cast hw
    exact hw'.trans (mul_le_mul_of_nonneg_left (hm k) (by norm_num))
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  refine ⟨mem_product.mpr ⟨(previous hα h₁).1,(previous hβ h₂).1⟩,?_,?_⟩
  · change z.1 = 2*(z.1/2)+z.1%2
    omega
  obtain ⟨σ,hσ,hs⟩ := attained hα h₁
  have he := (hσ k).1
  rw [branch] at hs
  change supports v (scale t k) (z.1/2) (z.1%2)
  rw [show z.1/2=branch i σ k by omega,show z.1%2=σ k by omega]
  exact supports_of (hh σ hσ) k

lemma singleton_space (ht : adequate B t) (p : ℕ) :
    space t ({p} : Finset ℕ) := by
  have hl : 1 ≤ log t := by
    have ha : (4:ℝ) ≤ ((B+4:ℕ):ℝ) := by exact_mod_cast (show 4≤B+4 by omega)
    linarith only [ha,ht.2.2.1]
  have hs := ht.2.2.2
  unfold permits at hs
  rw [Nat.cast_one] at hs
  have hh := pow_le_pow_right₀ hl (show 4≤B+4 by omega)
  unfold space
  rw [card_singleton,Nat.cast_one]
  linarith only [hs,hh,show 0 ≤ (log t)^4 by positivity]

theorem branch_all (hr : ∀ s≥t, regular v s) (ht : ∀ s≥t, adequate B s)
    (hm : allowed M B t) (hα : binary α) (hβ : binary β)
    (hh : ∀ σ, follows M α σ → Routes.twoModes (v+1) C t i σ)
    (hp : p∈labels t i) (hf : space t (F ∪ {p})) :
    ∃ R, trajectory v t (tree M α (free B t) β i) (fun _ => p) F R := by
  refine simultaneous hr (prepared_tree ht hm hα hβ hh) ?_ ?_
  · simpa [tree,levels] using hf
  intro z hz
  obtain ⟨h₁,_⟩ := mem_product.mp hz
  have hu : z.1 = i := mem_singleton.mp h₁
  change p∈labels t z.1
  rwa [hu]

theorem universal_tree (a v B : ℕ) : ∀ᶠ t : ℕ in atTop,
    allowed (fixed B t) (B+4) t ∧
    ((Routes.excluded (v+1) (B+3) 0 0 t).card:ℝ)*(log t)^a ≤ t ∧
    ∀ i∈block t, i∉Routes.excluded (v+1) (B+3) 0 0 t →
      ∀ M : Mask, allowed M B t → ∀ E : Bits, binary E →
        ∃ α : Bits, binary α ∧ (∀ σ, follows M α σ → Alignment.accurate M E σ) ∧
          (labels t i).Nonempty ∧
          ∀ β : Bits, binary β → ∀ p∈labels t i,
            ∃ R, trajectory v t (tree M α (free B t) β i) (fun _ => p) ∅ R := by
  filter_upwards [Routes.almost_every a (v+1) B 0 0,eventually_regular v,adequate_late B]
    with t hh hr ht
  refine ⟨few_fixed ht,hh.1,?_⟩
  intro i hi he M hm E hE
  obtain ⟨α,hα,hs⟩ := hh.2 i hi he M hm E hE
  have hu : ∀ σ, follows M α σ → Routes.twoModes (v+1) 0 t i σ := by
    intro σ hσ
    exact (hs σ hσ).2 σ (fun k => (hσ k).1) (changes.same 0 σ) i
      (by rw [Nat.dist_self,Nat.cast_zero];positivity)
  have h₀ := ((hu α (fun k => ⟨hα k,fun _ => rfl⟩)).1.2.1 0).2.2.2.1
  refine ⟨α,hα,fun _ hσ => (hs _ hσ).1,?_,?_⟩
  · simpa [branch,scale] using h₀
  intro β hβ p hp
  exact branch_all hr ht hm hα hβ hu hp (by simpa using singleton_space (ht t le_rfl) p)

#print axioms prepared_tree
#print axioms singleton_space
#print axioms branch_all
#print axioms universal_tree
end
end Barycenter.Fresh

-- treeRead
namespace Barycenter.Fresh
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {t i j p s u h d r b a n m x e q k v B C D y z : ℕ}
variable {P Q J X F G : Finset ℕ} {mode : Bool}
variable {M N : Mask} {α β σ τ : Bits}
variable {R : ℕ → State Prefix}

def code (i : ℕ) (σ τ : Bits) (k : ℕ) : Prefix :=
  (branch i σ k,branch 0 τ k)

def result (R : ℕ → State Prefix) (i : ℕ) (σ τ : Bits) (k : ℕ) :=
  (R k).1 (code i σ τ k)

lemma on_tree (hσ : follows M α σ) (hτ : follows N β τ) (i k : ℕ) :
    code i σ τ k∈(tree M α N β i).nodes k :=
  mem_product.mpr ⟨level_membership hσ i k,level_membership hτ 0 k⟩

lemma prior_code (hσ : follows M α σ) (hτ : follows N β τ) (i k : ℕ) :
    (tree M α N β i).prior k (code i σ τ (k+1)) = code i σ τ k ∧
    (tree M α N β i).bit k (code i σ τ (k+1)) = σ k ∧
    (tree M α N β i).mode k (code i σ τ (k+1)) = decide (τ k=1) := by
  have h₁ := (hσ k).1
  have h₂ := (hτ k).1
  simp only [tree,code,branch,Prod.mk.injEq]
  rw [show (2*branch 0 τ k+τ k)%2=τ k by omega]
  exact ⟨⟨by omega,by omega⟩,by omega,rfl⟩

theorem read_tree (h : trajectory v t (tree M α N β i) (fun _ => p) F R)
    (hσ : follows M α σ) (hτ : follows N β τ) (k : ℕ) :
    (result R i σ τ 0).1 = p ∧
    (result R i σ τ k).1∈labels (scale t k) (branch i σ k) ∧
    outcome v (scale t k) (branch i σ k) (result R i σ τ k).1 (σ k) (decide (τ k=1))
      (result R i σ τ (k+1)).1 (result R i σ τ (k+1)).2 ∧
    (emitted (tree M α N β i) R k (code i σ τ (k+1))).card = 4 ∧
    Disjoint (emitted (tree M α N β i) R k (code i σ τ (k+1))) (F ∪ {p}) := by
  have hs := (h.2.1 k).2 _ (on_tree hσ hτ i k)
  obtain ⟨hu,hc,hf,_⟩ := never_repeat h k _ (on_tree hσ hτ i (k+1))
  obtain ⟨hp,he,hm⟩ := prior_code hσ hτ i k
  unfold inbound incoming at hu
  rw [hp,he,hm] at hu
  refine ⟨?_,hs,hu,hc,?_⟩
  · unfold result
    rw [h.1]
    rfl
  simpa [tree,levels] using hf

theorem diverged {σ' τ' : Bits} {l : ℕ}
    (h : trajectory v t (tree M α N β i) (fun _ => p) F R)
    (hσ : follows M α σ) (hτ : follows N β τ)
    (hσ' : follows M α σ') (hτ' : follows N β τ')
    (hd : k≠l ∨ ∃ u≤k, σ u≠σ' u ∨ τ u≠τ' u) :
    Disjoint (emitted (tree M α N β i) R k (code i σ τ (k+1)))
      (emitted (tree M α N β i) R l (code i σ' τ' (l+1))) := by
  refine (never_repeat h k _ (on_tree hσ hτ i (k+1))).2.2.2 l _
    (on_tree hσ' hτ' i (l+1)) ?_
  by_cases hkl : k=l
  · subst l
    right
    intro hh
    obtain ⟨u,hu,hne⟩ := hd.resolve_left (not_not.mpr rfl)
    have hu' : u < k+1 := by omega
    rcases hne with h₁|h₂
    · exact h₁ (branch_injective (fun j => (hσ j).1) (fun j => (hσ' j).1)
        (show branch i σ (k+1)=branch i σ' (k+1) from congrArg Prod.fst hh) u hu')
    exact h₂ (branch_injective (fun j => (hτ j).1) (fun j => (hτ' j).1)
      (show branch 0 τ (k+1)=branch 0 τ' (k+1) from congrArg Prod.snd hh) u hu')
  exact .inl hkl

#print axioms on_tree
#print axioms prior_code
#print axioms read_tree
#print axioms diverged
end
end Barycenter.Fresh
