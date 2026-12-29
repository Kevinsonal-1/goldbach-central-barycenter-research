-- Permanent transfer in intervals of adjacent rows with editable binary blocks.
-- Partial result for L-goldbach-gn11-central-barycenter. See SHADOW-REUSE.md.
-- Depends on the companion Shadow and its recursively checked prerequisites.
import Shadow

-- padSpread
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {t n p q i j e k a b c d : ℕ} {D : SetN} {M : Mask} {σ τ : Bits}


def jumps (c t : ℕ) :=
  ((range (⌊(log t)^c⌋₊+1)) ×ˢ (range (⌊(log t)^2⌋₊+1))).image
    fun x => 2^x.2*x.1

def spread (c : ℕ) (D : SetN) (t : ℕ) :=
  D t ∪ ((D t ×ˢ jumps c t).image fun x => x.1+x.2) ∪
        ((D t ×ˢ jumps c t).image fun x => x.1-x.2)

def layers (c : ℕ) (D : SetN) : ℕ → SetN
  | 0 => D
  | d+1 => spread c (layers c D d)

lemma floor_bound {x : ℝ} (hx : 1 ≤ x) : ((⌊x⌋₊+1:ℕ):ℝ) ≤ 2*x := by
  push_cast
  linarith only [hx,Nat.floor_le (by linarith : 0 ≤ x)]

lemma jumps_bound (c : ℕ) (hl : 1 ≤ log t) :
    ((jumps c t).card:ℝ) ≤ 4*(log t)^(c+2) := by
  have hh : (jumps c t).card ≤ (⌊(log t)^c⌋₊+1)*(⌊(log t)^2⌋₊+1) :=
    card_image_le.trans_eq (by rw [card_product,card_range,card_range])
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,pow_add]
  refine (mul_le_mul (floor_bound (one_le_pow₀ hl)) (floor_bound (one_le_pow₀ hl))
    (by positivity) (by positivity)).trans_eq ?_
  ring

lemma spread_bound (D : SetN) (c t : ℕ) (hl : 1 ≤ log t) :
    ((spread c D t).card:ℝ) ≤ 9*(D t).card*(log t)^(c+2) := by
  let U := (D t ×ˢ jumps c t).image fun x => x.1+x.2
  let V := (D t ×ˢ jumps c t).image fun x => x.1-x.2
  have hu : U.card ≤ (D t).card*(jumps c t).card := card_image_le.trans_eq (card_product _ _)
  have hv : V.card ≤ (D t).card*(jumps c t).card := card_image_le.trans_eq (card_product _ _)
  have hh : ((spread c D t).card:ℝ) ≤ (D t).card +
      2*((D t).card:ℝ)*(jumps c t).card := by
    exact_mod_cast (show (D t ∪ U ∪ V).card ≤ (D t).card + 2*(D t).card*(jumps c t).card by
      rw [mul_assoc]
      have := card_union_le (D t) U
      have := card_union_le (D t ∪ U) V
      omega)
  have hp := Nat.cast_nonneg (α:=ℝ) (D t).card
  linarith only [hh,mul_le_mul_of_nonneg_left (jumps_bound c hl) hp,
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=c+2) hl) hp]

lemma sparse_spread (h : Sparse 1 D) (c : ℕ) : Sparse 1 (spread c D) := by
  intro a
  filter_upwards [h ((c+2)+a+1),log_event 9] with t hh hl
  have hv : 1 ≤ log t := by linarith only [hl]
  have hp : 0 < log t := by linarith only [hl]
  rw [pow_succ,pow_add] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (spread_bound D c t hv) (pow_nonneg hp.le a),
    mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (D t).card * (log t)^(c+2)*(log t)^a by positivity)]

lemma sparse_layers (h : Sparse 1 D) (c d : ℕ) :
    Sparse 1 (layers c D d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact sparse_spread ih c

#print axioms sparse_layers
end
end Barycenter.Shadow

-- padJump
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {t n p q i j e k a b c d : ℕ} {D : SetN} {M : Mask} {σ τ : Bits}


lemma jump_mem {u v : ℕ} (hl : 4 ≤ log t) (hu : (u:ℝ) ≤ (log t)^c) (hv : 2^v ≤ t) :
    2^v*u ∈ jumps c t := by
  have hx := log_le_log (by positivity : 0 < (2:ℝ)^v)
    (by exact_mod_cast hv : (2:ℝ)^v ≤ t)
  rw [log_pow] at hx
  have h₂ := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h₂
  have h₀ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) v)
  have h : (v:ℝ) ≤ (log t)^2 := by nlinarith only [hl,h₀,hx,sq_nonneg (log t - 1)]
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu)),
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h))⟩,rfl⟩

lemma stay (h : i∉spread c D t) : i∉ D t :=
  fun hi => h (mem_union_left _ (mem_union_left _ hi))

lemma skip_layer (h : i∉layers c D (d+1) t) : i∉layers c D d t := stay h

lemma skip_all (h : i∉layers c D d t) : i∉D t := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih (skip_layer h)

lemma skip_extra (h : i∉layers c D (d+1) t) : i∉layers c D 1 t := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih (skip_layer h)

lemma jump_safe (h : i∉spread c D t) (hij : Nat.dist i j ∈ jumps c t) : j ∉ D t := by
  intro hj
  apply h
  rcases le_total j i with he|he
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(j,Nat.dist i j),mem_product.mpr ⟨hj,hij⟩,by dsimp;unfold Nat.dist;omega⟩))
  exact mem_union_right _ (mem_image.mpr
    ⟨(j,Nat.dist i j),mem_product.mpr ⟨hj,hij⟩,by dsimp;unfold Nat.dist;omega⟩)

lemma hop (h : i∉layers c D (d+1) t) (hij : Nat.dist i j ∈ jumps c t) :
    j∉layers c D d t := jump_safe h hij

lemma scale_ge (ht : 1 ≤ t) (k : ℕ) : 2^k ≤ scale t k :=
  Nat.le_mul_of_pos_right _ ht

lemma branch_dist (σ : Bits) (i j k : ℕ) :
    Nat.dist (branch i σ k) (branch j σ k) = 2^k*Nat.dist i j := by
  induction k with
  | zero => simp [branch]
  | succ k ih =>
    rw [branch,branch,pow_succ',mul_assoc,←ih]
    unfold Nat.dist
    omega

lemma branch_block (hi : i∈block t) (hs : ∀ k, σ k ≤ 1) (k : ℕ) :
    branch i σ k ∈ block (scale t k) := by
  induction k with
  | zero => simpa only [branch,scale,pow_zero,one_mul] using hi
  | succ k ih =>
    rw [branch,scale_succ]
    exact next_row ih (hs k)

#print axioms jump_mem
#print axioms branch_dist
end
end Barycenter.Shadow

-- padEdit
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {t n p q i j e k a b c d : ℕ} {D : SetN} {M : Mask} {σ τ : Bits}


def binary (σ : Bits) := ∀ k, σ k ≤ 1
def differs (σ τ : Bits) (U : Finset ℕ) := ∀ k, k∉U → σ k=τ k

lemma branch_prefix (h : ∀ j<k, σ j = τ j) (i : ℕ) :
    branch i σ k = branch i τ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [branch,branch,h k (by omega),ih (fun j hj => h j (by omega))]

lemma one_dist {u : ℕ} (hs : binary σ) (ht : binary τ)
    (hd : ∀ j, j ≠ u → σ j=τ j) (i k : ℕ) :
    branch i σ k = branch i τ k ∨
    ∃ j≤k, Nat.dist (branch i σ k) (branch i τ k) = 2^j := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [branch,branch]
    by_cases h : k=u
    · rw [branch_prefix (k:=k) (σ:=σ) (τ:=τ) (fun j hj => hd j (by omega : j ≠ u)) i]
      by_cases he : σ k=τ k
      · exact Or.inl (by rw [he])
      have := hs k
      have := ht k
      exact Or.inr ⟨0,by omega,by rw [pow_zero];unfold Nat.dist;omega⟩
    rw [hd k h]
    rcases ih with hh|⟨j,hj,he⟩
    · exact Or.inl (by rw [hh])
    refine Or.inr ⟨j+1,by omega,?_⟩
    rw [pow_succ',←he]
    unfold Nat.dist
    omega

def clear (D : SetN) (t i : ℕ) (σ : Bits) := ∀ k, branch i σ k ∉ D (scale t k)

lemma one_step {u : ℕ} (hs : binary σ) (hu : binary τ)
    (hd : ∀ j, j ≠ u → σ j=τ j)
    (ht : 1≤t) (hl : 4 ≤ log t)
    (hv : clear (layers c D (d+1)) t i σ) :
    clear (layers c D d) t i τ := by
  intro k
  rcases one_dist hs hu hd i k with hh|⟨j,hj,he⟩
  · rw [←hh]
    exact skip_layer (hv k)
  refine hop (hv k) ?_
  rw [he]
  have h₀ : 4 ≤ log (scale t k) := by linarith [scale_log hl k, Nat.cast_nonneg (α:=ℝ) k]
  have hm := jump_mem (c:=c) (u:=1) h₀
    (by rw [Nat.cast_one];exact one_le_pow₀ (by linarith only [h₀]))
    ((Nat.pow_le_pow_right (by decide : 0<2) hj).trans (scale_ge ht k))
  rwa [mul_one] at hm

lemma finite_edits (ht : 1≤t) (hl : 4 ≤ log t)
    (hs : binary σ) (hu : binary τ)
    {U : Finset ℕ} (h : differs σ τ U) (hc : U.card ≤ d)
    (hv : clear (layers c D (d+1)) t i σ) :
    clear (layers c D 1) t i τ := by
  induction U using Finset.induction_on generalizing d σ with
  | empty =>
    have he : σ = τ := funext fun k => h k (notMem_empty _)
    subst τ
    exact fun k => skip_extra (hv k)
  | @insert u U hn ih =>
    rw [card_insert_of_notMem hn] at hc
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    let ρ : Bits := fun j => if j=u then τ j else σ j
    have hb : binary ρ := by
      intro j
      unfold ρ
      split
      · exact hu j
      exact hs j
    have h₁ : ∀ j, j≠u → σ j=ρ j := fun j hj => by simp [ρ,hj]
    have h₂ : differs ρ τ U := by
      intro j hj
      unfold ρ
      split
      · rfl
      next he => exact h j (fun h' => (mem_insert.mp h').elim he hj)
    exact ih (d:=d) hb h₂ (by omega) (one_step hs hb h₁ ht hl hv)

#print axioms finite_edits
end
end Barycenter.Shadow

-- padZone
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {t n p q i j e k a b c d : ℕ} {D : SetN} {M : Mask} {σ τ : Bits}


def edges (t : ℕ) : Finset ℕ := {4*t,5*t}
def guarded (t : ℕ) := bad t ∪ edges t

lemma sparse_guarded : Sparse 1 guarded := by
  refine bad_sparse.union (G:=edges) ?_
  intro a
  filter_upwards [Twin.slow (a+1),log_event 2] with t ht hl
  have he : ((edges t).card:ℝ) ≤ 2 := by
    have hh := card_insert_le (4*t) ({5*t} : Finset ℕ)
    rw [card_singleton] at hh
    exact_mod_cast (show (edges t).card ≤ 2 from hh)
  rw [pow_succ] at ht
  rw [pow_one]
  linarith only [ht,mul_le_mul_of_nonneg_right he (pow_nonneg (log_natCast_nonneg t) a),
    mul_le_mul_of_nonneg_left hl (pow_nonneg (log_natCast_nonneg t) a)]

lemma quiet (ht : 1≤t) (hl : 4≤log t) (hi : i ∈ block t)
    (hv : i∉layers c guarded 1 t) (hj : (Nat.dist i j:ℝ) ≤ (log t)^c) :
    j∈block t ∧ j∉bad t := by
  have hh (u : ℕ) (h : (Nat.dist i u:ℝ) ≤ (log t)^c) : u∉guarded t := by
    have hx := jump_mem (v:=0) hl h (by rw [pow_zero];exact ht)
    rw [pow_zero,one_mul] at hx
    exact hop (d:=0) hv hx
  have hb := mem_Ico.mp hi
  have hs (u : ℕ) (he : u∈edges t) : Nat.dist i j < Nat.dist i u :=
    lt_of_not_ge fun hm => hh u ((Nat.cast_le.mpr hm).trans hj) (mem_union_right _ he)
  have h₀ := hs (4*t) (mem_insert_self _ _)
  have h₁ := hs (5*t) (mem_insert_of_mem (mem_singleton_self _))
  unfold Nat.dist at h₀ h₁
  exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun e => hh j hj (mem_union_left _ e)⟩

lemma relocate (ht : 1≤t) (hl : 4≤log t)
    (hj : (Nat.dist i j:ℝ) ≤ (log t)^c)
    (hv : clear (layers c D (d+1)) t i σ) :
    clear (layers c D d) t j σ := by
  intro k
  refine hop (hv k) ?_
  rw [branch_dist]
  have hm : log t ≤ log (scale t k) := log_le_log (by positivity)
    (Nat.cast_le.mpr (show t ≤ scale t k from Nat.le_mul_of_pos_left _ (by positivity)))
  exact jump_mem (hl.trans hm)
    (hj.trans (pow_le_pow_left₀ (log_natCast_nonneg _) hm _)) (scale_ge ht k)

def zone (c t i : ℕ) (σ : Bits) :=
  ∀ k j : ℕ, (Nat.dist (branch i σ k) j:ℝ) ≤ (log (scale t k))^c →
    j ∈ block (scale t k) ∧ j ∉ bad (scale t k)

lemma zone_of (ht : 1≤t) (hl : 4≤log t) (hi : i∈block t) (hs : binary σ)
    (hv : clear (layers c guarded 1) t i σ) : zone c t i σ := by
  intro k j hj
  have h₀ : 4 ≤ log (scale t k) := by linarith [scale_log hl k, Nat.cast_nonneg (α:=ℝ) k]
  have h₁ := ht.trans (show t ≤ scale t k from Nat.le_mul_of_pos_left _ (by positivity))
  exact quiet h₁ h₀ (branch_block hi hs k) (hv k) hj

lemma zone_healthy (hr : ∀ s≥t, ready s) (hs : binary σ) (h : zone c t i σ) :
    healthy t i σ := by
  intro k
  have hh (k : ℕ) := h k (branch i σ k) (by rw [Nat.dist_self,Nat.cast_zero];positivity)
  obtain ⟨h₁,h₂⟩ := hh k
  have h₃ := (hh (k+1)).2
  rw [branch,scale_succ] at h₃
  have hl : t ≤ scale t k := Nat.le_mul_of_pos_left t (by positivity)
  obtain ⟨h₄,h₅,h₆,h₇⟩ := hr _ hl _ h₁ h₂
  exact ⟨hs k,h₁,h₄,h₅,h₆,fun p hp => h₇ p hp _ (hs k) h₃⟩

#print axioms sparse_guarded
#print axioms quiet
#print axioms zone_healthy
end
end Barycenter.Shadow

-- padFinal
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {t n p q i j e k a b c d : ℕ} {D : SetN} {M : Mask} {σ τ : Bits}


def secure (c t i : ℕ) (σ : Bits) :=
  zone c t i σ ∧ healthy t i σ ∧ ∀ p∈labels t i, track t i p σ

def resistant (b c d t i : ℕ) :=
  ∀ M : Mask, allowed M b t → ∃ x : Bits, binary x ∧
    ∀ σ : Bits, follows M x σ →
    ∀ U : Finset ℕ, U.card ≤ d → ∀ τ : Bits, binary τ → differs σ τ U →
    ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log t)^c → secure c t j τ

def avoid (b c d : ℕ) := fence (layers c guarded (d+2)) b

lemma avoid_small (b c d : ℕ) : Sparse 1 (avoid b c d) :=
  sparse_fence (sparse_layers sparse_guarded c _) b

lemma resistance (ht : 1≤t) (hl : 4 ≤ log t) (hr : ∀ s≥t, ready s)
    (hi : i∈block t) (hv : i∉avoid b c d t) :
    resistant b c d t i := by
  let D := layers c guarded (d+2)
  have hv' : i∉D t := light_safe (light_start hi hv)
    (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ (by linarith only [hl]))
    (mem_singleton_self _)
  intro M hm
  refine ⟨base D M b t i,fun _ => pick_ok ..,?_⟩
  intro σ hσ U hu τ hτ he j hj
  have h₁ : clear D t i σ :=
    fun k => (all_changes (D:=D) hi hv hm hσ k).2
  have h₂ : clear (layers c guarded (d+1)) t j σ := relocate ht hl hj h₁
  have h₃ := finite_edits ht hl (fun k => (hσ k).1) hτ he hu h₂
  obtain ⟨h₄,_⟩ := quiet ht hl hi (skip_extra (d:=d+1) hv') hj
  have hz := zone_of ht hl h₄ hτ h₃
  have hh := zone_healthy hr hτ hz
  exact ⟨hz,hh,fun _ hp => walk_track hh hp⟩

theorem durable (a b c d : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((avoid b c d t).card:ℝ)*(log t)^a ≤ t ∧
      ∀ i∈block t, i∉avoid b c d t → resistant b c d t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp prepared
  filter_upwards [avoid_small b c d a,eventually_ge_atTop (N+1),log_event 4]
    with t he ht hl
  rw [pow_one] at he
  exact ⟨he,fun _ hi hv => resistance (by omega) hl (fun s hs => hN s (by omega)) hi hv⟩

theorem every_interval (a b c d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧ resistant b c d (n/8) i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sparse_near (avoid_small b c d) a).and (durable a b c d))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n ht he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ block (n/8) := mem_Ico.mpr ⟨by omega,by omega⟩
  have hn := hN (n/8) (by omega)
  obtain ⟨j,hj,hv,hd⟩ := hn.1 _ hi
  rw [show 2*(n/2) = n by omega] at hd
  exact ⟨j,hj,hd,hn.2.2 j hj hv⟩

theorem one_template (a c d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧
        ∀ M : Mask, spaced M → ∃ x : Bits, binary x ∧
          ∀ v : Bits, binary v →
          ∀ U : Finset ℕ, U.card ≤ d →
          ∀ τ : Bits, binary τ → differs (overwrite M x v) τ U →
          ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log (n/8:ℕ))^c → secure c (n/8) j τ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_event 4)
  filter_upwards [every_interval a 2 c d,eventually_ge_atTop (8*N)] with n hn ht he
  obtain ⟨i,hi,hd,h⟩ := hn he
  refine ⟨i,hi,hd,fun M hm => ?_⟩
  obtain ⟨x,hx,hs⟩ := h M (spaced_allowed hm (hN _ (by omega)))
  exact ⟨x,hx,fun v hv => hs _ (overwrite_ok hx hv M)⟩

#print axioms durable
#print axioms every_interval
#print axioms one_template
end
end Barycenter.Shadow

-- padPatch
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {t n p q i j e k a b c d : ℕ} {D : SetN} {M : Mask} {σ τ : Bits}


def patch (t c : ℕ) (σ τ : Bits) :=
  ∃ m w : ℕ, (2:ℝ)^w ≤ (log (scale t m))^c ∧
    ∀ k, k < m ∨ m+w ≤ k → σ k = τ k

inductive changes (t c : ℕ) : ℕ → Bits → Bits → Prop
  | same (d : ℕ) (σ : Bits) : changes t c d σ σ
  | next {d : ℕ} {σ ρ τ : Bits} (hρ : binary ρ) (h₀ : patch t c σ ρ)
      (h : changes t c d ρ τ) : changes t c (d+1) σ τ

lemma growing_log (ht : 1≤t) {m : ℕ} (hm : m≤k) :
    log (scale t m) ≤ log (scale t k) := by
  unfold scale
  exact log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm)))

lemma before_delta {m : ℕ} (hi : branch i σ m = branch i τ m)
    (hs : binary σ) (hu : binary τ) (r : ℕ) :
    Nat.dist (branch i σ (m+r)) (branch i τ (m+r)) < 2^r := by
  induction r with
  | zero => simp [hi]
  | succ r ih =>
    have := hs (m+r)
    have := hu (m+r)
    rw [←add_assoc,branch,branch,pow_succ']
    unfold Nat.dist at *
    omega

lemma after_delta {m : ℕ} (h : ∀ k≥m, σ k = τ k) (i r : ℕ) :
    Nat.dist (branch i σ (m+r)) (branch i τ (m+r)) =
      2^r * Nat.dist (branch i σ m) (branch i τ m) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [←add_assoc,branch,branch,h (m+r) (by omega),pow_succ',mul_assoc,←ih]
    unfold Nat.dist
    omega

lemma patch_safe (hs : binary σ) (hu : binary τ) (hp : patch t c σ τ)
    (ht : 1≤t) (hl : 4≤log t)
    (hv : clear (layers c D (d+1)) t i σ) :
    clear (layers c D d) t i τ := by
  intro k
  obtain ⟨m,w,hw,he⟩ := hp
  by_cases h : k ≤ m
  · have hh : branch i σ k = branch i τ k :=
      branch_prefix (fun j hj => he j (Or.inl (by omega))) _
    rw [←hh]
    exact skip_layer (hv k)
  have h₀ : 4 ≤ log (scale t k) := by linarith [scale_log hl k,Nat.cast_nonneg (α:=ℝ) k]
  have h₁ : branch i σ m = branch i τ m :=
    branch_prefix (fun j hj => he j (Or.inl hj)) _
  have h₂ : (2:ℝ)^w ≤ (log (scale t k))^c :=
    hw.trans (pow_le_pow_left₀ (log_natCast_nonneg _) (growing_log ht (by omega)) c)
  let r := min (k-m) w
  have hr : m+r ≤ k := by unfold r;omega
  have hd : (Nat.dist (branch i σ (m+r)) (branch i τ (m+r)):ℝ) ≤ (log (scale t k))^c := by
    have h' : Nat.dist (branch i σ (m+r)) (branch i τ (m+r)) ≤ 2^w :=
      (before_delta h₁ hs hu r).le.trans (Nat.pow_le_pow_right (by decide) (min_le_right _ _))
    exact le_trans (by exact_mod_cast h') h₂
  have hx : Nat.dist (branch i σ k) (branch i τ k) =
      2^(k-(m+r)) * Nat.dist (branch i σ (m+r)) (branch i τ (m+r)) := by
    by_cases hz : m+r=k
    · rw [hz,Nat.sub_self,pow_zero,one_mul]
    have htau : ∀ u≥m+r, σ u = τ u := fun u hu' => he u (Or.inr (by unfold r at *;omega))
    have hh := after_delta htau i (k-(m+r))
    rwa [Nat.add_sub_of_le hr] at hh
  refine hop (hv k) ?_
  rw [hx]
  exact jump_mem h₀ hd ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (scale_ge ht k))

lemma patches_safe (ht : 1≤t) (hl : 4 ≤ log t)
    (hs : binary σ) (hp : changes t c d σ τ)
    (hv : clear (layers c D (d+1)) t i σ) :
    clear (layers c D 1) t i τ := by
  induction hp with
  | same => exact fun k => skip_extra (hv k)
  | next hρ he _ ih => exact ih hρ (patch_safe hs hρ he ht hl hv)

#print axioms patch_safe
#print axioms patches_safe
end
end Barycenter.Shadow

-- padBlock
namespace Barycenter.Shadow
open Finset Real Filter Barycenter.P2Rows Barycenter.AbundantTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {t n p q i j e k a b c d : ℕ} {D : SetN} {M : Mask} {σ τ : Bits}


def strongZone (c t i : ℕ) (σ : Bits) :=
  ∀ k j : ℕ, (Nat.dist (branch i σ k) j:ℝ) ≤ (log (scale t k))^c →
    let s := scale t k
    j∈block s ∧ 262144 ≤ 2*j ∧ (labels s j).Nonempty ∧
    ample (parents (2*j)) (labels s j) s 2 5 ∧
    ∀ p∈labels s j, ∀ e≤1,
      (Nat.dist (branch i σ (k+1)) (2*j+e):ℝ) ≤ (log (scale t (k+1)))^c →
      success s j p e

lemma region (hr : ∀ s≥t, ready s) (h : zone c t i σ) :
    strongZone c t i σ := by
  intro k j hj
  obtain ⟨h₁,h₂⟩ := h k j hj
  have hs : t ≤ scale t k := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hr _ hs j h₁ h₂
  refine ⟨h₁,h₃,h₄,h₅,fun p hp e he hv => h₆ p hp e he ?_⟩
  have hu := (h (k+1) (2*j+e) hv).2
  rwa [scale_succ] at hu

def changeable (b c d t i : ℕ) :=
  ∀ M : Mask, allowed M b t → ∃ x : Bits, binary x ∧
    ∀ σ : Bits, follows M x σ →
    ∀ τ : Bits, binary τ → changes t c d σ τ →
    ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log t)^c →
      secure c t j τ ∧ strongZone c t j τ

theorem changeable_of (ht : 1≤t) (hl : 4 ≤ log t) (hr : ∀ s≥t, ready s)
    (hi : i∈block t) (hv : i∉avoid b c d t) :
    changeable b c d t i := by
  let D := layers c guarded (d+2)
  have hv' : i∉D t := light_safe (light_start hi hv)
    (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ (by linarith only [hl]))
    (mem_singleton_self _)
  intro M hm
  refine ⟨base D M b t i,fun _ => pick_ok ..,?_⟩
  intro σ hσ τ hτ he j hj
  have h₁ : clear D t i σ :=
    fun k => (all_changes (D:=D) hi hv hm hσ k).2
  have h₂ : clear (layers c guarded (d+1)) t j σ := relocate ht hl hj h₁
  have h₃ := patches_safe ht hl (fun k => (hσ k).1) he h₂
  obtain ⟨h₄,_⟩ := quiet ht hl hi (skip_extra (d:=d+1) hv') hj
  have hz := zone_of ht hl h₄ hτ h₃
  have hh := zone_healthy hr hτ hz
  exact ⟨⟨hz,hh,fun _ hp => walk_track hh hp⟩,region hr hz⟩

theorem block_changes (a b c d : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((avoid b c d t).card:ℝ)*(log t)^a ≤ t ∧
      ∀ i∈block t, i∉avoid b c d t → changeable b c d t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp prepared
  filter_upwards [avoid_small b c d a,eventually_ge_atTop (N+1),log_event 4]
    with t he ht hl
  rw [pow_one] at he
  exact ⟨he,fun _ hi hv => changeable_of (by omega) hl (fun s hs => hN s (by omega)) hi hv⟩

theorem all_intervals (a b c d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧ changeable b c d (n/8) i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sparse_near (avoid_small b c d) a).and (block_changes a b c d))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n ht he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ block (n/8) := mem_Ico.mpr ⟨by omega,by omega⟩
  have hn := hN (n/8) (by omega)
  obtain ⟨j,hj,hv,hd⟩ := hn.1 _ hi
  rw [show 2*(n/2) = n by omega] at hd
  exact ⟨j,hj,hd,hn.2.2 j hj hv⟩

#print axioms region
#print axioms block_changes
#print axioms all_intervals
end
end Barycenter.Shadow
