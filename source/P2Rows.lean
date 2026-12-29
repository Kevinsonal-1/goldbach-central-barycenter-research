-- Positive supply on each surviving row and prime column, common partners and packings.
-- Partial result for L-goldbach-gn11-central-barycenter. See README.md.
-- Depends on the companion AbundantTwo and its recursively checked prerequisites.
import AbundantTwo

-- rowHead
namespace Barycenter.P2Rows
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {t n p s a b : ℕ}


def parents (n : ℕ) := (range n).filter fun p => Pair n p ∧ Mid n p

def primes (t : ℕ) := (Ioo (4*t) (5*t)).filter Nat.Prime

lemma parent_mem : p ∈ parents n ↔ Pair n p ∧ Mid n p := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr h.1.1,h⟩

lemma prime_mem : p ∈ primes t ↔ 4*t < p ∧ p < 5*t ∧ p.Prime := by
  simp only [primes,mem_filter,mem_Ioo,and_assoc]

lemma parents_of_primes (hp : p ∈ primes t) (hs : s ∈ primes t) :
    8*t ≤ p+s ∧ p+s < 10*t ∧ Even (p+s) ∧ p ∈ parents (p+s) := by
  obtain ⟨h₁,h₂,h₃⟩ := prime_mem.mp hp
  obtain ⟨h₄,h₅,h₆⟩ := prime_mem.mp hs
  obtain ⟨u,hu⟩ := h₃.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := h₆.odd_of_ne_two (by omega)
  exact ⟨by omega,by omega,by rw [Nat.even_iff];omega,
    parent_mem.mpr ⟨⟨by omega,h₃,by simpa using h₆⟩,by unfold Mid;omega⟩⟩

lemma parent_flip (hp : p ∈ parents n) : n-p ∈ parents n := by
  obtain ⟨hp,hm⟩ := parent_mem.mp hp
  exact parent_mem.mpr ⟨pair_flip hp,mid_flip hm⟩

lemma parents_lower (ht : 32 ≤ t) (hn : 8*t ≤ n) (hu : n < 10*t) (he : Even n)
    (hh : n ∉ Twin.holes (8*t)) :
    (t:ℝ) ≤ 16*(parents n).card * (log t)^2 := by
  have hx : 256 ≤ 8*t := by omega
  obtain ⟨i,hi,ha,hb⟩ := Twin.locating (y:=n) hx (by omega) (by omega)
  let N := Twin.scale (8*t) i
  have hv : N ≤ 8*t := (Twin.scale_bounds hx hi).2
  change 4*N ≤ 3*n at ha
  change 2*n ≤ 3*N at hb
  have hs : (N:ℝ) ≤ 16*(Diagonal.heads N n).card*(log N)^2 := by
    by_contra! h
    exact hh (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨by change N<n;omega,by change n≤N+N;omega⟩,he,ha,hb,h⟩⟩)
  have hm : Diagonal.heads N n ⊆ parents n := by
    intro p hp
    obtain ⟨hp,hr,h₁,h₂⟩ := mem_filter.mp hp
    have := mem_Icc.mp hp
    exact parent_mem.mpr ⟨⟨by omega,h₁,h₂⟩,by unfold Mid;omega⟩
  have hl : log N ≤ 2*log t := by
    have hu' : (N:ℝ) ≤ (t:ℝ)^2 := by
      exact_mod_cast (show N ≤ t^2 by nlinarith)
    have hp : 0 < N := by omega
    have h := log_le_log (by positivity) hu'
    rwa [log_pow,Nat.cast_ofNat] at h
  have hm' : (t:ℝ)*4 ≤ N := by exact_mod_cast (show t*4 ≤ N by omega)
  have hc : ((Diagonal.heads N n).card:ℝ) ≤ (parents n).card := by
    exact_mod_cast card_le_card hm
  have hw := mul_le_mul hc (pow_le_pow_left₀ (log_natCast_nonneg _) hl 2)
    (sq_nonneg _) (Nat.cast_nonneg _)
  linarith only [hm',hs,hw]

lemma primes_lower : ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ 16*(primes t).card * log t := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp Diagonal.slice_lower
  filter_upwards [eventually_ge_atTop (4*a),eventually_ge_atTop 64] with t ht ht'
  let v := t/4+1
  have hv : t ≤ 4*v := by unfold v;omega
  have hv' : v ≤ t := by unfold v;omega
  have hm : Diagonal.slice v ⊆ primes t := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    have ha := mem_Ioc.mp hp
    unfold v at ha
    exact prime_mem.mpr ⟨by omega, by omega,hh⟩
  have hs : ((48*v:ℕ):ℝ) ≤ (t:ℝ)^2 := by
    exact_mod_cast (show 48*v ≤ t^2 by nlinarith)
  have hx := log_le_log (by unfold v; positivity) hs
  rw [Real.log_pow,Nat.cast_ofNat] at hx
  have h₁ := ha v (by unfold v; omega)
  have h₂ : (t:ℝ) ≤ 4*v := by exact_mod_cast hv
  have h₃ : ((Diagonal.slice v).card:ℝ) ≤ (primes t).card := by exact_mod_cast card_le_card hm
  linarith only [h₁,h₂,mul_le_mul h₃ hx (log_natCast_nonneg _) (Nat.cast_nonneg _)]

#print axioms parents_lower
#print axioms primes_lower
end
end Barycenter.P2Rows

-- rowThin
namespace Barycenter.P2Rows
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
variable {t n p s a b : ℕ}


abbrev Edge := ℕ × ℕ
abbrev SetN := ℕ → Finset ℕ
abbrev SetE := ℕ → Finset Edge

variable {α β : Type} {k : ℕ}

def Sparse (k : ℕ) (F : ℕ → Finset α) :=
  ∀ A : ℕ, ∀ᶠ t : ℕ in atTop, ((F t).card:ℝ)*(log t)^A ≤ (t:ℝ)^k

lemma log_event (C : ℝ) : ∀ᶠ t : ℕ in atTop, C ≤ log t :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C

lemma Sparse.map [DecidableEq β] {F : ℕ → Finset α} (h : Sparse k F) (f : α → β) :
    Sparse k (fun t => (F t).image f) := by
  intro A
  filter_upwards [h A] with t hh
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
    (pow_nonneg (log_natCast_nonneg _) A)).trans hh

lemma Sparse.union [DecidableEq α] {F G : ℕ → Finset α} (hf : Sparse k F) (hg : Sparse k G) :
    Sparse k (fun t => F t ∪ G t) := by
  intro A
  filter_upwards [hf (A+1),hg (A+1),log_event 2] with t h₁ h₂ hl
  have hp : 0 ≤ log t := log_natCast_nonneg _
  rw [pow_succ] at h₁ h₂
  have hc : ((F t ∪ G t).card:ℝ) ≤ ((F t).card:ℝ) + ((G t).card:ℝ) := by
    exact_mod_cast card_union_le _ _
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (log t)^A*log t by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ ((F t ∪ G t).card:ℝ)*(log t)^A by positivity)]

def reflected (x : Edge) := (x.1,x.1-x.2)
def together (F : SetE) (t : ℕ) := F t ∪ (F t).image reflected

def fiber (F : Finset Edge) (axis : Edge → ℕ) (i : ℕ) := F.filter (fun x => axis x = i)

def crowded (F : SetE) (axis : Edge → ℕ) (a t : ℕ) :=
  (range (10*t)).filter fun i => (t:ℝ) < ((fiber (F t) axis i).card:ℝ)*(log t)^a

lemma Sparse.crowded {F : SetE} (h : Sparse 2 F) (axis : Edge → ℕ) (a : ℕ) :
    Sparse 1 (crowded F axis a) := by
  intro A
  filter_upwards [h (a+A),eventually_ge_atTop (1:ℕ)] with t hh ht
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have hl := log_natCast_nonneg t
  let W := P2Rows.crowded F axis a t
  have hc : (∑ i∈W,((fiber (F t) axis i).card:ℝ)) ≤ ((F t).card:ℝ) := by
    have h₁ := sum_card_fiberwise_eq_card_filter (F t) W axis
    exact_mod_cast (show ∑ i∈W,(fiber (F t) axis i).card ≤ (F t).card by
      unfold fiber; rw [h₁];exact card_le_card (filter_subset _ _))
  have h₂ : (W.card:ℝ)*t ≤ ((F t).card:ℝ)*(log t)^a := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun i => ((fiber (F t) axis i).card:ℝ)*(log t)^a)
      fun i hi => (mem_filter.mp hi).2.le).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  rw [pow_add] at hh
  rw [pow_one]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh,mul_le_mul_of_nonneg_right h₂ (pow_nonneg hl A)]

lemma sparse_holes : Sparse 1 (fun t => Twin.holes (8*t)) := by
  intro A
  obtain ⟨u,hu⟩ := eventually_atTop.mp (Twin.exceptions (A+1))
  filter_upwards [eventually_ge_atTop (u+1),log_event 8] with t ht hl
  have h := hu (8*t) (by omega)
  have hp : 0 < t := by omega
  have hm : log t ≤ log ((8*t:ℕ):ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (show t ≤ 8*t by omega))
  have hg := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg _) hm (A+1))
    (Nat.cast_nonneg (α:=ℝ) (Twin.holes (8*t)).card)).trans h
  rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at hg
  rw [pow_one]
  linarith only [hg,mul_le_mul_of_nonneg_left hl
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Twin.holes (8*t)).card)
      (pow_nonneg (log_natCast_nonneg t) A))]

def blockedRows (F : SetE) (a t : ℕ) :=
  Twin.holes (8*t) ∪ crowded (together F) Prod.fst a t

def blockedCols (F : SetE) (a t : ℕ) :=
  crowded (together F) Prod.snd a t

lemma sparse_rows {F : SetE} (h : Sparse 2 F) (a : ℕ) :
    Sparse 1 (blockedRows F a) :=
  sparse_holes.union ((h.union (h.map reflected)).crowded Prod.fst a)

lemma sparse_cols {F : SetE} (h : Sparse 2 F) (a : ℕ) :
    Sparse 1 (blockedCols F a) :=
  (h.union (h.map reflected)).crowded Prod.snd a

#print axioms sparse_rows
#print axioms sparse_cols
end
end Barycenter.P2Rows

-- rowCover
namespace Barycenter.P2Rows
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {t n p s a b : ℕ}


variable {F : SetE}

def safe (F : SetE) (a t n p : ℕ) : Prop :=
  n ∉ blockedRows F a t ∧ p ∉ blockedCols F a t ∧ n-p ∉ blockedCols F a t ∧
    p ≠ n-p ∧ (n,p) ∉ together F t

def row (F : SetE) (a t n : ℕ) := (parents n).filter (safe F a t n)
def col (F : SetE) (a t p : ℕ) := (primes t).filter fun s => safe F a t (p+s) p

lemma safe.flip (h : safe F a t n p) (hp : p < n) : safe F a t n (n-p) := by
  have he : n-(n-p) = p := by omega
  refine ⟨h.1,h.2.2.1,by rw [he];exact h.2.1,by rw [he];exact h.2.2.2.1.symm,?_⟩
  intro hv
  apply h.2.2.2.2
  rcases mem_union.mp hv with hh|hh
  · exact mem_union_right _ (mem_image.mpr ⟨(n,n-p),hh,by simp [reflected,he]⟩)
  obtain ⟨⟨m,q⟩,hm,hq⟩ := mem_image.mp hh
  simp only [reflected,Prod.mk.injEq] at hq
  obtain ⟨rfl,hq⟩ := hq
  exact mem_union_left _ (by rwa [show p=q by omega])

lemma cover_bound (U : Finset ℕ) (B : Finset Edge) (C D : Finset ℕ)
    (f : ℕ → Edge) (g h : ℕ → ℕ) (d : ℕ)
    (hf : Set.InjOn f U) (hg : Set.InjOn g U) (hh : Set.InjOn h U)
    (hc : ∀ x∈U, f x ∈ B ∨ g x ∈ C ∨ h x ∈ D ∨ x=d) :
    (U.card:ℝ) ≤ B.card + ((C.card:ℝ) + (D.card:ℝ) + 1) := by
  let A := U.filter fun x => f x ∈ B
  let M := U.filter fun x => g x ∈ C
  let N := U.filter fun x => h x ∈ D
  have ha : A.card ≤ B.card := card_le_card_of_injOn f
    (fun _ hu => (mem_filter.mp hu).2) (hf.mono fun _ hu => (mem_filter.mp hu).1)
  have hm : M.card ≤ C.card := card_le_card_of_injOn g
    (fun _ hu => (mem_filter.mp hu).2) (hg.mono fun _ hu => (mem_filter.mp hu).1)
  have hn : N.card ≤ D.card := card_le_card_of_injOn h
    (fun _ hu => (mem_filter.mp hu).2) (hh.mono fun _ hu => (mem_filter.mp hu).1)
  have hus : U ⊆ A ∪ ((M ∪ N) ∪ {d}) := by
    intro x hx
    simp only [A,M,N,mem_union,mem_filter,mem_singleton,hx,true_and]
    exact (hc x hx).imp_right fun he => by tauto
  have hu := card_le_card hus
  have he := card_union_le A ((M ∪ N) ∪ {d})
  have hw := card_union_le (M ∪ N) {d}
  rw [card_singleton] at hw
  exact_mod_cast (show U.card ≤ B.card + (C.card + D.card + 1) by
    have := card_union_le M N
    omega)

lemma row_cover (h : n ∉ blockedRows F a t) :
    (((parents n \ row F a t n).card):ℝ) ≤
      (fiber (together F t) Prod.fst n).card +
        (((blockedCols F a t).card:ℝ) + ((blockedCols F a t).card:ℝ) + 1) := by
  apply cover_bound _ _ _ _ (fun x => (n,x)) id (fun x => n-x) (n/2)
  · intro x _ y _ hxy
    exact congrArg Prod.snd hxy
  · exact Function.injective_id.injOn
  · intro x hx y hy hxy
    have := (parent_mem.mp (mem_sdiff.mp hx).1).1.1
    have := (parent_mem.mp (mem_sdiff.mp hy).1).1.1
    dsimp only at hxy
    omega
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    dsimp only [id]
    by_contra! hb
    apply hx'
    exact mem_filter.mpr ⟨hx,h,hb.2.1,hb.2.2.1,
      by have := (parent_mem.mp hx).1.1;omega,
      fun hv => hb.1 (mem_filter.mpr ⟨hv,rfl⟩)⟩

lemma col_cover (h : p ∉ blockedCols F a t) :
    (((primes t \ col F a t p).card):ℝ) ≤
      (fiber (together F t) Prod.snd p).card +
        (((blockedRows F a t).card:ℝ) + ((blockedCols F a t).card:ℝ) + 1) := by
  apply cover_bound _ _ _ _ (fun s => (p+s,p)) (fun s => p+s) id p
  · intro x _ y _ hxy
    exact Nat.add_left_cancel (congrArg Prod.fst hxy)
  · intro x _ y _ hxy
    exact Nat.add_left_cancel hxy
  · exact Function.injective_id.injOn
  intro s hs
  obtain ⟨hs,hs'⟩ := mem_sdiff.mp hs
  dsimp only [id]
  by_contra! hb
  apply hs'
  exact mem_filter.mpr ⟨hs,hb.2.1,h,by rw [Nat.add_sub_cancel_left];exact hb.2.2.1,
    by rw [Nat.add_sub_cancel_left];exact hb.2.2.2.symm,
    fun hv => hb.1 (mem_filter.mpr ⟨hv,rfl⟩)⟩

#print axioms row_cover
#print axioms col_cover
end
end Barycenter.P2Rows

-- rowMass
namespace Barycenter.P2Rows
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {t n p s a b : ℕ}


variable {F : SetE}

lemma uncrowded {F : SetE} {axis : Edge → ℕ} (hp : p < 10*t)
    (h : p ∉ crowded F axis a t) :
    ((fiber (F t) axis p).card:ℝ)*(log t)^a ≤ t :=
  le_of_not_gt fun he => h (mem_filter.mpr ⟨mem_range.mpr hp,he⟩)

lemma small_loss {U C D : Finset ℕ} {B : Finset Edge} (hl : 0 ≤ log t)
    (hc : (U.card:ℝ) ≤ B.card + ((C.card:ℝ) + (D.card:ℝ) + 1))
    (hb : (B.card:ℝ)*(log t)^a ≤ t) (he : (C.card:ℝ)*(log t)^a ≤ t)
    (hd : (D.card:ℝ)*(log t)^a ≤ t) (ho : (log t)^a ≤ (t:ℝ)) :
    (U.card:ℝ)*(log t)^a ≤ 4*t := by
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hl a),hb,he,hd,ho]

lemma remove_few {S U : Finset ℕ} {d : ℕ} (hl : 128 ≤ log t) (hd : d ≤ 2)
    (hu : U ⊆ S)
    (hc : (t:ℝ) ≤ 16*S.card*(log t)^d)
    (hr : ((S \ U).card:ℝ)*(log t)^(a+3) ≤ 4*t) :
    ((S \ U).card:ℝ)*(log t)^a ≤ S.card ∧
    (t:ℝ) ≤ 32*U.card*(log t)^d := by
  have hl' : 1 ≤ log t := by linarith only [hl]
  have hh : 0 ≤ log t := log_natCast_nonneg _
  have h₀ : (log t)^d*128 ≤ (log t)^3 :=
    (mul_le_mul (pow_le_pow_right₀ hl' hd) hl (by norm_num)
      (sq_nonneg _)).trans_eq (pow_succ _ _).symm
  have h₁ : 1 ≤ (log t)^a := one_le_pow₀ hl'
  have h₂ := mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ ((S \ U).card:ℝ)*(log t)^a by positivity)
  have h₃ : ((S \ U).card:ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hu
  rw [pow_add] at hr
  have h₄ : ((S \ U).card:ℝ)*(log t)^a*2 ≤ S.card := by
    apply le_of_mul_le_mul_right _ (show 0 < (log t)^d by positivity)
    linarith only [h₂,hc,hr]
  have h₅ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (S \ U).card)
  exact ⟨by linarith only [h₄,h₅,Nat.cast_nonneg (α:=ℝ) (S \ U).card],
    hc.trans <| mul_le_mul_of_nonneg_right (by linarith only [h₄,h₃,h₅]) (by positivity)⟩


def ample (S U : Finset ℕ) (t d a : ℕ) : Prop :=
  U ⊆ S ∧ ((S \ U).card:ℝ)*(log t)^a ≤ S.card ∧ (t:ℝ) ≤ 32*U.card*(log t)^d

theorem ample_vertices (hf : Sparse 2 F) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      (∀ n, 8*t ≤ n → n < 10*t → Even n → n ∉ blockedRows F (a+3) t →
        ample (parents n) (row F (a+3) t n) t 2 a) ∧
      (∀ p ∈ primes t, p ∉ blockedCols F (a+3) t →
        ample (primes t) (col F (a+3) t p) t 1 a) := by
  filter_upwards [sparse_rows hf (a+3) (a+3),sparse_cols hf (a+3) (a+3),
    Twin.slow (a+3),primes_lower,log_event 128,eventually_ge_atTop (32:ℕ)]
    with t hr hc ho hp hl ht
  rw [pow_one] at hr hc
  have hl' := log_natCast_nonneg t
  constructor
  · intro n hn hu he hh
    have h₁ : n ∉ Twin.holes (8*t) := fun h => hh (mem_union_left _ h)
    have h₂ : n ∉ crowded (together F) Prod.fst (a+3) t := fun h => hh (mem_union_right _ h)
    have hu' : row F (a+3) t n ⊆ parents n := filter_subset _ _
    exact ⟨hu',remove_few hl le_rfl hu' (parents_lower ht hn hu he h₁)
      (small_loss hl' (row_cover hh) (uncrowded hu h₂) hc hc ho)⟩
  intro p hq hh
  have hu' : col F (a+3) t p ⊆ primes t := filter_subset _ _
  have hu : p < 10*t := by have := prime_mem.mp hq;omega
  exact ⟨hu',remove_few (d:=1) hl (by decide) hu' (by rw [pow_one];exact hp)
    (small_loss hl' (col_cover hh) (uncrowded hu hh) hr hc ho)⟩

#print axioms ample_vertices
end
end Barycenter.P2Rows

-- rowCommon
namespace Barycenter.P2Rows
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {t n p s a b : ℕ}


variable {F : SetE}

def good (F : SetE) (k t : ℕ) := primes t \ blockedCols F k t
def agree (F : SetE) (k t : ℕ) (Q : Finset ℕ) :=
  (primes t) \ (blockedCols F k t ∪ Q.biUnion (fun p => primes t \ col F k t p))

lemma agree_def {k : ℕ} {Q : Finset ℕ} :
    s ∈ agree F k t Q ↔ s ∈ good F k t ∧ ∀ p∈Q, s ∈ col F k t p := by
  constructor
  · intro hh
    obtain ⟨h,ht⟩ := mem_sdiff.mp hh
    refine ⟨mem_sdiff.mpr ⟨h,fun e => ht (mem_union_left _ e)⟩,fun p hp => ?_⟩
    by_contra hs
    exact ht (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨h,hs⟩⟩))
  rintro ⟨hh,hs⟩
  obtain ⟨h,h'⟩ := mem_sdiff.mp hh
  refine mem_sdiff.mpr ⟨h,fun hx => ?_⟩
  rcases mem_union.mp hx with hc|hc
  · exact h' hc
  obtain ⟨p,hp,hh'⟩ := mem_biUnion.mp hc
  exact (mem_sdiff.mp hh').2 (hs p hp)

lemma budget_cols {k : ℕ} (hf : Sparse 2 F) (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((blockedCols F k t).card:ℝ)*(log t)^b ≤ (primes t).card := by
  filter_upwards [sparse_cols hf k (b+2),primes_lower,log_event 16]
    with t hr hp hl
  have hh : 0 < log t := by linarith only [hl]
  apply le_of_mul_le_mul_right _ (show 0 < 16*log t by positivity)
  rw [pow_add,pow_one] at hr
  linarith only [hr,hp,mul_le_mul_of_nonneg_left hl
    (show 0 ≤ ((blockedCols F k t).card:ℝ)*(log t)^b*log t by positivity)]

lemma common_budget {S C Q : Finset ℕ} {A : ℕ → Finset ℕ}
    (hl : 4 ≤ log t) (hS : (t:ℝ) ≤ 16*S.card*log t)
    (hq : (Q.card:ℝ) ≤ (log t)^b)
    (hc : (C.card:ℝ)*(log t)^(a+1) ≤ S.card)
    (ha : ∀ p∈Q, ((S \ A p).card:ℝ)*(log t)^(a+1+b) ≤ S.card) :
    ample S (S \ (C ∪ Q.biUnion fun p => S \ A p)) t 1 a := by
  let U := S \ (C ∪ Q.biUnion fun p => S \ A p)
  let E := Q.biUnion fun p => S \ A p
  have h₁ : 0 < log t := by linarith only [hl]
  have hu : U ⊆ S := sdiff_subset
  have hw : (E.card:ℝ) ≤ ∑ p∈Q,((S \ A p).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=Q) (t:=fun p => S \ A p))
  have hy : (E.card:ℝ)*(log t)^(a+1) ≤ S.card := by
    apply le_of_mul_le_mul_right _ (show 0 < (log t)^b by positivity)
    rw [mul_assoc,← pow_add]
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum ha).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have hsub : S \ U ⊆ C ∪ E := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact of_not_not fun h => hx' (mem_sdiff.mpr ⟨hx,h⟩)
  have hb : ((S \ U).card:ℝ) ≤ C.card + (E.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le C E)
  have hd : ((S \ U).card:ℝ)*(log t)^a*2 ≤ S.card := by
    rw [pow_succ] at hc hy
    linarith only [hc,hy,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ (log t)^a*log t by positivity),mul_le_mul_of_nonneg_left hl
      (show 0 ≤ ((S \ U).card:ℝ)*(log t)^a by positivity)]
  have hu' : ((S \ U).card:ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hu
  have hf := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [hl] : 1 ≤ log t) (n:=a))
    (Nat.cast_nonneg (α:=ℝ) (S \ U).card)
  refine ⟨hu,?_,?_⟩
  · change ((S \ U).card:ℝ)*(log t)^a ≤ S.card
    linarith only [hd,Nat.cast_nonneg (α:=ℝ) S.card]
  rw [pow_one]
  change (t:ℝ) ≤ 32*U.card*log t
  exact hS.trans (mul_le_mul_of_nonneg_right (by linarith only [hd,hu',hf]) h₁.le)

def level (a b : ℕ) := a+1+b+3

theorem common_partners (hf : Sparse 2 F) (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ Q ⊆ good F (level a b) t, (Q.card:ℝ) ≤ (log t)^b →
      ample (primes t) (agree F (level a b) t Q) t 1 a := by
  filter_upwards [ample_vertices hf (a+1+b),budget_cols (k:=level a b) hf (a+1),
      log_event 4,primes_lower] with t h hc hl hp Q hq hs
  apply common_budget hl hp hs hc
  intro p he
  obtain ⟨hp',hp''⟩ := mem_sdiff.mp (hq he)
  exact (h.2 p hp' hp'').2.1

#print axioms common_partners
end
end Barycenter.P2Rows

-- rowLinks
namespace Barycenter.P2Rows
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {t n p s a b : ℕ}


open AbundantTwo

theorem sparse_excluded : Sparse 2 excluded := fun A =>
  (many_two A).mono fun _ h => h.2.1

def full (t n p : ℕ) : Prop :=
  (∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
    ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
     (t:ℝ) < 2000000000000*((tickets t (2*n+2*e) (4*p+2*e+2*j-6)).card:ℝ)*(log t)^4) ∧
  (∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧
    (t:ℝ) < 2000000000000*((tickets t (2*n+2*e) y).card:ℝ)*(log t)^4)

def sound (t n p : ℕ) : Prop :=
  8*t ≤ n ∧ n < 10*t ∧ 262144 ≤ n ∧ Even n ∧ Pair n p ∧ Mid n p ∧
  p ≠ n-p ∧ full t n p ∧ full t n (n-p)

def rowGood (k t n : ℕ) := row excluded k t n
def primeGood (k t : ℕ) := good excluded k t
def mates (k t p : ℕ) := col excluded k t p
def common (k t : ℕ) (Q : Finset ℕ) := agree excluded k t Q

lemma certified :
    ∀ᶠ t : ℕ in atTop, ∀ k n p, 8*t ≤ n → n < 10*t → Even n →
      p ∈ rowGood k t n → sound t n p ∧ n-p ∈ rowGood k t n := by
  filter_upwards [many_two 0,many_near 0,eventually_ge_atTop (32768:ℕ)]
    with t ha hb ht k n p hn hu he hp
  obtain ⟨hh,hs⟩ := mem_filter.mp hp
  obtain ⟨hq,hm⟩ := parent_mem.mp hh
  have hs' := hs.flip hq.1
  have hr : (n,p) ∉ excluded t := fun h => hs.2.2.2.2 (mem_union_left _ h)
  have hr' : (n,n-p) ∉ excluded t := fun h => hs'.2.2.2.2 (mem_union_left _ h)
  have hm' := mid_flip hm
  exact ⟨⟨hn,hu,by omega,he,hq,hm,hs.2.2.2.1,
    ⟨ha.2.2 n p hn hu hm hr,hb.2.2 n p hn hu hm hr⟩,
    ⟨ha.2.2 n (n-p) hn hu hm' hr',hb.2.2 n (n-p) hn hu hm' hr'⟩⟩,
    mem_filter.mpr ⟨parent_flip hh,hs'⟩⟩

lemma links {F : SetE} {k : ℕ} (hp : p ∈ good F k t) (hs : s ∈ col F k t p) :
    s ∈ good F k t ∧ p ∈ col F k t s ∧ p ≠ s ∧
    p+s ∉ blockedRows F k t ∧ p ∈ row F k t (p+s) := by
  obtain ⟨hp,_⟩ := mem_sdiff.mp hp
  obtain ⟨hs,hh⟩ := mem_filter.mp hs
  have hr := (parents_of_primes hp hs).2.2.2
  have hf := hh.flip (parent_mem.mp hr).1.1
  rw [Nat.add_sub_cancel_left] at hf
  have hv := hh.2.2.2.1
  rw [Nat.add_sub_cancel_left] at hv
  exact ⟨mem_sdiff.mpr ⟨hs,hf.2.1⟩,mem_filter.mpr ⟨hp,by rw [add_comm];exact hf⟩,
    hv,hh.1,mem_filter.mpr ⟨hr,hh⟩⟩

theorem dense_core (A B : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((blockedRows excluded (A+3) t).card:ℝ)*(log t)^B ≤ t ∧
      ((blockedCols excluded (A+3) t).card:ℝ)*(log t)^B ≤ (primes t).card ∧
      (∀ n, 8*t ≤ n → n < 10*t → Even n → n ∉ blockedRows excluded (A+3) t →
        ample (parents n) (rowGood (A+3) t n) t 2 A ∧
        ∀ p ∈ rowGood (A+3) t n, sound t n p ∧ n-p ∈ rowGood (A+3) t n) ∧
      (∀ p∈primeGood (A+3) t, ample (primes t) (mates (A+3) t p) t 1 A ∧
        ∀ s∈mates (A+3) t p,
          s ∈ primeGood (A+3) t ∧ p ∈ mates (A+3) t s ∧ p≠s ∧
          p+s ∉ blockedRows excluded (A+3) t ∧ p∈rowGood (A+3) t (p+s) ∧
          s∈rowGood (A+3) t (p+s) ∧ sound t (p+s) p) := by
  filter_upwards [sparse_rows sparse_excluded (A+3) B,
      budget_cols (k:=A+3) sparse_excluded B,ample_vertices sparse_excluded A,certified]
    with t hr hc ha h
  rw [pow_one] at hr
  refine ⟨hr,hc,fun n hn hu he hh =>
    ⟨ha.1 n hn hu he hh,fun p => h _ n p hn hu he⟩,?_⟩
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
  refine ⟨ha.2 p hp₁ hp₂,fun s hs => ?_⟩
  obtain ⟨hs₁,hs₂,hs₃,hs₄,hs₅⟩ := links hp hs
  obtain ⟨hn,hu,he,_⟩ := parents_of_primes hp₁ (mem_filter.mp hs).1
  obtain ⟨h₁,h₂⟩ := h (A+3) _ _ hn hu he hs₅
  rw [Nat.add_sub_cancel_left] at h₂
  exact ⟨hs₁,hs₂,hs₃,hs₄,hs₅,h₂,h₁⟩

#print axioms sparse_excluded
#print axioms certified
#print axioms dense_core
end
end Barycenter.P2Rows

-- rowClique
namespace Barycenter.P2Rows
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {t n p s a b : ℕ}


open AbundantTwo

def clique (k t : ℕ) (Q : Finset ℕ) : Prop :=
  Q ⊆ primeGood k t ∧ ∀ p ∈ Q, ∀ s ∈ Q, p ≠ s → s ∈ mates k t p

def supply (a b t : ℕ) :=
  ∀ Q ⊆ primeGood (level a b) t, (Q.card:ℝ) ≤ (log t)^b →
    ample (primes t) (common (level a b) t Q) t 1 a

lemma add_vertex {k : ℕ} {Q : Finset ℕ}
    (h : clique k t Q) (hs : s ∈ common k t Q) :
    s ∉ Q ∧ clique k t (insert s Q) := by
  obtain ⟨hs,hp⟩ := agree_def.mp hs
  refine ⟨fun he => (links (h.1 he) (hp s he)).2.2.1 rfl,
    insert_subset hs h.1,fun i hi j hj hd => ?_⟩
  rcases mem_insert.mp hi with rfl|hi'
  · rcases mem_insert.mp hj with rfl|hj
    · exact False.elim (hd rfl)
    exact (links (h.1 hj) (hp j hj)).2.1
  rcases mem_insert.mp hj with rfl|hj
  · exact hp i hi'
  exact h.2 i hi' j hj hd

lemma extend {T Q : Finset ℕ} (h : supply a b t)
    (hT : T ⊆ primes t) (hl : ((primes t).card:ℝ) < T.card * (log t)^a)
    (hq : clique (level a b) t Q) (hc : (Q.card:ℝ) ≤ (log t)^b) :
    ∃ s∈T, s∉Q ∧ clique (level a b) t (insert s Q) := by
  have hh := (h Q hq.1 hc).2.1
  have hex : ∃ s∈T, s∈common (level a b) t Q := by
    by_contra! hn
    have hs : T ⊆ primes t \ common (level a b) t Q :=
      fun i hi => mem_sdiff.mpr ⟨hT hi, hn i hi⟩
    exact hl.not_ge ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
      (pow_nonneg (log_natCast_nonneg _) _)).trans hh)
  obtain ⟨s,hs,hn⟩ := hex
  exact ⟨s,hs,add_vertex hq hn⟩

lemma clique_in {T : Finset ℕ} (h : supply a b t)
    (hT : T ⊆ primes t) (hl : ((primes t).card:ℝ) < T.card * (log t)^a)
    (k : ℕ) (hk : (k:ℝ) ≤ (log t)^b) :
    ∃ Q ⊆ T, Q.card = k ∧ clique (level a b) t Q := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,card_empty,empty_subset _,by simp⟩
  | succ k ih =>
    have hk' : (k:ℝ) ≤ (log t)^b := (Nat.cast_le.mpr k.le_succ).trans hk
    obtain ⟨Q,hq,hk,hc⟩ := ih hk'
    obtain ⟨s,hs,hn,hh⟩ := extend h hT hl hc (by rwa [hk])
    exact ⟨insert s Q,insert_subset hs hq,by rw [card_insert_of_notMem hn,hk],hh⟩

theorem robust (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, supply a b t ∧
      (∀ T ⊆ primes t, ((primes t).card:ℝ) < T.card * (log t)^a →
        ∀ k : ℕ, (k:ℝ) ≤ (log t)^b →
          ∃ Q ⊆ T, Q.card = k ∧ clique (level a b) t Q) ∧
      (∀ Q ⊆ primeGood (level a b) t, (Q.card:ℝ) ≤ (log t)^b →
         ∀ s∈common (level a b) t Q, s ∈ primeGood (level a b) t ∧
           ∀ p ∈ Q, p ≠ s ∧ sound t (p+s) p ∧ sound t (p+s) s) ∧
      (∀ Q, clique (level a b) t Q → ∀ p∈Q, ∀ s∈Q, p ≠ s →
        sound t (p+s) p) := by
  filter_upwards [common_partners sparse_excluded a b,certified] with t hs hh
  have h : supply a b t := hs
  have hb {p s : ℕ} (hp : p ∈ primeGood (level a b) t) (he : s ∈ mates (level a b) t p) :
      p ≠ s ∧ sound t (p+s) p ∧ sound t (p+s) s := by
    obtain ⟨_,_,h₁,_,h₂⟩ := links hp he
    obtain ⟨hn,hu,ev,_⟩ := parents_of_primes (mem_sdiff.mp hp).1 (mem_filter.mp he).1
    obtain ⟨h₃,h₄⟩ := hh (level a b) _ _ hn hu ev h₂
    rw [Nat.add_sub_cancel_left] at h₄
    exact ⟨h₁,h₃,(hh (level a b) _ _ hn hu ev h₄).1⟩
  refine ⟨h,fun _ hT hl => clique_in h hT hl,fun _ hq _ _ hx => ?_,
    fun _ hc p hp s hs hd => (hb (hc.1 hp) (hc.2 p hp s hs hd)).2.1⟩
  obtain ⟨hx,hx'⟩ := agree_def.mp hx
  exact ⟨hx,fun p hp => hb (hq hp) (hx' p hp)⟩

#print axioms robust
end
end Barycenter.P2Rows

-- rowPack
namespace Barycenter.P2Rows
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {t n p s a b : ℕ}


def packed (a b t k : ℕ) (T : Finset ℕ) (D : Finset (Finset ℕ)) : Prop :=
  (∀ Q ∈ D, Q ⊆ T ∧ Q.card = k ∧ clique (level a b) t Q) ∧
  (∀ Q ∈ D, ∀ P ∈ D, Q ≠ P → Disjoint Q P) ∧
  (((T \ D.biUnion id).card):ℝ)*(log t)^a ≤ (primes t).card

lemma pack_step {k : ℕ} {T Q : Finset ℕ} {D : Finset (Finset ℕ)}
    (hq : Q ⊆ T) (hc : Q.card = k) (hg : clique (level a b) t Q)
    (hd : packed a b t k (T \ Q) D) :
    packed a b t k T (insert Q D) := by
  have ho (P : Finset ℕ) (hp : P ∈ D) : Disjoint Q P :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((hd.1 P hp).1 hy)).2 hx
  refine ⟨?_,?_,?_⟩
  · intro P hp
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨hq,hc,hg⟩
    obtain ⟨h₁,h₂,h₃⟩ := hd.1 P h
    exact ⟨h₁.trans sdiff_subset,h₂,h₃⟩
  · intro P hp R hr hne
    rcases mem_insert.mp hp with rfl|hp'
    · rcases mem_insert.mp hr with rfl|hr'
      · exact False.elim (hne rfl)
      exact ho R hr'
    rcases mem_insert.mp hr with rfl|hr'
    · exact (ho P hp').symm
    exact hd.2.1 P hp' R hr' hne
  have h : T \ (insert Q D).biUnion id ⊆ (T \ Q) \ D.biUnion id := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h₁,fun hh =>
      h₂ (mem_biUnion.mpr ⟨Q,mem_insert_self _ _,hh⟩)⟩,fun hh => ?_⟩
    obtain ⟨P,hp,hh⟩ := mem_biUnion.mp hh
    exact h₂ (mem_biUnion.mpr ⟨P,mem_insert_of_mem hp,hh⟩)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h))
    (pow_nonneg (log_natCast_nonneg _) _)).trans hd.2.2

lemma pack_all (h : supply a b t) (k : ℕ) (hk : 0 < k) (hk' : (k:ℝ) ≤ (log t)^b)
    (m : ℕ) :
    ∀ T ⊆ primes t, T.card ≤ m → ∃ D, packed a b t k T D := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T ht hm
    by_cases hr : (T.card:ℝ)*(log t)^a ≤ (primes t).card
    · exact ⟨∅,by simp [packed,hr]⟩
    obtain ⟨Q,hq,hc,hg⟩ := clique_in h ht (not_le.mp hr) k hk'
    have he : (T \ Q).card < m := by
      have hx := card_sdiff_add_card_eq_card hq
      omega
    obtain ⟨D,hd⟩ := ih _ he (T \ Q) (sdiff_subset.trans ht) le_rfl
    exact ⟨insert Q D,pack_step hq hc hg hd⟩

theorem packing (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ (log t)^b →
      ∀ T ⊆ primes t, ∃ D, packed a b t k T D ∧
        ∀ Q ∈ D, ∀ p∈Q, ∀ s∈Q, p ≠ s → sound t (p+s) p := by
  filter_upwards [robust a b] with t h k hk hu T ht
  obtain ⟨D,hd⟩ := pack_all h.1 k hk hu T.card T ht le_rfl
  exact ⟨D,hd,fun Q hq => h.2.2.2 Q (hd.1 Q hq).2.2⟩

#print axioms packing
end
end Barycenter.P2Rows
