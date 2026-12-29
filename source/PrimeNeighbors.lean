-- Polylogarithmically close genuine prime partners with many exact two-branch witnesses.
-- Partial result. Compile PrimeIntervals first.
import PrimeIntervals

-- NearDegree
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ}

-- The double-counting lemmas are adapted from ../barycenter-overlap/MeetSelect.lean.
def hits {α β : Type} [DecidableEq β] (S : Finset α) (A : α → Finset β) (x : β) : ℝ :=
  ∑ p∈S,if x∈A p then (1:ℝ) else 0

lemma hit_sum {α β : Type} [DecidableEq β] (S : Finset α) (Z : Finset β) (A : α → Finset β)
    (hs : ∀ p∈S,A p ⊆ Z) :
    ∑ x∈Z,hits S A x = ∑ p∈S,((A p).card:ℝ) := by
  unfold hits
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hs _ hp),sum_const,nsmul_eq_mul,mul_one]

lemma hit_square {α β : Type} [DecidableEq β] (S : Finset α) (Z : Finset β) (A : α → Finset β)
    (hs : ∀ p∈S,A p ⊆ Z) :
    ∑ x∈Z,(hits S A x)^2 = ∑ p∈S,∑ q∈S,((A p ∩ A q).card:ℝ) := by
  simp only [hits,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have he (x : β) : (if x∈A p then (1:ℝ) else 0)*(if x∈A q then (1:ℝ) else 0) =
      if x∈(A p ∩ A q : Finset β) then (1:ℝ) else 0 := by
    by_cases hu : x∈A p <;> by_cases hv : x∈A q <;> simp [hu,hv]
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inter_subset_left.trans (hs p hp)),
    sum_const,nsmul_eq_mul,mul_one]

lemma intersect_cs {α β : Type} [DecidableEq β] (S : Finset α) (Z : Finset β) (A : α → Finset β)
    (hs : ∀ p∈S,A p ⊆ Z) :
    (∑ p∈S,((A p).card:ℝ))^2 ≤
      (Z.card:ℝ) * ∑ p∈S,∑ q∈S,((A p ∩ A q).card:ℝ) := by
  rw [← hit_sum S Z A hs,← hit_square S Z A hs]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq Z (fun _ => (1:ℝ)) (hits S A)


section
variable {α : Type} [DecidableEq α] {A : ℕ → Finset α} {Z : Finset α}
def overlap (B : ℝ) (Z : Finset α) (A : ℕ → Finset α) (p s : ℕ) :=
  (Z.card:ℝ) ≤ 2*B^2*((A p ∩ A s).card:ℝ)

theorem degree_bound (hs : ∀ p∈P,A p ⊆ Z) (hz : 0 < Z.card)
    (hB : 0 < B) (hl : ∀ p∈P,(Z.card:ℝ) ≤ B*((A p).card:ℝ))
    (hd : ∀ p∈P, ((P.filter (overlap B Z A p)).card:ℝ) ≤ k) :
    (P.card:ℝ) ≤ 2*B^2*k := by
  by_cases hh : P.card=0
  · rw [hh,Nat.cast_zero];positivity
  have hP := Nat.pos_of_ne_zero hh
  have h₀ : (P.card:ℝ)*Z.card ≤ B*∑ p∈P,((A p).card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_sum] using sum_le_sum hl
  have h₁ := (pow_le_pow_left₀ (by positivity) h₀ 2)
  rw [mul_pow,mul_pow] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (intersect_cs P Z A hs) (sq_nonneg B))
  have hu (p : ℕ) (hp : p∈P) :
      ∑ s∈P,2*B^2*((A p ∩ A s).card:ℝ) ≤
        (P.card:ℝ)*Z.card+k*(2*B^2*Z.card) := by
    have hx (s : ℕ) : 2*B^2*((A p ∩ A s).card:ℝ) ≤
        (Z.card:ℝ) + if overlap B Z A p s then 2*B^2*Z.card else 0 := by
      split
      · have hy : ((A p ∩ A s).card:ℝ) ≤ Z.card :=
          by exact_mod_cast card_le_card (inter_subset_left.trans (hs p hp))
        exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans (le_add_of_nonneg_left (by positivity))
      next h => rw [add_zero]; exact (lt_of_not_ge h).le
    have hg := sum_le_sum (s:=P) (fun s _ => hx s)
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hg
    exact hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hd p hp) (by positivity)))
  have h₃ := sum_le_sum hu
  simp only [←mul_sum,sum_const,nsmul_eq_mul] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (P.card:ℝ)*(Z.card:ℝ)^2)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg Z.card)]
end
end
end Barycenter.NearFour

-- NearBlocks
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ}

def factor (t : ℕ) := 256*(log (48*t:ℕ))^4
def board (t : ℕ) := range (48*t) ×ˢ range (48*t)
def link (t : ℕ) := overlap (factor t) (board t) (rectangle (48*t))
def peers (t w d p : ℕ) := (rich t).filter fun s =>
  s ≠ p ∧ Nat.dist p s < w ∧ s ≡ p [MOD d] ∧ link t p s

lemma rect_degree (ht : 1 ≤ t) (hP : P ⊆ rich t)
    (hd : ∀ p∈P, ((P.filter (link t p)).card:ℝ) ≤ k) :
    (P.card:ℝ) ≤ 2*(factor t)^2*k := by
  let N := 48*t
  let Z := range N ×ˢ range N
  let L := log N
  have hn : 1 < N := by unfold N;omega
  have sub (p : ℕ) (_ : p∈P) : rectangle N p ⊆ Z := by
    intro d hd
    obtain ⟨h₀,h₁⟩ := mem_product.mp hd
    have := distance_info h₀
    have := distance_info h₁
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have size (p : ℕ) (h : p∈P) :
      (Z.card:ℝ) ≤ (256*L^4)*(rectangle N p).card := by
    obtain ⟨h₀,h₁⟩ := (mem_filter.mp (hP h)).2
    have h0 : (N:ℝ) ≤ 16*(distances N p 0).card * L^2 := by
      rw [distance_card,show 4*p+2*0=4*p by omega]
      exact le_of_not_gt h₀
    have h1 : (N:ℝ) ≤ 16*(distances N p 1).card * L^2 := by
      rw [distance_card,show 4*p+2*1=4*p+2 by omega]
      exact le_of_not_gt h₁
    unfold Z rectangle
    simp only [card_product,card_range,Nat.cast_mul]
    refine (mul_le_mul h0 h1 (by positivity) (by positivity)).trans_eq ?_
    ring

  have hl : 0 < L := log_pos (by exact_mod_cast hn)
  exact degree_bound sub (by simp [Z];omega) (by change 0 < 256*L^4; positivity) size hd

def block (t w d k i r : ℕ) := (rich t).filter fun p =>
  p/w=i ∧ p%d=r ∧ (peers t w d p).card < k
lemma block_bound (ht : 1 ≤ t) (hw : 0 < w) (d k i r : ℕ) :
    ((block t w d k i r).card:ℝ) ≤ 2*(factor t)^2*k := by
  apply rect_degree ht (filter_subset _ _)
  intro p hp
  obtain ⟨_,hi,hr,hk⟩ := mem_filter.mp hp
  have hs : (block t w d k i r).filter (link t p) ⊆ insert p (peers t w d p) := by
    intro s hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    obtain ⟨hs,h₀,h₁,_⟩ := mem_filter.mp hs
    by_cases hh : s=p
    · exact mem_insert.mpr (Or.inl hh)
    refine mem_insert_of_mem (mem_filter.mpr ⟨hs,hh,?_,h₁.trans hr.symm,hx⟩)
    have h₂ := Nat.mod_add_div p w
    have h₃ := Nat.mod_add_div s w
    rw [hi] at h₂
    rw [h₀] at h₃
    have := Nat.mod_lt p hw
    have := Nat.mod_lt s hw
    unfold Nat.dist
    omega
  exact_mod_cast (card_le_card hs).trans ((card_insert_le ..).trans hk)
end
end Barycenter.NearFour

namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ}

def bins (t w k : ℕ) := range (17*t/w+1) ×ˢ Icc 1 k ×ˢ range k
def rare (t w k : ℕ) := (bins t w k).biUnion fun i =>
  block t w i.2.1 k i.1 i.2.2

lemma all_peers (hp : p∈rich t) (hr : p∉rare t w k) (hd : 0 < d) (hd' : d ≤ k) :
    k ≤ (peers t w d p).card := by
  by_contra! hx
  have hu := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  exact hr (mem_biUnion.mpr ⟨(p/w,d,p%d),mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu)),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hd,hd'⟩,mem_range.mpr ((Nat.mod_lt p hd).trans_le hd')⟩⟩,
    mem_filter.mpr ⟨hp,rfl,rfl,hx⟩⟩)

lemma rare_count (ht : 1 ≤ t) (hw : 0 < w) (hw' : w ≤ t) (k : ℕ) :
    ((rare t w k).card:ℝ)*w ≤ 36*t*(factor t)^2*(k:ℝ)^3 := by
  have hs := card_biUnion_le (s:=bins t w k)
    (t:=fun i => block t w i.2.1 k i.1 i.2.2)
  have hx := (Nat.cast_le (α:=ℝ)).mpr hs
  rw [Nat.cast_sum] at hx
  have hu := hx.trans (sum_le_sum fun i _ => block_bound ht hw i.2.1 k i.1 i.2.2)
  rw [sum_const,nsmul_eq_mul,bins,card_product,card_product,card_range,
    Nat.card_Icc,Nat.add_sub_cancel,card_range,Nat.cast_mul,Nat.cast_mul] at hu
  have hh : (((17*t/w+1:ℕ):ℝ))*w ≤ 18*t := by
    exact_mod_cast (show (17*t/w+1)*w ≤ 18*t by
      rw [Nat.succ_mul];have := Nat.div_mul_le_self (17*t) w;omega)
  refine (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg w)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (factor t)^2*(k:ℝ)^3)]
end
end Barycenter.NearFour
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ}

open RowsPrime (cap good_mesh)
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect

def width (t a b : ℕ) := cap t (a+8+b*3+1)
def missed (t a b : ℕ) :=
  (slice t \ rich t) ∪ rare t (width t a b) (cap t b)

lemma few_missed (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((missed t a b).card:ℝ)*(log t)^a ≤ t := by
  filter_upwards [large_eventually,eventually_ge_atTop 48,good_mesh (a+8+b*3+1),
    good_mesh b,RowSpectrum.rare_loss a] with t hl ht hw hk hs
  have hp : 0 < log t := by linarith only [hl.h₁]
  have hc := RowSpectrum.lost_card (show 1 ≤ t by omega)
  have hc' : ((slice t \ rich t).card:ℝ) ≤ (scarce (48*t)).card := by exact_mod_cast hc
  have h₁ : 2*((slice t \ rich t).card:ℝ)*(log t)^a ≤ t := by
    linarith only [hs,mul_le_mul_of_nonneg_right hc' (pow_nonneg hp.le a)]
  have hw₀ : 0 < width t a b := hw.1.hd
  have hw₁ : width t a b ≤ t := by
    exact (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 12)).trans
        ((Nat.le_mul_of_pos_right _ hw.1.hh).trans hw.1.hi))
  have hu := rare_count (by omega) hw₀ hw₁ (cap t b)
  have he : log (48*t:ℕ) ≤ 2*log t := by
    have h := log_le_log (by positivity : 0 < ((48*t:ℕ):ℝ))
      (by exact_mod_cast (show 48*t ≤ t^2 by nlinarith) : ((48*t:ℕ):ℝ) ≤ (t:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  have hf : (factor t)^2 ≤ 4096^2*(log t)^8 := by
    unfold factor
    have hh := pow_le_pow_left₀ (log_natCast_nonneg _) he 8
    linarith only [hh]
  have hg : 2*36*(factor t)^2*(cap t b:ℝ)^3*(log t)^a ≤ (width t a b:ℝ) := by
    apply le_trans _ hw.2.1
    rw [pow_succ (log t) (a+8+b*3),pow_add (log t) (a+8) (b*3),pow_mul (log t) b 3,pow_add (log t) a 8]
    have hx := mul_le_mul hf (pow_le_pow_left₀ (Nat.cast_nonneg _) hk.2.2 3)
      (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hx (pow_nonneg hp.le a),
      mul_le_mul_of_nonneg_left (show 2*36*4096^2*8 ≤ log t by linarith only [hl.h₁])
        (by positivity : 0 ≤ (log t)^a*(log t)^8*((log t)^b)^3)]
  have h₂ : 2*((rare t (width t a b) (cap t b)).card:ℝ)*(log t)^a ≤ t := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (width t a b:ℝ))
    linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le a),
      mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg t)]
  have hh : ((missed t a b).card:ℝ) ≤
      ((slice t \ rich t).card:ℝ)+(rare t (width t a b) (cap t b)).card := by
    exact_mod_cast card_union_le (slice t \ rich t) (rare t (width t a b) (cap t b))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le a)]
end
end Barycenter.NearFour
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ}

def common (t p s e : ℕ) := distances (48*t) p e ∩ distances (48*t) s e
def abundant (n e p : ℕ) (t : ℕ) :=
  let m := 2*n+2*e
  ∃ Q : Finset ℕ, ((48*t:ℕ):ℝ) ≤ 2*(factor t)^2*(Q.card:ℝ) ∧
    ∀ q∈Q, ∃ r : ℕ, Pair m q ∧ Pair m r ∧ q ≠ r ∧ Mid m q ∧ Mid m r ∧ q+r=4*p+2*e

lemma link_count (ht : 0 < t) (hs : link t p s) (he : e₀ ≤ 1) :
    ((48*t:ℕ):ℝ) ≤ 2*(factor t)^2*((common t p s e₀).card:ℝ) := by
  have hr : rectangle (48*t) p ∩ rectangle (48*t) s =
      common t p s 0 ×ˢ common t p s 1 := by
    ext i
    simp only [rectangle,common,mem_product,mem_inter]
    tauto
  have hc (e : ℕ) : ((common t p s e).card:ℝ) ≤ ((48*t:ℕ):ℝ) := by
    have hx : common t p s e ⊆ range (48*t) := by
      intro i hi
      have := distance_info (mem_inter.mp hi).1
      exact mem_range.mpr (by omega)
    exact_mod_cast (card_le_card hx).trans_eq (card_range _)
  unfold link overlap board at hs
  rw [card_product,card_range,hr,card_product,Nat.cast_mul (48*t) (48*t),Nat.cast_mul (common t p s 0).card] at hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((48*t:ℕ):ℝ))
  refine hs.trans ?_
  rw [mul_assoc (2*(factor t)^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  interval_cases e₀
  · exact mul_le_mul_of_nonneg_left (hc 1) (Nat.cast_nonneg _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hc 0) (Nat.cast_nonneg _)

lemma child_count (ht : 0 < t) (hp : p∈slice t) (hs : s∈slice t)
    (hx : link t p s) (he : e₀ ≤ 1) : abundant (p+s) e₀ p t := by
  let f := fun x => 2*p+e₀+x
  have h : Function.Injective f := fun _ _ hu => Nat.add_left_cancel hu
  refine ⟨(common t p s e₀).image f,?_,?_⟩
  · rw [card_image_of_injective _ h]
    exact link_count ht hx he
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  obtain ⟨hx₀,hq₀,hp',a,b⟩ := distance_info (mem_inter.mp hx).1
  obtain ⟨_,_,hs',c,d⟩ := distance_info (mem_inter.mp hx).2
  unfold f
  refine ⟨2*p+e₀-x,⟨by omega,a,?_⟩,⟨by omega,b,?_⟩,by omega,
    by unfold Mid;omega,by unfold Mid;omega,by omega⟩
  · rwa [show 2*(p+s)+2*e₀-(2*p+e₀+x)=2*s+e₀-x by omega]
  · rwa [show 2*(p+s)+2*e₀-(2*p+e₀-x)=2*s+e₀+x by omega]
end
end Barycenter.NearFour

-- NearResult
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ}

open RowsPrime (cap)

theorem near_four (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((missed t a b).card:ℝ)*(log t)^a ≤ t ∧
    ∀ p∈slice t, p∉missed t a b → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log t)^b →
    ∃ S ⊆ slice t, (log t)^b ≤ (S.card:ℝ) ∧ ∀ s∈S,
      s ≠ p ∧ (Nat.dist p s:ℝ) < (log t)^(a+3*b+9) ∧ s ≡ p [MOD d] ∧
      262144 ≤ p+s ∧ Even (p+s) ∧ Pair (p+s) p ∧ Mid (p+s) p ∧
        ∀ e : ℕ, e ≤ 1 → abundant (p+s) e p t ∧ abundant (p+s) e s t := by
  filter_upwards [few_missed a b,eventually_ge_atTop 8192] with t h ht
  refine ⟨h,?_⟩
  intro p hp hx d hd hd'
  have hp' : p∈rich t := by
    by_contra hp'
    exact hx (mem_union_left _ (mem_sdiff.mpr ⟨hp,hp'⟩))
  have hr : p∉rare t (width t a b) (cap t b) := fun hh => hx (mem_union_right _ hh)
  have ht' : 0 < t := by omega
  have hk : (log t)^b ≤ (cap t b:ℝ) := Nat.le_ceil _
  have hn := all_peers hp' hr hd (by exact_mod_cast hd'.trans hk)
  refine ⟨peers t (width t a b) d p,(filter_subset _ _).trans (filter_subset _ _),
    hk.trans (Nat.cast_le.mpr hn),?_⟩
  intro s hs
  obtain ⟨hs,h₀,h₁,h₂,h₃⟩ := mem_filter.mp hs
  have hs' := (mem_filter.mp hs).1
  have h₄ := (mem_filter.mp hp).2
  have h₅ := (mem_filter.mp hs').2
  have h₆ := mem_Ioc.mp (mem_filter.mp hp).1
  have h₇ := mem_Ioc.mp (mem_filter.mp hs').1
  have hz : link t s p := by
    unfold link overlap
    rw [inter_comm]
    exact h₃
  refine ⟨h₀,?_,h₂,by omega,(h₄.odd_of_ne_two (by omega)).add_odd (h₅.odd_of_ne_two (by omega)),
    ⟨by omega,h₄,by simpa using h₅⟩,by unfold Mid;omega,fun e he =>
      ⟨child_count ht' hp hs' h₃ he,?_⟩⟩
  · rw [show a+3*b+9=a+8+b*3+1 by omega]
    exact Nat.lt_ceil.mp h₁
  rw [add_comm p s]
  exact child_count ht' hs' hp hz he
end
end Barycenter.NearFour
#print axioms Barycenter.NearFour.degree_bound
#print axioms Barycenter.NearFour.rect_degree
#print axioms Barycenter.NearFour.block_bound
#print axioms Barycenter.NearFour.rare_count
#print axioms Barycenter.NearFour.few_missed
#print axioms Barycenter.NearFour.link_count
#print axioms Barycenter.NearFour.child_count
#print axioms Barycenter.NearFour.near_four
