-- Four-prime overlap proof. The diagonal estimates extend PrimeFamilyProof in the companion work.
-- The source for Window and its adaptation is identified in the ANT notices.
-- The orthogonality and shift argument adapts the finite shift method of FourthCube.
import TwoPrimes
import AnalyticNumberTheory.PrimeDistribution.Chebyshev

namespace Barycenter.Diagonal
open Filter Finset Real
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def rich (t : ℕ) := (slice t).filter fun p =>
  ¬ Thin (48*t) (4*p) ∧ ¬ Thin (48*t) (4*p+2)

lemma count_rich {t : ℕ} (ht : 1 ≤ t) :
    (slice t).card ≤ (rich t).card + (scarce (48*t)).card := by
  apply le_trans (card_le_card_sdiff_add_card (s:=slice t) (t:=rich t))
  rw [add_comm]
  refine Nat.add_le_add_left ?_ _
  let f (p : ℕ) := if Thin (48*t) (4*p) then 4*p else 4*p+2
  apply card_le_card_of_injOn f
  · intro p h
    obtain ⟨hp,hn⟩ := mem_sdiff.mp h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have hf : 4*p ≤ f p ∧ f p ≤ 4*p+2 := by unfold f; split <;> omega
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_,by omega,by omega,?_⟩
    · rw [Nat.even_iff]; unfold f; split <;> omega
    unfold f
    split
    next h₀ => exact h₀
    next h₀ => by_contra hno; exact hn (mem_filter.mpr ⟨hp,h₀,hno⟩)
  intro i _ j _ he
  unfold f at he
  split at he <;> split at he <;> omega

lemma rich_lower {C : ℝ} (hC : ∀ᶠ N : ℕ in atTop, Regular N C) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ 4*(rich t).card * log (48*t:ℕ) := by
  have h48 : Tendsto (fun t : ℕ => 48*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 48*t by omega) tendsto_id
  have hL := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h48)).eventually_gt_atTop (192*C)
  filter_upwards [h48.eventually hC,hL,eventually_ge_atTop (1:ℕ),slice_lower]
    with t hc hl ht hsl
  let L := log ((48*t:ℕ):ℝ)
  have hlp : 0 < L := log_pos (by exact_mod_cast (show 1 < 48*t by omega))
  change 192*C < L at hl
  change ((scarce (48*t)).card:ℝ)*L^2 ≤ C * ((48*t:ℕ):ℝ) at hc
  change (t:ℝ) ≤ 2*(slice t).card * L at hsl
  push_cast at hc
  have hm := mul_lt_mul_of_pos_right hl (show 0 < (t:ℝ) by positivity)
  have hs := mul_le_mul_of_nonneg_right hsl hlp.le
  have h : ((slice t).card:ℝ) ≤ (rich t).card + (scarce (48*t)).card :=
    by exact_mod_cast count_rich ht
  apply le_of_mul_le_mul_right _ hlp
  change (t:ℝ)*L ≤ 4*(rich t).card * L * L
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg L)]

def distances (N p e : ℕ) :=
  (heads N (4*p+2*e)).image fun i => i-(2*p+e)

lemma distance_card (N p e : ℕ) :
    (distances N p e).card = (heads N (4*p+2*e)).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  have := (mem_filter.mp hi).2.1
  have := (mem_filter.mp hj).2.1
  dsimp at he
  omega

lemma distance_info {N p e x : ℕ} (hx : x ∈ distances N p e) :
    0 < x ∧ 2*p+e+x ≤ N ∧ x < 2*p+e ∧ (2*p+e+x).Prime ∧ (2*p+e-x).Prime := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨h,hl,hi,hj⟩ := mem_filter.mp hi
  have := mem_Icc.mp h
  have := hj.two_le
  rw [show 2*p+e+(i-(2*p+e))=i by omega,
    show 2*p+e-(i-(2*p+e))=4*p+2*e-i by omega]
  exact ⟨by omega,by omega,by omega,hi,hj⟩


def rectangle (N p : ℕ) := distances N p 0 ×ˢ distances N p 1
end
end Barycenter.Diagonal

namespace Barycenter.Diagonal
open Filter Finset
open scoped Classical Topology
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
noncomputable section
set_option maxHeartbeats 1500000

theorem window_mean :
    meanError goldbachBinarySingularSeries =O[atTop]
      (fun N : ℕ => (N:ℝ)^2/(Real.log N)^2) :=
  Window.goldbachBinaryWeighted_mean_isBigO 2


end
end Barycenter.Diagonal
namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal

def size (t : ℕ) := 48*t
def source (t : ℕ) := rich t
def common (t p s e : ℕ) :=
  distances (size t) p e ∩ distances (size t) s e
def count (t p s e : ℕ) : ℝ := (common t p s e).card
def good (t p s : ℕ) (c : ℝ) :=
  p ≠ s ∧ ∀ e : ℕ, e≤1 → c * (t:ℝ) ≤ count t p s e * (log t)^4
def truePairs (t : ℕ) (c : ℝ) :=
  (source t ×ˢ source t).filter fun y => good t y.1 y.2 c
def exactLabels (n p e : ℕ) : Finset ℕ :=
  let m := 2*n+2*e
  (range m).filter fun q => Pair m q ∧ Mid m q ∧
    ∃ r, Pair m r ∧ q≠r ∧ q+r=4*p+2*e

lemma source_slice (t : ℕ) : source t ⊆ slice t := filter_subset _ _
lemma count_pos (t p s e : ℕ) : 0 ≤ count t p s e := Nat.cast_nonneg _

lemma offset_info (hp : p∈slice t) (hx : x∈distances (size t) p e) :
    0 < x ∧ x < size t ∧ 16*t < 2*p+e+x ∧ 16*t < 2*p+e-x ∧
    x < 2*p+e ∧ (2*p+e+x).Prime ∧ (2*p+e-x).Prime := by
  have ht := mem_Ioc.mp (mem_filter.mp hp).1
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := distance_info hx
  unfold size at *
  exact ⟨h₀,by omega,by omega,by omega,h₂,h₃,h₄⟩

lemma actual (ht : 8192 ≤ t) (hp : p∈slice t) (hs : s∈slice t) :
    262144 ≤ p+s ∧ Even (p+s) ∧ Pair (p+s) p ∧ Mid (p+s) p := by
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hs,hs'⟩ := mem_filter.mp hs
  have := mem_Ioc.mp hp
  have := mem_Ioc.mp hs
  obtain ⟨u,hu⟩ := hp'.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := hs'.odd_of_ne_two (by omega)
  exact ⟨by omega,by rw [Nat.even_iff];omega,⟨by omega,hp',by simpa using hs'⟩,
    by unfold Mid;omega⟩

lemma offset_exact (hp : p∈slice t) (hs : s∈slice t) (he : e≤1)
    (hx : x∈common t p s e) : 2*p+e+x ∈ exactLabels (p+s) p e := by
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := distance_info ha
  obtain ⟨_,h₅,h₆,h₇,h₈⟩ := distance_info hb
  have := mem_Ioc.mp (mem_filter.mp hp).1
  have := mem_Ioc.mp (mem_filter.mp hs).1
  unfold size at *
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),⟨by omega,h₃,?_⟩,
    by unfold Mid;omega,2*p+e-x,⟨by omega,h₄,?_⟩,by omega,by omega⟩
  · rwa [show 2*(p+s)+2*e-(2*p+e+x) = 2*s+e-x by omega]
  rwa [show 2*(p+s)+2*e-(2*p+e-x) = 2*s+e+x by omega]

lemma exact_many (hp : p∈slice t) (hs : s∈slice t) (he : e≤1) :
    count t p s e ≤ ((exactLabels (p+s) p e).card:ℝ) := by
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn (fun x => 2*p+e+x)
    (fun _ hx => offset_exact hp hs he hx) (fun _ _ _ _ h => Nat.add_left_cancel h)

lemma exact_child (h : (exactLabels n p e).Nonempty) : Child n e p := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨_,h₁,hm,r,h₂,hne,hy⟩ := mem_filter.mp hq
  exact ⟨q,r,h₁,h₂,hne,hm,by unfold Nat.dist;omega⟩

#print axioms exact_many
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal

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

def weight (t : ℕ) (p : ℕ × ℕ) := count t p.1 p.2 0 * count t p.1 p.2 1
def duos (t : ℕ) := source t ×ˢ source t

lemma rectangle_area (p s t : ℕ) :
    ((rectangle (size t) p ∩ rectangle (size t) s).card:ℝ) = weight t (p,s) := by
  have he : rectangle (size t) p ∩ rectangle (size t) s =
      common t p s 0 ×ˢ common t p s 1 := by
    ext x
    simp only [rectangle,common,mem_inter,mem_product]
    tauto
  rw [he,card_product,Nat.cast_mul]
  rfl

lemma common_lower (t : ℕ) :
    (∑ p∈source t,((rectangle (size t) p).card:ℝ))^2 ≤
      (size t:ℝ)^2 * ∑ p∈duos t,weight t p := by
  have hs (p : ℕ) (_ : p∈source t) :
      rectangle (size t) p ⊆ range (size t) ×ˢ range (size t) := by
    intro x hx
    obtain ⟨hu,hv⟩ := mem_product.mp hx
    have := distance_info hu
    have := distance_info hv
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have ht := intersect_cs _ _ _ hs
  simp only [card_product,card_range,Nat.cast_pow,rectangle_area,← sq] at ht
  rw [duos,sum_product]
  exact ht
#print axioms common_lower
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory

lemma size_log (ht : 48 ≤ t) : log (size t) ≤ 2*log t := by
  have hu : ((size t:ℕ):ℝ) ≤ (t:ℝ)^2 := by
    exact_mod_cast (show size t ≤ t^2 by unfold size;nlinarith)
  have hl := log_le_log (by unfold size; positivity) hu
  rwa [log_pow,Nat.cast_ofNat] at hl

lemma source_lower : ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ 8*(source t).card*log t := by
  obtain ⟨C,hC⟩ := regular_from_mean (fun _ => one_le_goldbachBinarySingularSeries_of_even)
    window_mean
  filter_upwards [rich_lower hC,eventually_ge_atTop (48:ℕ)] with t ht hh
  change (t:ℝ) ≤ 4*(source t).card*log (size t) at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (size_log hh)
    (Nat.cast_nonneg (α:=ℝ) (source t).card)]

lemma source_upper (ht : 48 ≤ t) : (source t).card * log t ≤ 48 * (log 4) * t := by
  have hs : source t ⊆ (48*t).primesLE := by
    intro p hp
    obtain ⟨hp,hi⟩ := mem_filter.mp (source_slice _ hp)
    have := mem_Ioc.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,hi⟩
  have he := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) (48*t))
  rw [Chebyshev.theta_eq_sum_primesLE_log] at he
  have hu : ∑ p∈source t,log p ≤ ∑ p∈Nat.primesLE (48*t),log p :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => log_natCast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g:=fun p : ℕ => log p) ?_).trans (hu.trans ?_)
  · intro p hp
    have := mem_Ioc.mp (mem_filter.mp (source_slice _ hp)).1
    exact log_le_log (by positivity) (by exact_mod_cast (show t ≤ p by omega))
  push_cast at he
  linarith

lemma rect_lower (ht : 48 ≤ t) (h : p ∈ source t) :
    (size t:ℝ)^2 ≤ 4096*(log t)^4*(rectangle (size t) p).card := by
  obtain ⟨h₀,h₁⟩ := (mem_filter.mp h).2
  have h0 : (size t:ℝ) ≤ 16*(distances (size t) p 0).card * (log (size t))^2 := by
    rw [distance_card,show 4*p+2*0=4*p by omega]
    exact le_of_not_gt h₀
  have h1 : (size t:ℝ) ≤ 16*(distances (size t) p 1).card * (log (size t))^2 := by
    rw [distance_card,show 4*p+2*1=4*p+2 by omega]
    exact le_of_not_gt h₁
  unfold rectangle
  rw [sq,card_product,Nat.cast_mul]
  refine (mul_le_mul h0 h1 (by positivity) (by positivity)).trans ?_
  have hh := pow_le_pow_left₀ (log_natCast_nonneg _) (size_log ht) 4
  exact le_trans (by apply le_of_eq; ring :
    16*((distances (size t) p 0).card:ℝ)*(log (size t))^2 *
      (16*(distances (size t) p 1).card*(log (size t))^2) ≤
       256*((distances (size t) p 0).card:ℝ)*(distances (size t) p 1).card * (log (size t))^4)
    ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))

def scaled (t e : ℕ) (p : ℕ × ℕ) := count t p.1 p.2 e * (log t)^4
lemma scaled_pos (t e : ℕ) (p : ℕ × ℕ) : 0 ≤ scaled t e p :=
  mul_nonneg (count_pos _ _ _ _) (by positivity)

theorem mass_lower (ht : 48 ≤ t) :
    (duos t).card * (t:ℝ)^2 ≤ 8192 * ∑ y∈duos t,scaled t 0 y * scaled t 1 y := by
  have hn : 0 < (size t:ℝ) := by unfold size; positivity
  have h := sum_le_sum fun p hp => rect_lower ht (p:=p) hp
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have hv := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow (4096*(log t)^4)] at hv
  have hw := hv.trans (mul_le_mul_of_nonneg_left (common_lower t) (by positivity))
  have hu : (source t).card^2 * (size t:ℝ)^2 ≤
      4096^2 * (log t)^8 * ∑ y∈duos t,weight t y := by
    apply le_of_mul_le_mul_right _ (show 0 < (size t:ℝ)^2 by positivity)
    linarith only [hw]
  have hh : (∑ y∈duos t,scaled t 0 y * scaled t 1 y) =
      (log t)^8 * ∑ y∈duos t,weight t y := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold scaled weight
    ring
  rw [hh,duos,card_product,Nat.cast_mul]
  unfold size duos at hu
  push_cast at hu
  linarith only [hu, sq_nonneg (((source t).card:ℝ)*(t:ℝ))]

#print axioms mass_lower
#print axioms source_lower
end
end Barycenter.Overlap

/- The boundary comparison follows the six-coordinate argument in
   Barycenter.Cube.shifted_block, with arbitrary translations here. -/
namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

abbrev Dim := Fin 6
abbrev Point := Dim → ℕ
abbrev Vec (p : ℕ) := Dim → ZMod p

def block (N : ℕ) : Finset Point := Fintype.piFinset fun _ => range N

lemma block_mem {N : ℕ} {x : Point} : x∈block N ↔ ∀ c, x c < N := by
  simp [block,Fintype.mem_piFinset]

lemma block_count (N : ℕ) : (block N).card = N^6 := by
  simp [block,Dim]

lemma slide_inj (a : Point) : Function.Injective (fun x : Point => x + a) := by
  intro x y h
  funext j
  exact Nat.add_right_cancel (congrFun h j)

lemma shell {N R : ℕ} (h : R ≤ N) :
    ((N:ℝ)+2*R)^6-(N:ℝ)^6 ≤ 3000*R*(N:ℝ)^5 := by
  have hh : (R:ℝ) ≤ N := by exact_mod_cast h
  have he := abs_pow_sub_pow_le ((N:ℝ)+2*R) (N:ℝ) 6
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*R),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ N+2*R),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
      max_eq_left (by linarith)] at he
  refine ((le_abs_self _).trans he).trans ?_
  calc
    _ ≤ 2*(R:ℝ)*6*(3*(N:ℝ))^5 := by norm_num;gcongr;linarith
    _ ≤ _ := by linarith [show 0 ≤ (R:ℝ)*N^5 by positivity]

lemma omission {N R : ℕ} (h : R ≤ N) (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {S : Finset Point} (hs : S ⊆ block (N+2*R)) (hc : S.card=N^6) :
    |∑ x∈block (N+2*R),f x - ∑ x∈S,f x| ≤ 3000*R*(N:ℝ)^5 := by
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hf x).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs),block_count,hc]
  push_cast
  exact shell h

lemma shifted_block {N R : ℕ} (h : R ≤ N) (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {a : Point} (ha : ∀ i,a i ≤ R) :
    |∑ x∈block N,f x - ∑ x∈block N,f (x+a)| ≤ 6000*R*(N:ℝ)^5 := by
  have hs : (block N).image (fun x : Point => x + a) ⊆ block (N+2*R) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply block_mem.mpr
    intro c
    have := block_mem.mp hy c
    change y c+a c < _
    have := ha c
    omega
  have hc : ((block N).image (fun x : Point => x + a)).card=N^6 :=
    (card_image_of_injective _ (slide_inj a)).trans (block_count N)
  have he := omission h f hf hs hc
  rw [sum_image (slide_inj a).injOn] at he
  have h₁ := omission h f hf (show block N ⊆ block (N+2*R) from
    fun _ hx => block_mem.mpr fun _ => lt_of_lt_of_le (block_mem.mp hx _) (by omega)) (block_count N)
  exact (abs_sub_le _ (∑ x∈block (N+2*R), f x) _).trans (by
    rw [abs_sub_comm _ (∑ x∈block (N+2*R), f x)]
    linarith)

def residue (p : ℕ) (x : Point) : Vec p := fun i => (x i:ZMod p)
def liftV {p : ℕ} (x : Vec p) : Point := fun i => (x i).val
def move (a : ℕ) {p : ℕ} (v : Vec p) : Point := fun i => a*(v i).val

lemma residue_move (p d : ℕ) [NeZero p] (x : Point) (v : Vec p) :
    residue p (x+move d v) = residue p x + (d:ZMod p) • v := by
  funext i
  simp [residue,move]

lemma residue_dvd {p d : ℕ} (h : p ∣ d) (x : Point) {q : ℕ} (v : Vec q) :
    residue p (x+move d v) = residue p x := by
  have hd : (d:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  funext i
  simp [residue,move,hd]

lemma move_le [NeZero p] (v : Vec p) (d : ℕ) (i : Dim) :
    move d v i ≤ d*p := Nat.mul_le_mul_left d (ZMod.val_lt _).le

lemma vec_card (p : ℕ) [NeZero p] : Fintype.card (Vec p) = p^6 := by
  simp [Vec,Dim,ZMod.card]

#print axioms shifted_block
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


def Period (d : ℕ) (A : Point → ℝ) :=
  ∀ (x : Point) (q : ℕ) (v : Vec q), A (x+move d v) = A x
def rim (N R : ℕ) := 6000*(R:ℝ)*N^5

lemma rim_pos (N R : ℕ) : 0 ≤ rim N R := by unfold rim;positivity

lemma permute [Fact p.Prime] (hd : ¬p∣d) (x : Point) (f : Vec p → ℝ) :
    ∑ v : Vec p,f (residue p (x+move d v)) = ∑ v : Vec p,f v := by
  let g : Vec p → Vec p := fun v => residue p x + (d:ZMod p) • v
  have hn : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  have hi : Function.Injective g := by
    intro v w h
    exact smul_right_injective _ hn (add_left_cancel h)
  have hb : Function.Bijective g := ⟨hi,Finite.surjective_of_injective hi⟩
  simp_rw [residue_move]
  exact Equiv.sum_comp (Equiv.ofBijective g hb) f

lemma average_out [Fact p.Prime] {A : Point → ℝ} {f : Vec p → ℝ} {a : ℝ}
    (hd : ¬p∣d) (hper : Period d A) (ha : ∀ x, |A x| ≤ 1)
    (hf : ∀ v, |f v| ≤ 1) (hmean : ∑ v,f v = (p:ℝ)^6 * a)
    (hs : d*p ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,A x * f (residue p x) ≤ a * (∑ x∈block N,A x) + rim N R := by
  let F := fun x : Point => A x * f (residue p x)
  have hb (x : Point) : |F x| ≤ 1 := by
    unfold F
    rw [abs_mul]
    exact (mul_le_mul (ha x) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hh (v : Vec p) :
      ∑ x∈block N,F x ≤ (∑ x∈block N,F (x+move d v)) + rim N R := by
    have h := (abs_le.mp (shifted_block hr F hb (a:=move d v)
      (fun i => (move_le v d i).trans hs))).2
    exact sub_le_iff_le_add'.mp h
  have he (x : Point) (_ : x∈block N) :
      ∑ v : Vec p,F (x+move d v) = (p:ℝ)^6 * (a * A x) := by
    unfold F
    simp_rw [hper x p,← mul_sum,permute hd x f,hmean]
    ring
  have hw := sum_le_sum (s:=univ) fun v _ => hh v
  rw [sum_const,nsmul_eq_mul,card_univ,vec_card,Nat.cast_pow,sum_add_distrib,
      sum_const,nsmul_eq_mul,card_univ,vec_card,Nat.cast_pow,sum_comm,sum_congr rfl he,
      ← mul_sum,← mul_sum,← mul_add] at hw
  have hp : p.Prime := Fact.out
  have h0 := hp.pos
  exact le_of_mul_le_mul_left hw (by positivity : 0 < (p:ℝ)^6)

#print axioms average_out
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

abbrev SetP := Finset ℕ
abbrev Local := ∀ p : ℕ, Vec p → ℝ

def valid (P : SetP) := ∀ p∈P, p.Prime ∧ 18 ≤ p
def level (P : SetP) := ∏ p∈P,p
def coefficient (P : SetP) : ℝ := 18^P.card
def charge (P : SetP) : ℝ := ∏ p∈P,18/(p:ℝ)
def variance (p : ℕ) : ℝ := ((p:ℝ) - 1)/(18*(p:ℝ)^2)
def wave (f : Local) (P : SetP) (x : Point) := ∏ p∈P, f p (residue p x)

structure Centered (f : Local) : Prop where
  bounded : ∀ p : ℕ, p.Prime → 18 ≤ p → ∀ v : Vec p, |f p v| ≤ 1
  mean : ∀ (p : ℕ) [Fact p.Prime],18 ≤ p → ∑ v,f p v = 0
  second : ∀ (p : ℕ) [Fact p.Prime],18 ≤ p → ∑ v,(f p v)^2 = (p:ℝ)^6 * variance p

variable {P S T : SetP} {f : Local}
lemma valid.sub (hp : valid P) (hs : S ⊆ P) : valid S := fun i hi => hp i (hs hi)

lemma level_pos (hs : valid S) : 0 < level S :=
  prod_pos fun p hp => (hs p hp).1.pos
lemma level_dvd (hp : p∈S) : p∣level S := dvd_prod_of_mem _ hp
lemma level_factors (hs : valid S) : (level S).primeFactors = S :=
  Nat.primeFactors_prod (fun p hp => (hs p hp).1)
lemma level_ndvd (hs : valid S) (hp : p.Prime) (hn : p∉S) : ¬ p∣level S := by
  intro hd
  have hh := Nat.mem_primeFactors.mpr ⟨hp,hd,(level_pos hs).ne'⟩
  rw [level_factors hs] at hh
  exact hn hh

lemma coefficient_le (hs : valid S) : coefficient S ≤ (level S:ℝ) := by
  unfold coefficient level
  have hh : (18:ℕ)^S.card ≤ ∏ p∈S,p := by
    rw [← prod_const]
    exact prod_le_prod fun i hi => hs i hi |>.2
  exact_mod_cast hh

lemma level_card (hs : valid S) : S.card ≤ level S := by
  have hu : S ⊆ Icc 1 (level S) := by
    intro i hi
    exact mem_Icc.mpr ⟨(hs i hi).1.pos,Nat.le_of_dvd (level_pos hs) (level_dvd hi)⟩
  simpa using card_le_card hu

lemma wave_abs (hf : Centered f) (hs : valid S) (x : Point) : |wave f S x| ≤ 1 := by
  rw [wave,abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi =>
    hf.bounded i (hs i hi).1 (hs i hi).2 _)).trans_eq prod_const_one

lemma wave_per (hd : level S ∣ d) : Period d (wave f S) := by
  intro x q v
  refine prod_congr rfl fun i hi => ?_
  rw [residue_dvd (dvd_trans (level_dvd hi) hd)]

lemma prod_per {A B : Point → ℝ} (ha : Period d A) (hb : Period d B) :
    Period d (fun x => A x*B x) := by
  intro x q v
  dsimp only
  rw [ha x q v,hb x q v]

lemma cancel {p : ℕ} (hf : Centered f) (hs : valid S) (ht : valid T)
    (hp : p.Prime) (ha : 18 ≤ p) (hb : p∉S) (hc : p∉T)
    (hl : level S*level T*p ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f (insert p S) x*wave f T x ≤ rim N R := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : ¬p∣level S*level T :=
    fun h => (hp.dvd_mul.mp h).elim (level_ndvd hs hp hb) (level_ndvd ht hp hc)
  let A := fun x => wave f S x * wave f T x
  have hA : Period (level S*level T) A :=
    prod_per (wave_per (dvd_mul_right _ _)) (wave_per (dvd_mul_left _ _))
  have hB (x : Point) : |A x| ≤ 1 := by
    unfold A
    rw [abs_mul]
    exact (mul_le_mul (wave_abs hf hs _) (wave_abs hf ht _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have he : ∑ v,f p v = (p:ℝ)^6 * 0 := by rw [hf.mean p ha,mul_zero]
  have hu := average_out hd hA hB (hf.bounded p hp ha) he hl hr
  rw [zero_mul,zero_add] at hu
  refine le_trans ?_ hu
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  unfold A wave
  rw [prod_insert hb]
  ring

#print axioms cancel
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local}

lemma variance_bounds (hp : 18 ≤ p) :
    0 ≤ variance p ∧ variance p ≤ 1 ∧ (18:ℝ)^2 * variance p ≤ 18/(p:ℝ) := by
  have hh : (18:ℝ) ≤ p := by exact_mod_cast hp
  have ht : 0 < (p:ℝ) := by linarith
  unfold variance
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  field_simp
  linarith

lemma squares (hf : Centered f) (hs : valid S) (hl : level S ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,(wave f S x)^2 ≤
      (N:ℝ)^6 * (∏ p∈S,variance p) + (S.card:ℝ) * rim N R := by
  induction S using Finset.induction_on with
  | empty => simp [wave,block_count]
  | @insert p S hp ih =>
    obtain ⟨hp',ha⟩ := hs p (mem_insert_self _ _)
    let _ : Fact p.Prime := ⟨hp'⟩
    have hs' := hs.sub (subset_insert _ _)
    have h₁ : level S * p ≤ R := by simpa only [level,prod_insert hp,mul_comm p] using hl
    have h₂ : level S ≤ R := (Nat.le_mul_of_pos_right _ hp'.pos).trans h₁
    have h₃ := ih hs' h₂
    let A := fun x => (wave f S x)^2
    have hper : Period (level S) A := by
      intro x q v
      unfold A
      rw [wave_per (dvd_refl (level S)) x q v]
    have hb (x : Point) : |A x| ≤ 1 := by
      rw [show A x=(wave f S x)^2 from rfl,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (wave_abs hf hs' _)
    have hg (v : Vec p) : |(f p v)^2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hf.bounded p hp' ha _)
    have he := average_out (level_ndvd hs' hp' hp) hper hb hg (hf.second p ha) h₁ hr
    have hh : ∑ x∈block N,(wave f (insert p S) x)^2 =
        ∑ x∈block N,A x * (f p (residue p x))^2 := by
      refine sum_congr rfl fun x _ => ?_
      unfold A wave
      rw [prod_insert hp,mul_pow,mul_comm]
    rw [hh,prod_insert hp,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    have hv := variance_bounds ha
    refine he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h₃ hv.1) _).trans ?_)
    have ht := mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (rim_pos N R)) hv.2.1
    linarith only [ht]

lemma distinct_one (hf : Centered f) (hs : valid S) (ht : valid T)
    (hne : ¬ S ⊆ T) (hl : level S * level T ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f S x * wave f T x ≤ rim N R := by
  obtain ⟨p,hp,hn⟩ := not_subset.mp hne
  have he : level S = p * level (S.erase p) := (mul_prod_erase S (fun i => i) hp).symm
  have hl' : level (S.erase p) * level T * p ≤ R := by
    rw [mul_comm _ p,← mul_assoc,← he]
    exact hl
  have hu := cancel hf (hs.sub (erase_subset _ _)) ht (hs p hp).1
    (hs p hp).2 (notMem_erase _ _) hn hl' hr
  rwa [insert_erase hp] at hu

lemma distinct (hf : Centered f) (hs : valid S) (ht : valid T)
    (hne : S ≠ T) (hl : level S * level T ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f S x * wave f T x ≤ rim N R := by
  by_cases hx : S ⊆ T
  · have hy : ¬ T ⊆ S := fun h => hne (Subset.antisymm hx h)
    rw [mul_comm] at hl
    simpa only [mul_comm (wave f S _) (wave f T _)] using distinct_one hf ht hs hy hl hr
  exact distinct_one hf hs ht hx hl hr

#print axioms squares
#print axioms distinct
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local}

def tested (P : SetP) (D : ℕ) := P.powerset.filter fun S => level S ≤ D
def gain (P : SetP) (D : ℕ) := ∑ S∈tested P D,charge S
def score (f : Local) (P : SetP) (D : ℕ) (x : Point) :=
  ∑ S∈tested P D,coefficient S * wave f S x
def survives (f : Local) (P : SetP) (x : Point) :=
  ∀ p∈P, f p (residue p x) = 1/(p:ℝ)
def spill (N D : ℕ) := (D:ℝ)^3 * rim N (D^2)
variable {D : ℕ}

lemma tested_info (hp : valid P) (hs : S∈tested P D) : valid S ∧ level S ≤ D :=
  ⟨hp.sub (mem_powerset.mp (mem_filter.mp hs).1),(mem_filter.mp hs).2⟩
lemma tested_count (hp : valid P) (D : ℕ) : (tested P D).card ≤ D := by
  have hh : Set.MapsTo level (tested P D) (Icc 1 D) := by
    intro S hs
    have h := tested_info hp hs
    exact mem_Icc.mpr ⟨level_pos h.1,h.2⟩
  have hi : Set.InjOn level (tested P D) := by
    intro S hS T hT he
    rw [← level_factors (tested_info hp hS).1,he,level_factors (tested_info hp hT).1]
  simpa using card_le_card_of_injOn level hh hi

lemma charge_pos (S : SetP) : 0 ≤ charge S := prod_nonneg fun _ _ => by positivity
lemma coef_pos (S : SetP) : 0 ≤ coefficient S := by unfold coefficient; positivity

lemma exact_score {x : Point} (h : survives f P x) (D : ℕ) :
    score f P D x = gain P D := by
  refine sum_congr rfl fun S hs => ?_
  have hh := mem_powerset.mp (mem_filter.mp hs).1
  rw [coefficient,← prod_const,wave,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [h i (hh hi),← mul_div_assoc,mul_one]

lemma local_cost (hs : valid S) :
    coefficient S ^ 2 * (∏ p∈S,variance p) ≤ charge S := by
  rw [coefficient,← prod_const,← prod_pow,← prod_mul_distrib]
  exact prod_le_prod₀ (fun p hp => mul_nonneg (sq_nonneg _) (variance_bounds (hs p hp).2).1)
    (fun p hp => (variance_bounds (hs p hp).2).2.2)

lemma one_pair (hf : Centered f) (hp : valid P)
    (hs : S∈tested P D) (ht : T∈tested P D) (hD : 1 ≤ D) (hn : D^2 ≤ N) :
    ∑ x∈block N, coefficient S * wave f S x * (coefficient T * wave f T x) ≤
      (if S=T then (N:ℝ)^6 * charge S else 0) + spill N D := by
  obtain ⟨hs',hsD⟩ := tested_info hp hs
  obtain ⟨ht',htD⟩ := tested_info hp ht
  have cs := (coefficient_le hs').trans (Nat.cast_le.mpr hsD)
  have ct := (coefficient_le ht').trans (Nat.cast_le.mpr htD)
  have hc := coef_pos S
  have hd := coef_pos T
  have hz := rim_pos N (D^2)
  have hu : coefficient S * coefficient T ≤ (D:ℝ)^2 :=
    (mul_le_mul cs ct hd (Nat.cast_nonneg _)).trans_eq (sq _).symm
  simp_rw [mul_mul_mul_comm (coefficient S) _ (coefficient T),← mul_sum]
  by_cases he : S=T
  · subst T
    simp only [ite_true,← sq]
    have hq := squares hf hs' (hsD.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) hn
    refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (local_cost hs') (by positivity)
    have hl : (S.card:ℝ) ≤ D := by exact_mod_cast (level_card hs').trans hsD
    rw [← mul_assoc,spill,pow_succ (D:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hc cs _)
      hl (Nat.cast_nonneg _) (by positivity)) hz
  rw [ite_eq_right he, zero_add,spill]
  have hR : level S * level T ≤ D^2 := by rw [sq];exact Nat.mul_le_mul hsD htD
  refine (mul_le_mul_of_nonneg_left (distinct hf hs' ht' he hR hn) (mul_nonneg hc hd)).trans ?_
  exact mul_le_mul_of_nonneg_right (hu.trans (pow_le_pow_right₀
    (by exact_mod_cast hD) (by decide : 2 ≤ 3))) hz

#print axioms one_pair
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local} {D : ℕ}

lemma gain_one (P : SetP) (hD : 1 ≤ D) : 1 ≤ gain P D := by
  have hh : (∅ : SetP) ∈ tested P D := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simpa [level] using hD⟩
  exact (show (1:ℝ)=charge ∅ by simp [charge]).trans_le
    (single_le_sum (f:=charge) (fun _ _ => charge_pos _) hh)

lemma total_cost (hf : Centered f) (hp : valid P) (hD : 1 ≤ D) (hn : D^2 ≤ N) :
    ∑ x∈block N,(score f P D x)^2 ≤ (N:ℝ)^6 * gain P D + 6000*(D:ℝ)^7*N^5 := by
  have hh := sum_le_sum fun S hs => sum_le_sum fun T ht => one_pair hf hp hs ht hD hn
  have he (S : SetP) (hs : S∈tested P D) :
      ∑ T∈tested P D, ((if S=T then (N:ℝ)^6 * charge S else 0) + spill N D) =
      (N:ℝ)^6 * charge S + (tested P D).card * spill N D := by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hs,sum_const,nsmul_eq_mul]
  simp only [score,sq,sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext S
    rw [sum_comm]
  refine hh.trans ?_
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_assoc
    ((tested P D).card:ℝ),← sq]
  refine add_le_add le_rfl ?_
  have ht : ((tested P D).card:ℝ) ≤ D := by exact_mod_cast tested_count hp D
  have hv : 0 ≤ spill N D := mul_nonneg (by positivity) (rim_pos _ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2) hv).trans_eq ?_
  rw [spill,rim,Nat.cast_pow]
  ring

theorem sieve_count {U : Finset Point} (hf : Centered f) (hp : valid P)
    (hD : 1 ≤ D) (hn : D^2 ≤ N) (hc : 6000*D^7 ≤ N)
    (hu : U ⊆ block N) (hs : ∀ x∈U,survives f P x) :
    U.card * gain P D ≤ 2*(N:ℝ)^6 := by
  have hg := gain_one P hD
  have he : U.card * (gain P D)^2 ≤ (N:ℝ)^6 * gain P D + 6000*(D:ℝ)^7*N^5 := by
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans
      (total_cost hf hp hD hn))
    rw [← nsmul_eq_mul,← sum_const]
    exact le_of_eq (sum_congr rfl fun x hx => by rw [exact_score (hs x hx)])
  have ht : 6000*(D:ℝ)^7*N^5 ≤ (N:ℝ)^6 := by
    rw [pow_succ' (N:ℝ) 5]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0<gain P D by linarith)
  linarith only [he,ht,mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤ (N:ℝ)^6 by positivity)]

#print axioms sieve_count
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {D : ℕ}
def whole (P : SetP) := ∑ S∈P.powerset,charge S
def expense (P : SetP) := ∑ S∈P.powerset,charge S * log (level S)
def meanLog (P : SetP) := ∑ p∈P,log p / p

lemma whole_product (P : SetP) :
    whole P = ∏ p∈P,(1+18/(p:ℝ)) := by rw [prod_one_add];rfl
lemma whole_pos (P : SetP) : 0 < whole P := by
  rw [whole_product]
  exact prod_pos fun _ _ => by positivity
lemma meanLog_pos (P : SetP) : 0 ≤ meanLog P :=
  sum_nonneg fun _ _ => div_nonneg (log_natCast_nonneg _) (by positivity)

lemma expense_bound (hp : valid P) :
    expense P ≤ whole P * (18 * meanLog P) := by
  induction P using Finset.induction_on with
  | empty => simp [expense,level,meanLog]
  | @insert p P h ih =>
    have hs := hp.sub (subset_insert _ _)
    have hh := (hp p (mem_insert_self _ _)).1.pos
    have ht (S : SetP) (hS : S∈P.powerset) :
        charge (insert p S)*log (level (insert p S)) =
        18/(p:ℝ) * (log p * charge S + charge S * log (level S)) := by
      have hn : p∉S := fun h₁ => h (mem_powerset.mp hS h₁)
      have hl := level_pos (hs.sub (mem_powerset.mp hS))
      have he : level (insert p S) = p*level S := prod_insert hn
      rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity),charge,prod_insert hn]
      unfold charge
      ring
    have he : expense (insert p P) =
        (1+18/(p:ℝ))*expense P + 18/(p:ℝ) * (log p * whole P) := by
      rw [expense,sum_powerset_insert h,sum_congr rfl ht,← mul_sum,sum_add_distrib,← mul_sum]
      unfold expense whole
      ring
    have hm : meanLog (insert p P) = log p/p + meanLog P := sum_insert h
    have hw : whole (insert p P) = (1+18/(p:ℝ))*whole P := by
      rw [whole_product,prod_insert h,whole_product]
    have hx := mul_le_mul_of_nonneg_left (ih hs) (show 0 ≤ 1+18/(p:ℝ) by positivity)
    rw [he,hm,hw]
    have hw' := whole_pos P
    have hl := log_natCast_nonneg p
    have hv : 0 ≤ 18/(p:ℝ)*(18/(p:ℝ))*(log p*whole P) := by positivity
    simp only [div_eq_mul_inv] at hx hv ⊢
    linarith only [hx,hv]

lemma clip_gain (hp : valid P) (hd : 1 < D)
    (h : 36*meanLog P ≤ log D) : whole P ≤ 2 * gain P D := by
  have hh (S : SetP) (_ : S∈P.powerset) :
      charge S * log D ≤ (if level S ≤ D then charge S else 0) * log D +
        charge S * log (level S) := by
    by_cases hl : level S ≤ D
    · rw [ite_eq_left hl]
      exact le_add_of_nonneg_right (mul_nonneg (charge_pos _) (log_natCast_nonneg _))
    rw [ite_eq_right hl,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr (le_of_not_ge hl))) (charge_pos _)
  have he := sum_le_sum hh
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_filter] at he
  change whole P * log D ≤ gain P D * log D + expense P at he
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hd : (1:ℝ)<D))
  linarith only [he,expense_bound hp,mul_le_mul_of_nonneg_left h (whole_pos P).le]

#print axioms clip_gain
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open AnalyticNumberTheory.PrimeDistribution

def sievers (z : ℕ) := z.primesLE \ (17:ℕ).primesLE
lemma sievers_valid (z : ℕ) : valid (sievers z) := by
  intro p hp
  obtain ⟨hp,ha⟩ := mem_sdiff.mp hp
  have hh := (Nat.mem_primesLE.mp hp).2
  exact ⟨hh,Nat.lt_of_not_ge (fun h => ha (Nat.mem_primesLE.mpr ⟨h,hh⟩))⟩

lemma small_expense : ∀ᶠ z : ℕ in atTop, 36*meanLog (sievers z) ≤ log ((z^72:ℕ):ℝ) := by
  have hu := mertens_first_theorem_tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu.eventually_lt_const (show (1:ℝ)<2 by norm_num),eventually_ge_atTop (2:ℕ)]
    with z h hz
  change (∑ p∈Nat.primesLE ⌊(z:ℝ)⌋₊,log p / p)/ log z < 2 at h
  rw [Nat.floor_natCast,div_lt_iff₀ (log_pos (by exact_mod_cast (show 1<z by omega) : (1:ℝ)<z))] at h
  have hs : meanLog (sievers z) ≤ ∑ p∈Nat.primesLE z,log p / p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
      div_nonneg (log_natCast_nonneg _) (by positivity)
  rw [Nat.cast_pow,log_pow]
  push_cast
  linarith

lemma single_log (p : ℕ) :
    18*(p:ℝ)⁻¹ - 324*((p:ℝ)^2)⁻¹ ≤ log (1+18/(p:ℝ)) := by
  let a := 18/(p:ℝ)
  have h₀ : 0 ≤ a := by unfold a;positivity
  have ht : 0 < 1+a := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ht)
  rw [show 18*(p:ℝ)⁻¹ - 324*((p:ℝ)^2)⁻¹ = a-a^2 by unfold a;ring]
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ ht]
  nlinarith [show 0 ≤ a^3 by positivity]

def tailSum := ∑' p : ℕ, ((p:ℝ)^2)⁻¹
def startCost := ∑ p∈(17:ℕ).primesLE, (p:ℝ)⁻¹
def logLoss := 18*(startCost + 2*mertensOneBound - meisselMertensConstant) + 324*tailSum

lemma whole_log (hz : 17 ≤ z) (hl : 1 ≤ log z) :
    18*log (log z) - logLoss ≤ log (whole (sievers z)) := by
  have hs := Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)
  have hh : ∑ p∈sievers z,((p:ℝ)^2)⁻¹ ≤ tailSum :=
    hs.sum_le_tsum (sievers z) (fun i _ => by positivity)
  have ht := (abs_le.mp (abs_mertens_two_sub_le (by exact_mod_cast (show 2 ≤ z by omega) :
      (2:ℝ) ≤ z))).1
  rw [Nat.floor_natCast] at ht
  have hk := div_le_self (by have := mertensOneBound_pos; positivity : 0 ≤ 2*mertensOneBound) hl
  have hi : ∑ p∈sievers z,(p:ℝ)⁻¹ = (∑ p∈z.primesLE,(p:ℝ)⁻¹) - startCost :=
    sum_sdiff_eq_sub (Nat.primesLE_mono hz)
  have he := sum_le_sum (s:=sievers z) (fun p _ => single_log p)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hi] at he
  rw [whole_product,log_prod (fun p _ => by positivity)]
  unfold logLoss
  linarith only [he,hh,ht,hk]

theorem gain_bound : ∀ᶠ z : ℕ in atTop,
    (log z)^18 ≤ exp logLoss * (2*gain (sievers z) (z^72)) := by
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small_expense,hu.eventually_ge_atTop 1,eventually_ge_atTop (17:ℕ)]
    with z h hl hz
  change 1 ≤ log z at hl
  have hp : 0 < log z := by linarith
  have he : 18*log (log z) ≤ logLoss + log (whole (sievers z)) :=
    by linarith only [whole_log hz hl]
  have hh := Real.exp_le_exp.mpr he
  rw [exp_add,exp_log (whole_pos _),← show ((18:ℕ):ℝ)=18 by norm_num,
      exp_nat_mul,exp_log hp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (clip_gain (sievers_valid z) (one_lt_pow₀ (by omega) (by decide : 72 ≠ 0)) h) (exp_pos _).le)

#print axioms gain_bound
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


lemma root_pick (M : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, M ≤ z ∧ 6000 ≤ z ∧ z^600 ≤ t ∧ t < (z+1)^600 := by
  let V := M + 6000
  filter_upwards [eventually_ge_atTop (V^600)] with t ht
  have hv : 6000 ≤ V := by unfold V; omega
  have hex : ∃ i : ℕ, t < (i+V)^600 := by
    refine ⟨t, (by omega : t<t+V).trans_le ?_⟩
    exact Nat.le_self_pow (by decide) _
  have he := Nat.find_spec hex
  have hh : ∀ j < Nat.find hex, ¬ t < (j+V)^600 := fun j hj => Nat.find_min hex hj
  change t < (Nat.find hex+V)^600 at he
  generalize Nat.find hex = i at he hh
  cases i with
  | zero => rw [zero_add] at he;exact False.elim (he.not_ge ht)
  | succ i =>
    rw [show i+1+V=i+V+1 by omega] at he
    have ha : V ≤ i+V := Nat.le_add_left _ _
    exact ⟨i+V,(Nat.le_add_right M 6000).trans ha,hv.trans ha,le_of_not_gt (hh i (Nat.lt_succ_self i)),he⟩

def major := (1200:ℝ)^18 * exp logLoss * 4 * 48^6

lemma major_pos : 0 < major := by unfold major; positivity

theorem system_bound :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, 6000 ≤ z ∧ z ≤ t ∧
      ∀ {f : Local} {U : Finset Point}, Centered f → U ⊆ block (48*t) →
      (∀ x∈U,survives f (sievers z) x) →
      U.card * (log t)^18 ≤ major * (t:ℝ)^6 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp gain_bound
  filter_upwards [root_pick M] with t ht
  obtain ⟨z,hz,hb,hl,hu⟩ := ht
  have h0 : 0 < z := by omega
  have hzt : z ≤ t := (Nat.le_self_pow (by decide : 600 ≠ 0) _).trans hl
  have ht : 0 < t := h0.trans_le hzt
  have hh : 6000*(z^72)^7 ≤ 48*t := by
    refine le_trans ?_ (hl.trans (show t ≤ 48*t by omega))
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right h0 (by decide)
  have hq : (z^72)^2 ≤ 48*t := by
    refine (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 7)).trans ?_
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<6000)).trans hh
  have hlog : log t ≤ 1200 * log z := by
    have hs : (t:ℝ) ≤ (z:ℝ)^1200 := by
      have he : t ≤ z^1200 := by
        rw [show 1200=2*600 from rfl,pow_mul]
        exact hu.le.trans (Nat.pow_le_pow_left (by nlinarith : z+1 ≤ z^2) _)
      exact_mod_cast he
    have hv := log_le_log (by positivity) hs
    rwa [log_pow,show ((1200:ℕ):ℝ) = 1200 by norm_num] at hv
  refine ⟨z,hb,hzt,?_⟩
  intro f U hf hu hs
  have hc := sieve_count hf (sievers_valid z) (one_le_pow₀ (n:=72) h0) hq hh hu hs
  have hw := hM z hz
  have he := (pow_le_pow_left₀ (log_natCast_nonneg t) hlog 18).trans
    ((mul_pow (1200:ℝ) (log z) 18).le.trans
      (mul_le_mul_of_nonneg_left hw (by positivity)))
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) U.card)).trans ?_
  push_cast at hc
  unfold major
  have hE : 0 ≤ 2*1200^18*exp logLoss := by positivity
  linarith only [mul_le_mul_of_nonneg_left hc hE]

#print axioms system_bound
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


abbrev Label := Bool ⊕ (Bool × Fin 4 × Bool)
def owner (b : Bool) : Dim := if b then 1 else 0
def arm (i : Fin 4) : Dim := ⟨i.val+2,by omega⟩
def slope {K : Type} [CommRing K] (i : Label) (x : Dim → K) : K :=
  match i with
  | Sum.inl b => x (owner b)
  | Sum.inr (b,k,s) => 2*x (owner b) + if s then x (arm k) else -x (arm k)

def shift (e : ℕ) (i : Label) : ℕ := Sum.elim (fun _ => 0) (fun _ => e) i
def form (e : ℕ) (i : Label) (v : Vec p) : ZMod p := slope i v + (shift e i:ZMod p)
def axisV (i : Dim) : Dim → ℤ := fun k => if k=i then 1 else 0
def span2 (i j : Label) : Dim × Dim :=
  match i,j with
  | Sum.inl a, Sum.inl b => (owner a,owner b)
  | Sum.inl a, Sum.inr (_,k,_) => (owner a,arm k)
  | Sum.inr (_,k,_), Sum.inl b => (arm k,owner b)
  | Sum.inr (a,k,_), Sum.inr (b,_,_) =>
    if a=b then (owner a,arm k) else (owner a,owner b)

def witness (i j : Label) : Dim → ℤ :=
  let c := span2 i j
  fun k => slope j (axisV c.2) * axisV c.1 k - slope j (axisV c.1) * axisV c.2 k

lemma label_card : Fintype.card Label = 18 := by simp [Label]

lemma slope_add {K : Type} [CommRing K] (i : Label) (x y : Dim → K) (c : K) :
    slope i (x+c • y) = slope i x + c * slope i y := by
  rcases i with a|⟨b,k,s⟩
  · rfl
  cases s <;> simp [slope] <;> ring

lemma slope_of_int (p : ℕ) (i : Label) (v : Dim → ℤ) :
    slope i (fun k => (v k:ZMod p)) = ((slope i v:ℤ):ZMod p) := by
  rcases i with a|⟨b,k,s⟩
  · rfl
  cases s <;> simp [slope]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4800000 in
lemma checked_minors : ∀ i j : Label, i ≠ j →
    slope j (witness i j) = 0 ∧ (slope i (witness i j)).natAbs ∈ Finset.Icc 1 4 := by
  decide +kernel

lemma independent (hp : 18 ≤ p) {i j : Label} (h : i≠j) :
    ∃ v : Vec p, slope i v ≠ 0 ∧ slope j v = 0 := by
  obtain ⟨ha,hb⟩ := checked_minors i j h
  obtain ⟨hc,hd⟩ := mem_Icc.mp hb
  refine ⟨fun k => (witness i j k:ZMod p),?_⟩
  rw [slope_of_int,slope_of_int,ha,Int.cast_zero]
  refine ⟨?_,rfl⟩
  intro he
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hm := Int.natAbs_dvd_natAbs.mpr hh
  rw [Int.natAbs_natCast] at hm
  have := Nat.le_of_dvd hc hm
  omega

lemma active (hp : 18 ≤ p) (i : Label) :
    ∃ v : Vec p, slope i v ≠ 0 := by
  let a : Label := Sum.inl false
  let b : Label := Sum.inl true
  by_cases h : i=a
  · obtain ⟨v,hv,_⟩ := independent hp (show i≠b by rw [h];decide)
    exact ⟨v,hv⟩
  obtain ⟨v,hv,_⟩ := independent hp h
  exact ⟨v,hv⟩

#print axioms checked_minors
#print axioms independent
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable [Fact p.Prime] {i j : Label}

def bump (e : ℕ) (i : Label) {p : ℕ} (x : Vec p) : ℝ :=
  1/(p:ℝ) - if form e i x = 0 then 1 else 0

lemma bump_le (e : ℕ) (i : Label) (x : Vec p) : |bump e i x| ≤ 1 := by
  have h : p.Prime := Fact.out
  have hp : (1:ℝ) ≤ p := by exact_mod_cast h.pos
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp
  have ht : 0 ≤ 1/(p:ℝ) := by positivity
  unfold bump
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma form_step (e : ℕ) (i : Label) (x v : Vec p) (u : ZMod p) :
    form e i (x+u • v) = form e i x + u*slope i v := by
  rw [form,form,slope_add]
  ring

lemma bump_sum (e : ℕ) (x v : Vec p) (h : slope i v ≠ 0) :
    ∑ u : ZMod p, bump e i (x+u • v) = 0 := by
  have he (u : ZMod p) :
      form e i (x+u • v) = 0 ↔ u = (-form e i x)/slope i v := by
    rw [form_step,eq_div_iff h,add_eq_zero_iff_neg_eq,eq_comm]
  simp only [bump,he,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]
  have hp := (Fact.out : p.Prime).pos
  field_simp
  ring

lemma bump_zero (e : ℕ) {v : Vec p} (h : slope i v ≠ 0)
    (A : Vec p → ℝ) (ha : ∀ (x : Vec p) (u : ZMod p), A (x+u • v) = A x) :
    ∑ x : Vec p, bump e i x * A x = 0 := by
  let g := fun x : Vec p => bump e i x * A x
  have he (u : ZMod p) (_ : u∈univ) :
      ∑ x : Vec p,g (x+u • v) = ∑ x : Vec p,g x :=
    Equiv.sum_comp (Equiv.addRight (u • v)) g
  have hh := sum_congr rfl he
  rw [sum_comm,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  have hl (x : Vec p) (_ : x∈univ) : ∑ u : ZMod p,g (x+u • v) = 0 := by
    unfold g
    simp_rw [ha,← sum_mul,bump_sum e x v h,zero_mul]
  rw [sum_congr rfl hl,sum_const_zero] at hh
  have hp := (Fact.out : p.Prime).pos
  exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)

lemma bump_mean (hp : 18 ≤ p) (i : Label) (e : ℕ) :
    ∑ x : Vec p, bump e i x = 0 := by
  obtain ⟨v,hv⟩ := active hp i
  simpa only [mul_one] using bump_zero e hv (fun _ => 1) (fun _ _ => rfl)

lemma bump_off (hp : 18 ≤ p) (h : i ≠ j) (e : ℕ) :
    ∑ x : Vec p,bump e i x * bump e j x = 0 := by
  obtain ⟨v,hv,hw⟩ := independent hp h
  exact bump_zero e hv (bump e j) (fun x u => by simp [bump,form_step,hw])

#print axioms bump_off
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable [Fact p.Prime]

lemma bump_diag (hp : 18 ≤ p) (i : Label) (e : ℕ) :
    ∑ x : Vec p,bump e i x * bump e i x = (p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2) := by
  have h (x : Vec p) : bump e i x * bump e i x =
      (2/(p:ℝ)-1)*bump e i x + (1/(p:ℝ)-(1/(p:ℝ))^2) := by
    unfold bump
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,bump_mean hp,mul_zero,zero_add,sum_const,nsmul_eq_mul,
    card_univ,vec_card,Nat.cast_pow]

lemma bump_square (hp : 18 ≤ p) (e : ℕ) :
    ∑ x : Vec p,(∑ i : Label,bump e i x)^2 =
      (18:ℝ) * ((p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2)) := by
  have h (i : Label) (_ : i∈univ) :
      ∑ j : Label,∑ x : Vec p, bump e i x*bump e j x =
      (p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2) := by
    rw [sum_eq_single i]
    · exact bump_diag hp i e
    · intro j _ hj
      exact bump_off hp hj.symm e
    simp
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_univ,label_card]
  norm_num [sq]

def sampler (e : ℕ) : Local := fun _ x => (∑ i : Label,bump e i x)/18

theorem sampler_centered (e : ℕ) : Centered (sampler e) := by
  constructor
  · intro p hp _ v
    let _ : Fact p.Prime := ⟨hp⟩
    rw [sampler,abs_div,abs_of_pos (by norm_num : (0:ℝ)<18),div_le_iff₀ (by norm_num)]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => bump_le e i v).trans
      (by rw [sum_const,nsmul_eq_mul,card_univ,label_card];norm_num))
  · intro p _ hp
    simp only [sampler,← sum_div]
    rw [sum_comm]
    simp only [bump_mean hp,sum_const_zero,zero_div]
  intro p _ hp
  simp only [sampler,div_pow,← sum_div]
  rw [bump_square hp,variance]
  field_simp

#print axioms sampler_centered
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal

def chosen (p s : ℕ) (b : Bool) := if b then s else p
def make (p s : ℕ) (X : Fin 4 → ℕ) : Point := Fin.cons p (Fin.cons s X)

lemma owner_make (p s : ℕ) (b : Bool) (X : Fin 4 → ℕ) :
    make p s X (owner b) = chosen p s b := by cases b <;> rfl
lemma arm_make (p s : ℕ) (k : Fin 4) (X : Fin 4 → ℕ) :
    make p s X (arm k) = X k := by
  rw [make,show arm k = k.succ.succ from rfl,Fin.cons_succ,Fin.cons_succ]

lemma makes_prime {l : ℕ} (hp : p.Prime) (hl : l.Prime) (hs : l < p) : (p:ZMod l) ≠ 0 := by
  intro hh
  exact hs.ne ((Nat.prime_dvd_prime_iff_eq hl hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hh))

lemma forms_avoid {l : ℕ} (hl : l.Prime) (hlt : l ≤ t) (hp : p∈slice t) (hs : s∈slice t)
    {X : Fin 4 → ℕ} (hx : ∀ k,X k ∈ common t p s e) (i : Label) :
    form e i (residue l (make p s X)) ≠ 0 := by
  have hh (b : Bool) : chosen p s b ∈ slice t := by cases b;exact hp;exact hs
  rcases i with b | ⟨b,k,u⟩
  · have ha := mem_filter.mp (hh b)
    have := mem_Ioc.mp ha.1
    simpa [form,slope,residue,owner_make,shift] using makes_prime ha.2 hl (by omega)
  have hg : X k ∈ distances (size t) (chosen p s b) e := by
    cases b
    · exact (mem_inter.mp (hx k)).1
    exact (mem_inter.mp (hx k)).2
  obtain ⟨_,_,hu,hv,hw,ha,hb⟩ := offset_info (hh b) hg
  cases u
  · have hk := makes_prime hb hl (by omega)
    rw [Nat.cast_sub hw.le] at hk
    simp only [form,slope,shift,Sum.elim_inr,Bool.false_eq_true,ite_false,residue,owner_make,arm_make]
    push_cast at hk
    convert hk using 1
    ring
  have hk := makes_prime ha hl (by omega)
  simp only [form,slope,shift,Sum.elim_inr,ite_true,residue,owner_make,arm_make]
  push_cast at hk
  convert hk using 1
  ring

lemma survives_make (hz : z ≤ t) (hp : p∈slice t) (hs : s∈slice t)
    {X : Fin 4 → ℕ} (hx : ∀ k,X k ∈ common t p s e) :
    survives (sampler e) (sievers z) (make p s X) := by
  intro l hl
  obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hl).1
  have he := forms_avoid hb (ha.trans hz) hp hs hx
  simp only [sampler,bump,ite_eq_right (he _),sub_zero,sum_const,nsmul_eq_mul,card_univ,label_card]
  push_cast
  ring

#print axioms survives_make
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal

abbrev Entry := Σ _ab : ℕ × ℕ, Fin 4 → ℕ
def catalogue (t e : ℕ) : Finset Entry :=
  (duos t).sigma fun y => Fintype.piFinset fun _ => common t y.1 y.2 e
def encode (x : Entry) := make x.1.1 x.1.2 x.2
def trials (t e : ℕ) := (catalogue t e).image encode

lemma code_inj : Function.Injective encode := by
  rintro ⟨⟨p,s⟩,x⟩ ⟨⟨q,r⟩,y⟩ h
  change make p s x = make q r y at h
  have hp : p=q := congrFun h 0
  have hs : s=r := congrFun h 1
  have hx : x=y := by
    funext k
    simpa only [arm_make] using congrFun h (arm k)
  subst q r y
  rfl

lemma trials_count (t e : ℕ) :
    ((trials t e).card:ℝ) = ∑ y∈duos t,count t y.1 y.2 e ^ 4 := by
  rw [trials,card_image_of_injective _ code_inj,catalogue,card_sigma,Nat.cast_sum]
  refine sum_congr rfl fun _ _ => ?_
  simp [count]

lemma trials_info (hz : z ≤ t) (e : ℕ) :
    trials t e ⊆ block (48*t) ∧ ∀ x∈trials t e, survives (sampler e) (sievers z) x := by
  have h (x : Point) (hx : x∈trials t e) :
      x∈block (48*t) ∧ survives (sampler e) (sievers z) x := by
    obtain ⟨⟨⟨p,s⟩,X⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hy
    obtain ⟨hp,hs⟩ := mem_product.mp h₁
    have hp' : p∈slice t := source_slice _ hp
    have hs' : s∈slice t := source_slice _ hs
    have hX : ∀ k,X k∈common t p s e := Fintype.mem_piFinset.mp h₂
    refine ⟨block_mem.mpr ?_,survives_make hz hp' hs' hX⟩
    have ha := mem_Ioc.mp (mem_filter.mp hp').1
    have hb := mem_Ioc.mp (mem_filter.mp hs').1
    intro i
    change make p s X i < _
    refine Fin.cases (by change p < _;omega) (fun i => ?_) i
    refine Fin.cases (by change s < _;omega) (fun i => ?_) i
    rw [show i.succ.succ = arm i from rfl,arm_make]
    exact (offset_info hp' (mem_inter.mp (hX i)).1).2.1
  exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩

theorem fourth_raw : ∀ᶠ t : ℕ in atTop, ∀ e : ℕ,
    (∑ y∈duos t,count t y.1 y.2 e ^4) * (log t)^18 ≤ major * (t:ℝ)^6 := by
  filter_upwards [system_bound] with t h e
  obtain ⟨z,_,hz,he⟩ := h
  obtain ⟨hs,hv⟩ := trials_info hz e
  rw [← trials_count]
  exact he (sampler_centered e) hs hv

#print axioms fourth_raw
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal

lemma subset_lower (t : ℕ) (T : Finset ℕ) :
    (∑ p∈T,((rectangle (size t) p).card:ℝ))^2 ≤
      (size t:ℝ)^2 * ∑ p∈T ×ˢ T,weight t p := by
  have hs (p : ℕ) (_ : p∈T) :
      rectangle (size t) p ⊆ range (size t) ×ˢ range (size t) := by
    intro x hx
    obtain ⟨hu,hv⟩ := mem_product.mp hx
    have := distance_info hu
    have := distance_info hv
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have ht := intersect_cs _ _ _ hs
  simp only [card_product,card_range,Nat.cast_pow,rectangle_area,← sq] at ht
  rw [sum_product]
  exact ht

theorem subset_mass (ht : 48 ≤ t) {T : Finset ℕ} (hT : T ⊆ source t) :
    ((T ×ˢ T)).card * (t:ℝ)^2 ≤ 8192 * ∑ y∈(T ×ˢ T),scaled t 0 y * scaled t 1 y := by
  have hn : 0 < (size t:ℝ) := by unfold size; positivity
  have h := sum_le_sum (s:=T) fun p hp => rect_lower ht (p:=p) (hT hp)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have hv := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow (4096*(log t)^4)] at hv
  have hw := hv.trans (mul_le_mul_of_nonneg_left (subset_lower t T) (by positivity))
  have hu : T.card^2 * (size t:ℝ)^2 ≤
      4096^2 * (log t)^8 * ∑ y∈(T ×ˢ T),weight t y := by
    apply le_of_mul_le_mul_right _ (show 0 < (size t:ℝ)^2 by positivity)
    linarith only [hw]
  have hh : (∑ y∈(T ×ˢ T),scaled t 0 y * scaled t 1 y) =
      (log t)^8 * ∑ y∈(T ×ˢ T),weight t y := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold scaled weight
    ring
  rw [hh,card_product,Nat.cast_mul]
  unfold size at hu
  push_cast at hu
  linarith only [hu, sq_nonneg ((T.card:ℝ)*(t:ℝ))]


def bonus (K : ℝ) := major * K^2
lemma bonus_pos (K : ℝ) : 0 ≤ bonus K := mul_nonneg major_pos.le (sq_nonneg _)

theorem upper_moment : ∀ᶠ t : ℕ in atTop, ∀ (K : ℝ) {T : Finset ℕ},
    T ⊆ source t → (t:ℝ) ≤ K * T.card * log t → ∀ e : ℕ,
    ∑ y∈T ×ˢ T,(scaled t e y)^4 ≤ bonus K * (T ×ˢ T).card * (t:ℝ)^4 := by
  filter_upwards [fourth_raw,eventually_ge_atTop (48:ℕ)] with t h ht K T hT hK e
  have hh : T ×ˢ T ⊆ duos t := product_subset_product hT hT
  refine (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity)).trans ?_
  have hp := log_pos (by exact_mod_cast (show 1<t by omega) : (1:ℝ)<t)
  apply le_of_mul_le_mul_right _ (show 0 < (log t)^2 by positivity)
  have he : (∑ y∈duos t,(scaled t e y)^4) * (log t)^2 =
      (∑ y∈duos t,count t y.1 y.2 e ^ 4) * (log t)^18 := by
    rw [sum_mul,sum_mul]
    exact sum_congr rfl fun y _ => by unfold scaled;ring
  rw [he]
  refine (h e).trans ?_
  have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2
  rw [bonus,card_product,Nat.cast_mul]
  have hm := major_pos
  linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ major*(t:ℝ)^4)]

#print axioms upper_moment
#print axioms subset_mass
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {a b c u v w B K D : ℝ}
def bound (K : ℝ) := 1 + 65536 * bonus K
def quota (B : ℝ) := 1/(32768*B)
lemma bound_one (K : ℝ) : 1 ≤ bound K :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (bonus_pos K))
lemma quota_pos (hB : 1 ≤ B) : 0 < quota B := by unfold quota;positivity

lemma excess (hu : 0 ≤ u) (hv : 0 ≤ v) (hB : 1 ≤ B) (ht : 0 ≤ w)
    (h : B*w ≤ u ∨ B*w ≤ v) :
    u*v*w^2 ≤ (u^4 + v^4)/B^2 := by
  rw [le_div_iff₀ (by positivity)]
  have he : (B*w)^2 ≤ (max u v)^2 :=
    pow_le_pow_left₀ (by positivity) (le_max_iff.mpr h) _
  have hh : u*v ≤ (max u v)^2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hv (by positivity)
  rw [mul_assoc,← mul_pow,mul_comm w B]
  refine (mul_le_mul hh he (by positivity) (by positivity)).trans ?_
  rcases le_total u v with h|h
  · rw [max_eq_right h]
    nlinarith [show 0 ≤ u^4 by positivity]
  rw [max_eq_left h]
  nlinarith [show 0 ≤ v^4 by positivity]

lemma tiny_case (hu : 0 ≤ u) (hv : 0 ≤ v) (hB : 1 ≤ B)
    (h : u ≤ quota B*w ∧ v ≤ B*w ∨ u ≤ B*w ∧ v ≤ quota B*w) :
    u*v*w^2 ≤ w^4/32768 := by
  have hb : B≠0 := by linarith
  have hh : u*v ≤ quota B*w*(B*w) := by
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact mul_le_mul h₁ h₂ hv (hu.trans h₁)
    rw [mul_comm (quota B*w)]
    exact mul_le_mul h₁ h₂ hv (hu.trans h₁)
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by
    unfold quota
    field_simp)

def strong (t : ℕ) (B : ℝ) (y : ℕ × ℕ) :=
  quota B * t ≤ scaled t 0 y ∧ quota B * t ≤ scaled t 1 y

lemma clip_pair (t : ℕ) (y : ℕ × ℕ) (hB : 1 ≤ B) :
    scaled t 0 y * scaled t 1 y * (t:ℝ)^2 ≤
      (scaled t 0 y ^ 4 + scaled t 1 y ^ 4) / B^2 +
      ((t:ℝ)^4/32768 + if strong t B y then B^2*(t:ℝ)^4 else 0) := by
  let u := scaled t 0 y
  let v := scaled t 1 y
  have hu : 0 ≤ u := scaled_pos _ _ _
  have hv : 0 ≤ v := scaled_pos _ _ _
  have ht := Nat.cast_nonneg (α:=ℝ) t
  by_cases hx : B*t ≤ u ∨ B*t ≤ v
  · exact (excess hu hv hB ht hx).trans (le_add_of_nonneg_right
      (add_nonneg (by positivity) (by split <;> positivity)))
  push Not at hx
  refine le_add_of_nonneg_of_le (by positivity) ?_
  by_cases hs : strong t B y
  · rw [ite_eq_left hs]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hx.1.le hx.2.le hv (by positivity))
      (sq_nonneg (t:ℝ))).trans_eq (by ring)
  rw [ite_eq_right hs,add_zero]
  refine tiny_case hu hv hB ?_
  by_cases hh : quota B*t ≤ u
  · exact Or.inr ⟨hx.1.le,le_of_not_ge (fun h => hs ⟨hh,h⟩)⟩
  exact Or.inl ⟨le_of_not_ge hh,hx.2.le⟩

def denseSet (t : ℕ) (B : ℝ) (T : Finset ℕ) := (T ×ˢ T).filter (strong t B)

lemma clipped_total (t : ℕ) (T : Finset ℕ) (hB : 1 ≤ B) :
    (∑ y∈T ×ˢ T,scaled t 0 y * scaled t 1 y) * (t:ℝ)^2 ≤
      ((∑ y∈T ×ˢ T,scaled t 0 y ^4) + (∑ y∈T ×ˢ T,scaled t 1 y ^4))/B^2 +
      ((T ×ˢ T).card * ((t:ℝ)^4/32768) + (denseSet t B T).card * (B^2*(t:ℝ)^4)) := by
  rw [sum_mul]
  refine (sum_le_sum fun y _ => clip_pair t y hB).trans_eq ?_
  rw [sum_add_distrib,← sum_div,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  rfl

#print axioms clipped_total
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {T : Finset ℕ} {K B : ℝ}

lemma cap (K : ℝ) : 65536 * bonus K ≤ bound K ^ 2 := by
  have hs := bound_one K
  have hu : 65536 * bonus K ≤ bound K := le_add_of_nonneg_left zero_le_one
  exact hu.trans (by rw [sq];exact le_mul_of_one_le_right (by linarith) hs)

lemma dense_algebra {D M A X Y H : ℝ} (hD : 0 ≤ D) (hM : 0 < M)
    (hl : D*M^2 ≤ 8192*A)
    (hx : X ≤ bonus K * D*M^4) (hy : Y ≤ bonus K * D*M^4)
    (hc : A*M^2 ≤ (X+Y)/bound K^2 + (D*(M^4/32768) + H*(bound K^2*M^4))) :
    D ≤ 16384*bound K^2*H := by
  have hb := bound_one K
  have he : (X+Y)/bound K^2 ≤ D*(M^4/32768) := by
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right (cap K) (by positivity : 0 ≤ D*M^4)
    linarith only [hh,hx,hy]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M^4)
  linarith only [he,hc,mul_le_mul_of_nonneg_right hl (sq_nonneg M)]

def off (t : ℕ) (B : ℝ) (T : Finset ℕ) := (T ×ˢ T).filter fun y => good t y.1 y.2 (quota B)

lemma off_count (t : ℕ) (T : Finset ℕ) (B : ℝ) :
    (denseSet t B T).card ≤ (off t B T).card + T.card := by
  have he : denseSet t B T ⊆ off t B T ∪ T.image (fun p => (p,p)) := by
    rintro ⟨p,s⟩ hx
    obtain ⟨ht,ha,hb⟩ := mem_filter.mp hx
    by_cases hs : p=s
    · subst s
      exact mem_union_right _ (mem_image_of_mem (fun p => (p,p)) (mem_product.mp ht).1)
    refine mem_union_left _ (mem_filter.mpr ⟨ht,hs,?_⟩)
    intro e he
    interval_cases e
    · exact ha
    exact hb
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))

def divisor (K : ℝ) := 32768 * bound K ^ 2
lemma divisor_pos (K : ℝ) : 0 < divisor K := by
  have hh := bound_one K
  unfold divisor
  positivity

lemma eventually_full (K : ℝ) (hk : 0 < K) :
    ∀ᶠ t : ℕ in atTop, ∀ T : Finset ℕ,
      (t:ℝ) ≤ K*T.card*log t → divisor K ≤ T.card := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hd := divisor_pos K
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(K*divisor K))),
    eventually_ge_atTop (2:ℕ)] with t ht ht' S hs
  change log t / (t:ℝ) < 1/(K*divisor K) at ht
  have hl := log_pos (by exact_mod_cast (show 1<t by omega) : (1:ℝ)<t)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at ht
  apply le_of_mul_le_mul_right _ (show 0 < K*log t by positivity)
  linarith

theorem subset_density {K : ℝ} (hk : 0 < K) :
    ∀ᶠ t : ℕ in atTop, ∀ T : Finset ℕ, T ⊆ source t →
      (t:ℝ) ≤ K*T.card*log t →
        (T.card:ℝ)^2 ≤ divisor K * (off t (bound K) T).card := by
  filter_upwards [upper_moment,eventually_ge_atTop (48:ℕ),eventually_full K hk]
    with t h ht hh T hT hK
  have hu := h K hT hK
  have hd := dense_algebra (Nat.cast_nonneg _) (by positivity : (0:ℝ)<t)
    (subset_mass ht hT) (hu 0) (hu 1) (clipped_total t T (bound_one K))
  rw [card_product,Nat.cast_mul] at hd
  have hc : ((denseSet t (bound K) T).card:ℝ) ≤
      ((off t (bound K) T).card:ℝ) + T.card := by exact_mod_cast off_count t T (bound K)
  have hl := mul_le_mul_of_nonneg_right (hh T hK) (Nat.cast_nonneg (α:=ℝ) T.card)
  unfold divisor at *
  linarith only [hl,hd,mul_le_mul_of_nonneg_left hc (sq_nonneg (bound K))]

#print axioms subset_density
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Diagonal
variable {X : ℕ} {c : ℝ}

def band (X : ℕ) := (Icc (2*X) (4*X) ×ˢ range (4*X)).filter fun a =>
  Even a.1 ∧ Pair a.1 a.2 ∧ Mid a.1 a.2

def plentiful (X : ℕ) (c : ℝ) (n p : ℕ) :=
  p ≠ n-p ∧ ∀ e : ℕ, e≤1 →
    c*X ≤ ((exactLabels n p e).card:ℝ)*(log X)^4

def winners (X : ℕ) (c : ℝ) :=
  (band X).filter fun y => plentiful X c y.1 y.2

def join (y : ℕ × ℕ) := (y.1+y.2,y.1)
lemma join_inj : Function.Injective join := by
  intro a b h
  simp only [join,Prod.mk.injEq] at h
  exact Prod.ext h.2 (by omega)

lemma factors_prime {n p : ℕ} (hp : Pair n p) : p.Prime ∧ (n-p).Prime := hp.2

lemma exact_ok (h : p∈exactLabels n m e) :
    Pair (2*n+2*e) p ∧ Mid (2*n+2*e) p ∧
      ∃ r, Pair (2*n+2*e) r ∧ p≠r ∧ p+r=4*m+2*e :=
  (mem_filter.mp h).2

lemma winner_child (hx : 0<X) (hc : 0<c) {y : ℕ × ℕ} (h : y∈winners X c) :
    Even y.1 ∧ Pair y.1 y.2 ∧ Mid y.1 y.2 ∧ y.2 ≠ y.1-y.2 ∧
    ∀ e : ℕ, e≤1 → Child y.1 e y.2 := by
  obtain ⟨hy,hp,hr⟩ := mem_filter.mp h
  obtain ⟨ha,hb,hd⟩ := (mem_filter.mp hy).2
  refine ⟨ha,hb,hd,hp,fun e he => exact_child ?_⟩
  by_contra h0
  have hh := hr e he
  rw [not_nonempty_iff_eq_empty.mp h0,card_empty,Nat.cast_zero,zero_mul] at hh
  exact (not_lt_of_ge hh) (by positivity)

lemma good_exact (hp : p∈slice t) (hs : s∈slice t) (hg : good t p s c) (e : ℕ) (he : e≤1) :
    c*t ≤ ((exactLabels (p+s) p e).card:ℝ)*(log t)^4 :=
  (hg.2 e he).trans (mul_le_mul_of_nonneg_right (exact_many hp hs he) (by positivity))

lemma joined (hc : 0 < c) (ht : 8192 ≤ t) (h₁ : 10*t ≤ X) (h₂ : X ≤ 16*t)
    (h : (p,s)∈truePairs t c) : join (p,s) ∈ winners X (c/16) := by
  obtain ⟨hs₀,hg⟩ := mem_filter.mp h
  obtain ⟨hp,hs⟩ := mem_product.mp hs₀
  have hp' : p∈slice t := source_slice _ hp
  have hs' : s∈slice t := source_slice _ hs
  have := mem_Ioc.mp (mem_filter.mp hp').1
  have := mem_Ioc.mp (mem_filter.mp hs').1
  have ha := actual ht hp' hs'
  change (p+s,p)∈winners X (c/16)
  have hv : p+s ≤ 4*X := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨by dsimp;omega,hv⟩,mem_range.mpr (by dsimp;omega)⟩,ha.2⟩,
    ?_,fun e he => ?_⟩
  · change p≠p+s-p
    rw [Nat.add_sub_cancel_left]
    exact hg.1
  have hh := good_exact hp' hs' hg e he
  have hl : log t ≤ log X := log_le_log (by positivity)
    (Nat.cast_le.mpr (show t ≤ X by omega))
  refine le_trans (b:=c*t) ?_ (hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) hl 4) (by positivity)))
  have he' : (X:ℝ) ≤ 16*t := by exact_mod_cast h₂
  linarith only [mul_le_mul_of_nonneg_left he' hc.le]

#print axioms winner_child
#print axioms joined
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {X : ℕ}

def supply (X : ℕ) := (4*X).primesLE.filter fun p => X ≤ 2*p
def splitPair (y : ℕ × ℕ) := (y.2,y.1-y.2)

lemma band_square (X : ℕ) : (band X).card ≤ (supply X).card ^ 2 := by
  rw [sq,← card_product]
  refine card_le_card_of_injOn splitPair ?_ ?_
  · rintro ⟨n,p⟩ hx
    obtain ⟨hi,_,hp,hm⟩ := mem_filter.mp hx
    have hv : 2*X ≤ n ∧ n ≤ 4*X := mem_Icc.mp (mem_product.mp hi).1
    obtain ⟨ha,hb⟩ := factors_prime hp
    change Mid n p at hm
    unfold Mid at hm
    change (p,n-p) ∈ supply X ×ˢ supply X
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by dsimp;omega,ha⟩,by dsimp;omega⟩,
       mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by dsimp;omega,hb⟩,by dsimp;omega⟩⟩
  intro a ha b hb he
  have hp := (mem_filter.mp ha).2.2.1.1
  have hq := (mem_filter.mp hb).2.2.1.1
  simp only [splitPair,Prod.mk.injEq] at he
  exact Prod.ext (by omega) he.1

lemma supply_upper (hx : 4 ≤ X) : (supply X).card * log X ≤ 8*log 4*X := by
  have he := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) (4*X))
  rw [Chebyshev.theta_eq_sum_primesLE_log] at he
  have hu : ∑ p∈supply X,log p ≤ ∑ p∈Nat.primesLE (4*X),log p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => log_natCast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g:=fun p : ℕ => 2 * log p) ?_).trans ?_
  · intro p hp
    have hh := (mem_filter.mp hp).2
    have hs : (X:ℝ) ≤ (p:ℝ)^2 := by
      exact_mod_cast (show X ≤ p^2 by nlinarith [show 2 ≤ p by omega])
    have hl := log_le_log (by positivity) hs
    rwa [log_pow,Nat.cast_ofNat] at hl
  rw [← mul_sum]
  push_cast at he
  linarith

theorem band_upper (hx : 4 ≤ X) :
    (band X).card * (log X)^2 ≤ (8*log 4)^2 * (X:ℝ)^2 := by
  have hh : ((band X).card:ℝ) ≤ ((supply X).card:ℝ)^2 := by exact_mod_cast band_square X
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg X)) (supply_upper hx) _

lemma joined_count {c : ℝ} (hc : 0<c)
    (ht : 8192 ≤ t) (h₁ : 10*t ≤ X) (h₂ : X ≤ 16*t) :
    (truePairs t c).card ≤ (winners X (c/16)).card := by
  refine card_le_card_of_injOn join ?_ join_inj.injOn
  rintro ⟨p,s⟩ h
  exact joined hc ht h₁ h₂ h

def c0 := quota (bound 8)/16
def c1 := 16384 * divisor 8

lemma c0_pos : 0 < c0 := div_pos (quota_pos (bound_one _)) (by norm_num)
lemma c1_pos : 0 < c1 := mul_pos (by norm_num) (divisor_pos _)

theorem winners_lower : ∀ᶠ X : ℕ in atTop,
    (X:ℝ)^2 ≤ c1 * (winners X c0).card * (log X)^2 := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((subset_density (by norm_num : (0:ℝ)<8)).and source_lower)
  filter_upwards [eventually_ge_atTop (16*n),eventually_ge_atTop (16*8192)] with X hx hh
  let t := X/16+1
  have ht : 8192 ≤ t := by unfold t;omega
  have h₁ : 10*t ≤ X := by unfold t;omega
  have h₂ : X ≤ 16*t := by unfold t;omega
  obtain ⟨hd,hp⟩ := hn t (by unfold t;omega)
  have hu := hd (source t) (Subset.refl _) hp
  have hw := joined_count (quota_pos (bound_one 8)) ht h₁ h₂
  have hv : (source t).card ^ 2 ≤ divisor 8 * (winners X c0).card :=
    hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) (divisor_pos _).le)
  have hq : (X:ℝ) ≤ 16*t := by exact_mod_cast h₂
  have hl : log t ≤ log X := log_le_log (by positivity)
    (Nat.cast_le.mpr (show t ≤ X by omega))
  have hk : (X:ℝ) ≤ 128*(source t).card * log X := by
    linarith only [hq,hp,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (source t).card)]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg X) hk 2).trans ?_
  unfold c1
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (log X))]

#print axioms winners_lower
#print axioms band_upper
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


def denom := c1 * ((8*log 4)^2 + 1)
def rate := 1/denom
lemma denom_pos : 0 < denom := mul_pos c1_pos (by positivity)
lemma rate_pos : 0 < rate := div_pos one_pos denom_pos

lemma winners_frequent : ∀ᶠ X : ℕ in atTop,
    rate*(band X).card ≤ (winners X c0).card := by
  filter_upwards [winners_lower,eventually_ge_atTop (4:ℕ)] with X hx ht
  have hl := log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  have he := mul_le_mul_of_nonneg_left hx (sq_nonneg (8*log 4))
  have ha := band_upper ht
  rw [rate,div_mul_eq_mul_div,one_mul,div_le_iff₀ denom_pos]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  unfold denom
  linarith only [he,ha,hx,sq_nonneg (X:ℝ)]

/-- Positive density inside all actual central Goldbach parents.
    Both branches have a lower bound for the number of distinct first labels at exact distance zero. -/
theorem prime_density :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      δ * (band X).card ≤ (winners X c).card ∧
      (X:ℝ)^2 ≤ c1 * (winners X c).card * (log X)^2 ∧
      ∀ y∈winners X c, 2*X ≤ y.1 ∧ y.1 ≤ 4*X ∧ 262144 ≤ y.1 ∧
        Even y.1 ∧ Pair y.1 y.2 ∧ Mid y.1 y.2 ∧ y.2 ≠ y.1-y.2 ∧
        ∀ e : ℕ,e≤1 → Child y.1 e y.2 ∧
          c*X ≤ ((exactLabels y.1 y.2 e).card:ℝ)*(log X)^4 := by
  refine ⟨c0,rate,c0_pos,rate_pos,?_⟩
  filter_upwards [winners_frequent,winners_lower,eventually_ge_atTop (131072:ℕ)]
    with X h₁ h₂ ht
  refine ⟨h₁,h₂,fun y hy => ?_⟩
  obtain ⟨ha,hb,hc,hd,he⟩ := winner_child (by omega) c0_pos hy
  have hv := mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
  exact ⟨hv.1,hv.2,by omega,ha,hb,hc,hd,fun e h => ⟨he e h,(mem_filter.mp hy).2.2 e h⟩⟩

#print axioms prime_density
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Barycenter.Diagonal AnalyticNumberTheory.AdditiveNumberTheory

def friends (t : ℕ) (B : ℝ) (p : ℕ) :=
  (source t).filter fun s => good t p s (quota B)
def isolated (t : ℕ) (B c : ℝ) :=
  (source t).filter fun p => ((friends t B p).card:ℝ) < c * (slice t).card

lemma isolated_small (t : ℕ) {B c : ℝ} :
    ((off t B (isolated t B c)).card:ℝ) ≤
      (isolated t B c).card * (c * (slice t).card) := by
  let T := isolated t B c
  have hs : off t B T ⊆ T.biUnion fun p => (friends t B p).image (fun s => (p,s)) := by
    rintro ⟨p,s⟩ hx
    obtain ⟨ht,hg⟩ := mem_filter.mp hx
    obtain ⟨hp,hs⟩ := mem_product.mp ht
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨s,mem_filter.mpr ⟨(mem_filter.mp hs).1,hg⟩,rfl⟩⟩
  have hu := (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum fun p _ => (card_image_le : ((friends t B p).image (fun s => (p,s))).card ≤
      (friends t B p).card)))
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2.le

lemma slice_scale : ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ 4*(slice t).card*log t := by
  filter_upwards [slice_lower,eventually_ge_atTop (48:ℕ)] with t ht hh
  change (t:ℝ) ≤ 2*(slice t).card*log (size t) at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (size_log hh)
    (Nat.cast_nonneg (α:=ℝ) (slice t).card)]

lemma almost_source {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℕ in atTop,
    (((slice t \ source t).card):ℝ) ≤ ε * (slice t).card := by
  obtain ⟨C,hC⟩ := regular_from_mean (fun _ => one_le_goldbachBinarySingularSeries_of_even)
    window_mean
  have h48 : Tendsto (fun t : ℕ => 48*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t≤48*t by omega) tendsto_id
  have hL := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h48)).eventually_ge_atTop (96*C/ε)
  filter_upwards [h48.eventually hC,hL,eventually_ge_atTop (1:ℕ),slice_lower]
    with t hc hl ht hsl
  let L := log ((48*t:ℕ):ℝ)
  have hlp : 0 < L := log_pos (by exact_mod_cast (show 1 < 48*t by omega))
  change 96*C/ε ≤ L at hl
  change (t:ℝ) ≤ 2*(slice t).card*L at hsl
  change ((scarce (48*t)).card:ℝ)*L^2 ≤ C*((48*t:ℕ):ℝ) at hc
  push_cast at hc
  have hn : (slice t \ source t).card ≤ (scarce (48*t)).card := by
    rw [card_sdiff_of_subset (source_slice _)]
    have hs := count_rich ht
    change (slice t).card ≤ (source t).card + _ at hs
    omega
  have he := (div_le_iff₀ hε).mp hl
  refine (Nat.cast_le.mpr hn).trans ?_
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hlp)
  linarith only [hc,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_right hsl (by positivity : (0:ℝ)≤ε*L)]

#print axioms almost_source
end
end Barycenter.Overlap

namespace Barycenter.Overlap
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Barycenter.Diagonal

lemma few_isolated {ε : ℝ} (he : 0 < ε) :
    ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      ((isolated t B c).card:ℝ) ≤ ε*(slice t).card := by
  let K := 4/ε
  have hk : 0 < K := by unfold K;positivity
  have hd := divisor_pos K
  refine ⟨bound K, ε/divisor K,bound_one K,by positivity,?_⟩
  filter_upwards [subset_density hk,slice_scale] with t hu hs
  let T := isolated t (bound K) (ε/divisor K)
  change (T.card:ℝ) ≤ _
  by_contra! hn
  have heq : K*ε=4 := by unfold K;field_simp
  have hp : 4*(slice t).card ≤ K*T.card :=
    (show 4*((slice t).card:ℝ) = K*(ε*(slice t).card) by rw [← mul_assoc,heq]).trans_le
      (mul_le_mul_of_nonneg_left hn.le hk.le)
  have hT := hu T (filter_subset _ _)
    (hs.trans (mul_le_mul_of_nonneg_right hp (log_natCast_nonneg _)))
  have hh := hT.trans (mul_le_mul_of_nonneg_left
    (isolated_small t (B:=bound K) (c:=ε/divisor K)) hd.le)
  have ht : 0 < (T.card:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hx : (T.card:ℝ)^2 ≤ T.card * (ε*(slice t).card) :=
    hh.trans_eq (by change divisor K * ((T.card:ℝ) * (ε/divisor K * (slice t).card)) = _
                    field_simp)
  rw [sq] at hx
  exact hn.not_ge (le_of_mul_le_mul_left hx ht)

theorem many_partners {ε : ℝ} (he : 0 < ε) :
    ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ᶠ t : ℕ in atTop,
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ ε*(slice t).card ∧
      ∀ p∈slice t,p∉E → ∃ A ⊆ slice t, δ*(slice t).card ≤ (A.card:ℝ) ∧
      ∀ s∈A,p≠s ∧ Even (p+s) ∧ Pair (p+s) p ∧ Mid (p+s) p ∧
      ∀ e : ℕ, e≤1 → Child (p+s) e p ∧
         c*t ≤ ((exactLabels (p+s) p e).card:ℝ)*(log t)^4 := by
  obtain ⟨B,δ,hb,hδ,h⟩ := few_isolated (by positivity : 0 < ε/2)
  have hq := quota_pos hb
  refine ⟨quota B,δ,hq,hδ,?_⟩
  filter_upwards [h,almost_source (by positivity : 0 < ε/2),eventually_ge_atTop (8192:ℕ)]
    with t hi hs ht
  let E := (slice t \ source t) ∪ isolated t B δ
  have he' : (E.card:ℝ) ≤ ((slice t \ source t).card:ℝ)+(isolated t B δ).card := by
    exact_mod_cast card_union_le _ _
  refine ⟨E,by linarith only [he',hi,hs],fun p hp hE => ?_⟩
  have hp' : p∈source t := by
    by_contra hv
    exact hE (mem_union_left _ (mem_sdiff.mpr ⟨hp,hv⟩))
  have hv : δ*(slice t).card ≤ ((friends t B p).card:ℝ) :=
    le_of_not_gt fun hh => hE (mem_union_right _ (mem_filter.mpr ⟨hp',hh⟩))
  refine ⟨friends t B p,(filter_subset _ _).trans (source_slice _),hv,fun s hs' => ?_⟩
  have hS := source_slice t (mem_filter.mp hs').1
  have hg := (mem_filter.mp hs').2
  obtain ⟨_,ha,hv,hm⟩ := actual ht hp hS
  refine ⟨hg.1,ha,hv,hm,fun e hr => ?_⟩
  have hk := good_exact hp hS hg e hr
  refine ⟨exact_child ?_,hk⟩
  by_contra hx
  rw [not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero,zero_mul] at hk
  exact hk.not_gt (by positivity)

#print axioms many_partners
end
end Barycenter.Overlap