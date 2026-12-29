-- Exact zero-error prime parents on sets of prescribed rows, and bias of every low-count subfamily.
-- Partial result. Compile ThreePrimes first.
import ThreePrimes

-- SumSpect
namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal Triple
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000
variable {i j p s n e₀ t N a v x : ℕ} {P E S : Finset ℕ} {H D : ℝ}

lemma pair_spectrum (hS : P ⊆ Icc 1 N) (hh : ∀ p∈P,∀ s∈P,p+s∈Icc 1 N)
    (hn : 0 < N) (W : ℕ → ℂ)
    (hw : ∀ a∈Icc 1 N, ‖expSum W (Icc 1 N) ((a:ℝ)/N)‖ ≤ H) :
    ‖∑ p∈P,∑ s∈P,W (p+s)‖ ≤ H*(P.card:ℝ) := by
  let I := Icc 1 N
  let U := fun _ : ℕ => (1:ℂ)
  let T := fun a : ℕ => expSum U P ((a:ℝ)/N)
  have heq : (N:ℂ)*(∑ p∈P,∑ s∈P,W (p+s)) =
      ∑ a∈I,expSum W I ((a:ℝ)/N)*conj (T a)*conj (T a) := by
    simp only [T,U,expSum,one_mul,map_sum,mul_sum,sum_mul]
    rw [sum_comm (s:=I)]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm (s:=I)]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_comm (s:=I)]
    have h (j : ℕ) (hj : j∈I) :
        ∑ a∈I, W j * e ((a:ℝ)/N*j)*conj (e ((a:ℝ)/N*s))*conj (e ((a:ℝ)/N*p)) =
          W j*(if j=p+s then (N:ℂ) else 0) := by
      rw [←freq_delta hj (hh p hp s hs),mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Nat.cast_add,mul_add,e_add,map_mul]
      ring
    rw [sum_congr rfl h]
    simp [mul_ite,I,hh p hp s hs,mul_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  rw [←Complex.norm_natCast,←norm_mul,heq,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ a∈I,H*‖T a‖^2) (sum_le_sum fun a ha => ?_) ?_
  · rw [norm_mul,norm_mul,RCLike.norm_conj,mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_right (hw a ha) (sq_nonneg _)
  rw [←mul_sum]
  unfold T I
  rw [fourier_energy hS]
  simp [U,mul_left_comm]
end
end Barycenter.RowSpectrum

-- SumExact
-- Specialization of the popular shifts in PrimeFamilyProof, keeping equality and both centralities.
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

def Exact (n e p : ℕ) :=
  let m := 2*n+2*e
  ∃ q r, Pair m q ∧ Pair m r ∧ q ≠ r ∧ Mid m q ∧ Mid m r ∧ q+r=4*p+2*e

lemma cross_exact {t p s e x : ℕ} (hp : p ∈ slice t) (hs : s ∈ slice t) (he : e ≤ 1)
    (hx : x ∈ distances (48*t) p e) (hy : x ∈ distances (48*t) s e) :
    Exact (p+s) e p := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  obtain ⟨hx,hq,hp',a,b⟩ := distance_info hx
  obtain ⟨_,_,hs',c,d⟩ := distance_info hy
  refine ⟨2*p+e+x,2*p+e-x,⟨by omega,a,?_⟩,⟨by omega,b,?_⟩,by omega,
    by unfold Mid; omega,by unfold Mid; omega,by omega⟩
  · rwa [show 2*(p+s)+2*e-(2*p+e+x)=2*s+e-x by omega]
  · rwa [show 2*(p+s)+2*e-(2*p+e-x)=2*s+e+x by omega]

end
end Barycenter.Diagonal

namespace Barycenter.Diagonal
open Filter Finset Real
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma popular {α : Type} [DecidableEq α] (P : Finset ℕ) (Z : Finset α) (nz : Z.Nonempty)
    (D : ℕ → Finset α) (sub : ∀ p ∈ P, D p ⊆ Z)
    (W : ℝ) (hw : 0 ≤ W) (size : ∀ p ∈ P, (Z.card:ℝ) ≤ W*(D p).card) :
    ∃ z ∈ Z, (P.card:ℝ) ≤ W*(P.filter (fun p => z ∈ D p)).card := by
  let F (z : α) := P.filter fun p => z ∈ D p
  obtain ⟨z,hz,hmax⟩ := exists_max_image Z (fun i => (F i).card) nz
  refine ⟨z,hz,?_⟩
  have identity : (∑ p ∈ P, ((D p).card:ℝ)) = ∑ i ∈ Z, ((F i).card:ℝ) := by
    have eq (p : ℕ) (hp : p ∈ P) : Z.filter (fun i => i ∈ D p) = D p :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (sub p hp))
    rw [sum_congr rfl (fun p hp => congrArg (fun A : Finset α => (A.card:ℝ)) (eq p hp).symm)]
    unfold F
    simp_rw [← sum_boole]
    rw [sum_comm]
  have he := sum_le_sum size
  rw [sum_const,nsmul_eq_mul,← mul_sum,identity] at he
  have he' := sum_le_sum (s:=Z) (fun i hi => show ((F i).card:ℝ) ≤ (F z).card
    by exact_mod_cast (hmax i hi))
  rw [sum_const,nsmul_eq_mul] at he'
  apply le_of_mul_le_mul_right _ (show 0 < (Z.card:ℝ) by exact_mod_cast card_pos.mpr nz)
  change _ ≤ W * (F z).card * (Z.card:ℝ)
  exact he.trans ((mul_le_mul_of_nonneg_left he' hw).trans_eq (by ring))

def rectangle (N p : ℕ) := distances N p 0 ×ˢ distances N p 1

lemma popular_pair {t : ℕ} (ht : 1 ≤ t) :
    ∃ d : ℕ × ℕ, ∃ P : Finset ℕ, P ⊆ slice t ∧
      ((rich t).card:ℝ) ≤ 256 * (log (48*t:ℕ))^4 * P.card ∧
      ∀ p ∈ P, d.1 ∈ distances (48*t) p 0 ∧ d.2 ∈ distances (48*t) p 1 := by
  let N := 48*t
  let Z := range N ×ˢ range N
  let L := log N
  have hn : 0 < N := by unfold N; omega
  have nz : Z.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hn,mem_range.mpr hn⟩⟩
  have sub (p : ℕ) (_ : p∈rich t) : rectangle N p ⊆ Z := by
    intro d hd
    obtain ⟨h₀,h₁⟩ := mem_product.mp hd
    have := distance_info h₀
    have := distance_info h₁
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have size (p : ℕ) (h : p∈rich t) :
      (Z.card:ℝ) ≤ (256*L^4)*(rectangle N p).card := by
    obtain ⟨h₀,h₁⟩ := (mem_filter.mp h).2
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
  obtain ⟨d,_,hd⟩ := popular (rich t) Z nz (rectangle N) sub (256*L^4) (by positivity) size
  refine ⟨d,_,(filter_subset _ _).trans (filter_subset _ _),hd,?_⟩
  intro p hp
  exact mem_product.mp (mem_filter.mp hp).2

def StrictFamily (t : ℕ) (P : Finset ℕ) :=
    P ⊆ slice t ∧
    (t:ℝ) ≤ 1024 * (log (48*t:ℕ))^5 * P.card ∧
    ∀ p ∈ P, ∀ s ∈ P, 262144 ≤ p+s ∧ Even (p+s) ∧ Pair (p+s) p ∧ Mid (p+s) p ∧
      ∀ e : ℕ, e ≤ 1 → Exact (p+s) e p

lemma strict_of_regular {C : ℝ} (hC : ∀ᶠ N : ℕ in atTop, Regular N C) :
    ∀ᶠ t : ℕ in atTop, ∃ P, StrictFamily t P := by
  filter_upwards [rich_lower hC,eventually_ge_atTop (8192:ℕ)] with t hs ht
  obtain ⟨d,P,hsub,hsize,hgood⟩ := popular_pair (show 1 ≤ t by omega)
  refine ⟨P,hsub,?_,?_⟩
  · have hlog : 0 ≤ log (48*t:ℕ) := log_nonneg (by exact_mod_cast (show 1 ≤ 48*t by omega))
    exact hs.trans (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsize (by norm_num : (0:ℝ) ≤ 4)) hlog) (by ring_nf; exact le_rfl))
  intro p hp s hs'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (hsub hp)
  obtain ⟨h₃,h₄⟩ := mem_filter.mp (hsub hs')
  have := mem_Ioc.mp h₁
  have := mem_Ioc.mp h₃
  have odd₁ := h₂.odd_of_ne_two (by omega)
  have odd₂ := h₄.odd_of_ne_two (by omega)
  refine ⟨by omega,odd₁.add_odd odd₂,⟨by omega,h₂,by simpa using h₄⟩,by unfold Mid; omega,?_⟩
  intro e he
  interval_cases e
  · exact cross_exact (hsub hp) (hsub hs') (by decide) (hgood p hp).1 (hgood s hs').1
  · exact cross_exact (hsub hp) (hsub hs') (by decide) (hgood p hp).2 (hgood s hs').2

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

theorem strict_families :
    ∀ᶠ t : ℕ in atTop, ∃ P, StrictFamily t P := by
  obtain ⟨C,hC⟩ := regular_from_mean (fun _ => one_le_goldbachBinarySingularSeries_of_even)
    (window_mean)
  exact strict_of_regular hC

end
end Barycenter.Diagonal

-- SumCenter
namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal Triple
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000
variable {i j p s n e₀ t N a v x : ℕ} {P E S : Finset ℕ} {H D : ℝ}

def rowWeight (N : ℕ) (E : Finset ℕ) (i : ℕ) : ℂ :=
  (if i∈E then 1 else 0) - (E.card:ℂ)/N

def coeff (N : ℕ) (E : Finset ℕ) (a : ℕ) := ∑ i∈E, e ((a:ℝ)/N*i)

lemma cancel_main (hn : 0 < N) (hs : E ⊆ Icc 1 N) (hp : 0 ≤ H)
    (hw : ∀ a : ℕ, 1 ≤ a → a < N → ‖coeff N E a‖ ≤ H) :
    ∀ a∈Icc 1 N, ‖expSum (rowWeight N E) (Icc 1 N) ((a:ℝ)/N)‖ ≤ H := by
  intro a ha
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  have heq : expSum (rowWeight N E) (Icc 1 N) ((a:ℝ)/N) =
      coeff N E a - (E.card:ℂ)/N*coeff N (Icc 1 N) a := by
    simp only [rowWeight,expSum,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
      ←sum_filter,←mul_sum,coeff]
    rw [show ((Icc 1 N).filter (·∈E))=E by
      ext i; simp only [mem_filter];exact ⟨And.right,fun hi => ⟨hs hi,hi⟩⟩]
  rw [heq]
  rcases hu.eq_or_lt with rfl|hx
  · have hn₁ : (a:ℝ) ≠ 0 := by positivity
    have hn₂ : (a:ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    simp [coeff,div_self hn₁,e_natCast,Nat.card_Icc,div_mul_cancel₀ _ hn₂,hp]
  have hf : coeff N (Icc 1 N) a = 0 := by
    refine Eq.trans ?_ (freq_zero hl hx)
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ring
  rw [hf,mul_zero,sub_zero]
  exact hw a hl hx

def buck (P E : Finset ℕ) := (P ×ˢ P).filter fun x => x.1+x.2∈E

lemma spectrum_lower (hS : P ⊆ Icc 1 N) (hh : ∀ p∈P,∀ s∈P,p+s∈Icc 1 N)
    (hn : 0 < N) (hs : E ⊆ Icc 1 N) (hp : 0 ≤ H)
    (hw : ∀ a : ℕ, 1 ≤ a → a < N → ‖coeff N E a‖ ≤ H) :
    (E.card:ℝ)/N*(P.card:ℝ)^2 ≤ (buck P E).card+H*(P.card:ℝ) := by
  have h := pair_spectrum hS hh hn _ (cancel_main hn hs hp hw)
  have heq : (∑ p∈P,∑ s∈P,rowWeight N E (p+s)) =
      (((((buck P E).card:ℝ)-(E.card:ℝ)/N*(P.card:ℝ)^2):ℝ):ℂ) := by
    rw [←show (∑ x∈P ×ˢ P,rowWeight N E (x.1+x.2)) =
        ∑ p∈P,∑ s∈P,rowWeight N E (p+s) by rw [sum_product]]
    simp only [rowWeight,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,
      mul_one,card_product,buck]
    push_cast
    ring
  rw [heq,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [(abs_le.mp h).1]
end
end Barycenter.RowSpectrum

-- SumCounts
namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal Triple
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000
variable {i j p s n e₀ t N a v x : ℕ} {P E S : Finset ℕ} {H D : ℝ}

def pos (t p : ℕ) := (p+1-16*t)/2
def val (t i : ℕ) := 16*t+2*i-1
def row (t k : ℕ) := 32*t+2*k-2
def positions (t : ℕ) (P : Finset ℕ) := P.image (pos t)

def wins (t k : ℕ) := (range (row t k)).filter fun p =>
  let n := row t k
  262144 ≤ n ∧ Even n ∧ Pair n p ∧ p ≠ n-p ∧ Mid n p ∧
  ∀ e : ℕ, e ≤ 1 → Exact n e p ∧ Exact n e (n-p)

lemma pos_info (_ht : 1 ≤ t) (hp : p∈slice t) :
    1 ≤ pos t p ∧ 2*pos t p ≤ t+1 ∧ val t (pos t p) = p := by
  obtain ⟨hi,hq⟩ := mem_filter.mp hp
  have := mem_Ioc.mp hi
  obtain ⟨l,hl⟩ := hq.odd_of_ne_two (by omega)
  unfold pos val
  omega

lemma pos_card (ht : 1 ≤ t) (h : StrictFamily t P) : (positions t P).card = P.card := by
  apply card_image_of_injOn
  intro i hi j hj heq
  have h₁ := (pos_info ht (h.1 hi)).2.2
  have h₂ := (pos_info ht (h.1 hj)).2.2
  rwa [heq,h₂,eq_comm] at h₁

lemma pos_range (ht : 1 ≤ t) (h : StrictFamily t P) (hi : i∈positions t P) :
    1 ≤ i ∧ 2*i ≤ t+1 ∧ val t i∈P := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨h₁,h₂,h₃⟩ := pos_info ht (h.1 hp)
  exact ⟨h₁,h₂,by rwa [h₃]⟩

lemma off_wins (ht : 1 ≤ t) (h : StrictFamily t P)
    (hi : i∈positions t P) (hj : j∈positions t P) (hne : i ≠ j) :
    val t i ∈ wins t (i+j) := by
  obtain ⟨h₁,_,hp⟩ := pos_range ht h hi
  obtain ⟨h₂,_,hs⟩ := pos_range ht h hj
  have hr : row t (i+j) = val t i + val t j := by unfold row val;omega
  obtain ⟨ha,hb,hc,hd,he⟩ := h.2.2 _ hp _ hs
  have hf := (h.2.2 _ hs _ hp).2.2.2.2
  rw [add_comm (val t j)] at hf
  unfold wins
  rw [hr]
  exact mem_filter.mpr ⟨mem_range.mpr hc.1,ha,hb,hc,by unfold val;omega,hd,fun e he₀ =>
    ⟨he e he₀,by simpa using hf e he₀⟩⟩

lemma buck_wins (ht : 1 ≤ t) (h : StrictFamily t P) (E : Finset ℕ) :
    (buck (positions t P) E).card ≤ P.card + ∑ k∈E,(wins t k).card := by
  let A := (positions t P).image fun i => (i,i)
  let B := fun k => (wins t k).image fun p => (pos t p,k-pos t p)
  have hs : buck (positions t P) E ⊆ A ∪ E.biUnion B := by
    rintro ⟨i,j⟩ hij
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp h₁
    by_cases he : i=j
    · subst j; exact mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)
    have hp := (pos_range ht h hi).1
    have hv : pos t (val t i)=i := by unfold pos val;omega
    exact mem_union_right _ (mem_biUnion.mpr ⟨i+j,h₂,mem_image.mpr
      ⟨val t i,off_wins ht h hi hj he,by simp [hv]⟩⟩)
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans_eq (pos_card ht h)
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
end
end Barycenter.RowSpectrum

namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal Triple
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000
variable {i j p s n e₀ t N a v x : ℕ} {P E S : Finset ℕ} {H D : ℝ}

def factor (t : ℕ) := 1024*(log (48*t:ℕ))^5
def mass (t : ℕ) (E : Finset ℕ) : ℝ := ∑ k∈E,((wins t k).card:ℝ)

theorem raw (ht : 1 ≤ t) (h : StrictFamily t P) (hs : E ⊆ Icc 1 (t+1))
    (hp : 0 ≤ H) (hw : ∀ a : ℕ, 1 ≤ a → a < t+1 → ‖coeff (t+1) E a‖ ≤ H) :
    (E.card:ℝ)/(t+1)*(P.card:ℝ)^2 ≤ mass t E + (H+1)*(P.card:ℝ) := by
  have h₀ := spectrum_lower (P:=positions t P) (N:=t+1)
    (fun i hi => mem_Icc.mpr (by have := pos_range ht h hi;omega))
    (fun i hi j hj => mem_Icc.mpr (by have := pos_range ht h hi;have := pos_range ht h hj;omega))
    (by omega) hs hp hw
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr (buck_wins ht h E)
  rw [pos_card ht h,Nat.cast_add,Nat.cast_one] at h₀
  rw [Nat.cast_add,Nat.cast_sum] at h₁
  unfold mass
  linarith only [h₁,h₀]

lemma saving {F T C B K : ℝ} (ht : 1 ≤ T) (hf : 0 < F) (hc : 0 ≤ C)
    (he : 0 ≤ B) (hk : T ≤ F*C)
    (hh : 8*F*(H+1) ≤ B)
    (hb : B/(T+1)*C^2 ≤ K+(H+1)*C) :
    B*T ≤ 4*F^2*K := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hb
  have h₀ : (H+1)*(T+1) ≤ B*C/4 := by
    apply le_of_mul_le_mul_left _ hf
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ T+1 by positivity),
      mul_le_mul_of_nonneg_left hk he,mul_le_mul_of_nonneg_left ht he]
  have h₁ : 3*B*C^2 ≤ 4*K*(T+1) := by
    linarith only [hb,mul_le_mul_of_nonneg_right h₀ hc]
  have h₂ : 0 ≤ K := by
    by_contra! hh₀
    linarith only [h₁,mul_neg_of_neg_of_pos hh₀ (show 0 < T+1 by positivity),
      show 0 ≤ B*C^2 by positivity]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < T)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ T) hk 2) he,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg F),mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ F^2*K),
    show 0 ≤ F^2*K*T by positivity]

theorem spectrum_rows :
    ∀ᶠ t : ℕ in atTop, ∀ E ⊆ Icc 1 (t+1), ∀ H : ℝ, 0 ≤ H →
    (∀ a : ℕ, 1 ≤ a → a < t+1 → ‖coeff (t+1) E a‖ ≤ H) →
    8 * factor t * (H+1) ≤ E.card →
    (E.card:ℝ)*t ≤ 4*(factor t)^2*mass t E := by
  filter_upwards [strict_families,eventually_ge_atTop 1] with t h ht E he H hp hw hh
  obtain ⟨P,hP⟩ := h
  have hl : 0 < log (48*t:ℕ) :=
    log_pos (by exact_mod_cast (show 1 < 48*t by omega))
  exact saving (by exact_mod_cast ht) (by unfold factor; positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hP.2.1 hh (raw ht hP he hp hw)

theorem sparse_bias :
    ∀ᶠ t : ℕ in atTop, ∀ E ⊆ Icc 1 (t+1),
    4*(factor t)^2*mass t E < (E.card:ℝ)*t →
    ∃ a : ℕ, 1 ≤ a ∧ a < t+1 ∧ (E.card:ℝ) < 8*factor t*(‖coeff (t+1) E a‖+1) := by
  filter_upwards [spectrum_rows,eventually_ge_atTop 1] with t h ht E he hE
  obtain ⟨a,ha,hmax⟩ := exists_max_image (Icc 1 t) (fun a => ‖coeff (t+1) E a‖)
    ⟨1,mem_Icc.mpr ⟨le_rfl,ht⟩⟩
  have hh := mem_Icc.mp ha
  refine ⟨a,hh.1,by omega,?_⟩
  exact lt_of_not_ge fun hb => hE.not_ge
    (h E he _ (norm_nonneg _) (fun i hi hi' => hmax i (mem_Icc.mpr ⟨hi,by omega⟩)) hb)
end
end Barycenter.RowSpectrum
#print axioms Barycenter.RowSpectrum.pair_spectrum
#print axioms Barycenter.RowSpectrum.spectrum_lower
#print axioms Barycenter.RowSpectrum.buck_wins
#print axioms Barycenter.RowSpectrum.raw
#print axioms Barycenter.RowSpectrum.spectrum_rows
#print axioms Barycenter.RowSpectrum.sparse_bias
#print axioms Barycenter.Diagonal.strict_families
