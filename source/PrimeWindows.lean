-- Many rows, labels and exact four-prime witnesses with a variable upper bound for the parent gap.
-- Partial result. Compile PrimeNeighbors first.
import PrimeNeighbors

-- WideDegree
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ} {Q : Finset ℕ}

open RowsPrime (line)

def friends (t w : ℕ) (Q : Finset ℕ) (p : ℕ) := Q.filter fun s =>
  s ≠ p ∧ Nat.dist p s < w ∧ link t p s
def low (t w k : ℕ) (Q : Finset ℕ) := Q.filter fun p => (friends t w Q p).card < k

lemma low_block (ht : 1 ≤ t) (hw : 0 < w) (hq : Q ⊆ rich t) (i k : ℕ) :
    (((low t w k Q).filter (fun p => p/w=i)).card:ℝ) ≤ 2*(factor t)^2*k := by
  apply rect_degree ht (fun _ hx => hq (mem_filter.mp (mem_filter.mp hx).1).1)
  intro p hp
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  have hk := (mem_filter.mp hp).2
  have hs : ((low t w k Q).filter (fun p => p/w=i)).filter (link t p) ⊆
      insert p (friends t w Q p) := by
    intro s hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    obtain ⟨hs,h₀⟩ := mem_filter.mp hs
    by_cases hh : s=p
    · exact mem_insert.mpr (Or.inl hh)
    refine mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hs).1,hh,?_,hx⟩)
    have h₂ := Nat.mod_add_div p w
    have h₃ := Nat.mod_add_div s w
    rw [hi] at h₂
    rw [h₀] at h₃
    have := Nat.mod_lt p hw
    have := Nat.mod_lt s hw
    unfold Nat.dist
    omega
  exact_mod_cast (card_le_card hs).trans ((card_insert_le ..).trans hk)

lemma low_bound (ht : 1 ≤ t) (hw : 0 < w) (hw' : w ≤ t) (hq : Q ⊆ rich t) (k : ℕ) :
    ((low t w k Q).card:ℝ)*w ≤ 36*t*(factor t)^2*k := by
  have hf : (low t w k Q).card =
      ∑ i∈range (17*t/w+1),((low t w k Q).filter (fun p => p/w=i)).card := by
    apply card_eq_sum_card_fiberwise (f:=fun p : ℕ => p/w)
    intro x hx
    have hs := (mem_filter.mp (hq (mem_filter.mp hx).1)).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Ioc.mp (mem_filter.mp hs).1).2))
  have hu := sum_le_sum (s:=range (17*t/w+1)) (fun i _ => low_block ht hw hq i k)
  rw [sum_const,nsmul_eq_mul,card_range] at hu
  have hh : (((17*t/w+1:ℕ):ℝ))*w ≤ 18*t := by
    exact_mod_cast (show (17*t/w+1)*w ≤ 18*t by
      rw [Nat.succ_mul];have := Nat.div_mul_le_self (17*t) w;omega)
  rw [hf,Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg w)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (factor t)^2*(k:ℝ))]
end
end Barycenter.NearFour

-- WideAudience
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ} {Q : Finset ℕ}

open RowsPrime (line)

def arcs (t w : ℕ) (Q : Finset ℕ) := (Q ×ˢ Q).filter fun x => x.2 ∈ friends t w Q x.1
def audience (t w : ℕ) (Q : Finset ℕ) (n : ℕ) :=
  ((arcs t w Q).filter fun x => x.1+x.2=n).image Prod.fst

lemma audience_ok (hp : p∈audience t w Q n) :
    p∈Q ∧ n-p∈Q ∧ p≠n-p ∧ Nat.dist p (n-p)<w ∧ link t p (n-p) ∧ p+(n-p)=n := by
  obtain ⟨⟨i,j⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hij⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨hi,hj⟩ := mem_product.mp h₁
  obtain ⟨_,hn,hb,hl⟩ := mem_filter.mp h₂
  simp only at hij
  change i∈Q ∧ n-i∈Q ∧ i≠n-i ∧ Nat.dist i (n-i)<w ∧ link t i (n-i) ∧ i+(n-i)=n
  rw [show n-i=j by omega]
  exact ⟨hi,hj,Ne.symm hn,hb,hl,hij⟩

lemma audience_bound (hw : 0 < w) (Q : Finset ℕ) (t n : ℕ) :
    (audience t w Q n).card ≤ 3*w := by
  have hs : audience t w Q n ⊆ Icc (n/2-w) (n/2+w) := by
    intro i hi
    obtain ⟨_,_,_,h₁,_,h₂⟩ := audience_ok hi
    unfold Nat.dist at h₁
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Icc];omega

lemma arc_total (t w k : ℕ) (hs : Q ⊆ Ioc u (u+h)) :
    (Q \ low t w k Q).card*k ≤ ∑ n∈RowSpectrum.cells u h,(audience t w Q n).card := by
  have h₀ : ∑ n∈RowSpectrum.cells u h,(audience t w Q n).card = (arcs t w Q).card := by
    have he (n : ℕ) : (audience t w Q n).card =
        ((arcs t w Q).filter fun x => x.1+x.2=n).card := by
      apply card_image_of_injOn
      rintro ⟨i,j⟩ hij ⟨x,y⟩ hxy hh
      have hi := (mem_filter.mp hij).2
      have hx := (mem_filter.mp hxy).2
      simp only at hh hi hx
      exact Prod.ext hh (show j=y by omega)
    simp_rw [he]
    symm
    apply card_eq_sum_card_fiberwise (f:=fun x : ℕ × ℕ => x.1+x.2)
    intro x hx
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hx).1
    have h₁ := mem_Ioc.mp (hs hi)
    have h₂ := mem_Ioc.mp (hs hj)
    exact mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩
  have h₁ : (arcs t w Q).card =
      ∑ p∈Q,((arcs t w Q).filter fun x => x.1=p).card :=
    card_eq_sum_card_fiberwise (f:=Prod.fst) (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1)
  rw [h₀,h₁,←smul_eq_mul,←sum_const]
  refine le_trans (sum_le_sum (g:=fun p => ((arcs t w Q).filter fun x => x.1=p).card) ?_)
    (sum_le_sum_of_subset (sdiff_subset ..))
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  have hg : k ≤ (friends t w Q p).card := le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hp,hh⟩)
  refine hg.trans (card_le_card_of_injOn (fun s => (p,s)) ?_ ?_)
  · intro s hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,(mem_filter.mp hs).1⟩,hs⟩,rfl⟩
  exact fun _ _ _ _ h => congrArg Prod.snd h
end
end Barycenter.NearFour

-- WideScales
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ} {Q : Finset ℕ}

open RowsPrime (line)

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect

def stock (t u h d r : ℕ) := line u h d r ∩ rich t
lemma stock_size (b : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ,
    16*t ≤ u → u+h ≤ 17*t → (t:ℝ) ≤ h*(log t)^b →
    1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
    ∀ w k : ℕ, 0 < w → w ≤ t → (k:ℝ)*(log t)^(2*b+12) ≤ w →
    let A := stock t u h d r
    (t:ℝ) ≤ 2*((A \ low t w k A).card:ℝ)*(log t)^(2*b+2) := by
  filter_upwards [large_eventually,eventually_ge_atTop 48,RowSpectrum.rare_loss (2*b+2+1),
    RowSpectrum.long_count b] with t hl ht hr hf u h d r hu hu' hh hd hd' hc w k hw hw' hk A
  have hp : 0 < log t := by linarith only [hl.h₁]
  have hu₀ : line u h d r ⊆ slice t := by
    intro i hi
    obtain ⟨hi₁,hq,_⟩ := mem_filter.mp hi
    have := mem_Ioc.mp hi₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hq⟩
  have hm := hf u h d r (by omega) (by omega) hh hd hd' hc
  rw [show b*2+2=2*b+2 by omega] at hm
  have he : log (48*t:ℕ) ≤ 2*log t := by
    have h := log_le_log (by positivity : 0 < ((48*t:ℕ):ℝ))
      (by exact_mod_cast (show 48*t ≤ t^2 by nlinarith) : ((48*t:ℕ):ℝ) ≤ (t:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  have hf' : (factor t)^2 ≤ 4096^2*(log t)^8 := by
    unfold factor
    linarith only [pow_le_pow_left₀ (log_natCast_nonneg _) he 8]
  have hg : 4*36*(factor t)^2*k*(log t)^(2*b+2) ≤ w := by
    refine le_trans ?_ hk
    rw [show 2*b+12=(2*b+2)+8+2 by omega,pow_add (log t) (2*b+2+8) 2,
      pow_add (log t) (2*b+2) 8]
    have hh' : 4*36*4096^2 ≤ (log t)^2 := by
      linarith only [hl.h₁, sq_nonneg (log t-1)]
    linarith only [mul_le_mul_of_nonneg_right hf' (by positivity : 0 ≤ (k:ℝ)*(log t)^(2*b+2)),
      mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (k:ℝ)*(log t)^(2*b+2)*(log t)^8)]
  have hy := low_bound (by omega) hw hw' (show A ⊆ rich t from inter_subset_right) k
  have h₁ : 4*((low t w k A).card:ℝ)*(log t)^(2*b+2) ≤ t := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (w:ℝ))
    linarith only [mul_le_mul_of_nonneg_right hy (pow_nonneg hp.le (2*b+2)),
      mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg t)]
  have h₂ : 4*((scarce (48*t)).card:ℝ)*(log t)^(2*b+2) ≤ t := by
    rw [pow_succ _ (2*b+2)] at hr
    linarith only [hr,mul_le_mul_of_nonneg_left (show 2 ≤ log t by linarith only [hl.h₁])
      (by positivity : 0 ≤ ((scarce (48*t)).card:ℝ)*(log t)^(2*b+2))]
  have hs : (line u h d r).card ≤ (scarce (48*t)).card +
      ((low t w k A).card+(A \ low t w k A).card) := by
    have h₃ := (card_le_card (sdiff_subset_sdiff hu₀ (Subset.refl (rich t)))).trans
      (RowSpectrum.lost_card (by omega))
    have h₄ : (line u h d r \ rich t).card + A.card = (line u h d r).card :=
      card_sdiff_add_card_inter ..
    have := card_le_card_sdiff_add_card (s:=A) (t:=low t w k A)
    omega
  have hs' := (Nat.cast_le (α:=ℝ)).mpr hs
  rw [Nat.cast_add,Nat.cast_add] at hs'
  linarith only [h₁,h₂,hm,mul_le_mul_of_nonneg_right hs' (pow_nonneg hp.le (2*b+2))]
end
end Barycenter.NearFour
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ} {Q : Finset ℕ}

open RowsPrime (line)

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect

def fullrows (t u h w : ℕ) (Q : Finset ℕ) (H : ℝ) :=
  (RowSpectrum.cells u h).filter fun n => (w:ℝ) ≤ H*(audience t w Q n).card

lemma rows_size (hw : 0 < w) (hh : h ≤ t) (hs : Q ⊆ Ioc u (u+h))
    (hl : 20 ≤ log t) (hB : 0 < B) (k : ℕ)
    (hm : (t:ℝ)*w*log t ≤ 4*B*((Q \ low t w k Q).card:ℝ)*k) :
    (t:ℝ) ≤ B*((fullrows t u h w Q B).card:ℝ) := by
  let E := RowSpectrum.cells u h
  let C := fun n => (audience t w Q n).card
  let f := fun n => (w:ℝ) ≤ B*(C n:ℝ)
  have hc (n : ℕ) : B*(C n:ℝ) ≤ (w:ℝ) + if f n then B*(3*w) else 0 := by
    split
    · have hp : (C n:ℝ) ≤ 3*w := by exact_mod_cast audience_bound hw Q t n
      exact (mul_le_mul_of_nonneg_left hp hB.le).trans (le_add_of_nonneg_left (by positivity))
    next h => rw [add_zero];exact (lt_of_not_ge h).le
  have hg := sum_le_sum (s:=E) (fun n _ => hc n)
  rw [←mul_sum,sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hg
  have he : (E.card:ℝ) ≤ 2*t := by
    have : E.card=2*h := by simp [E,RowSpectrum.cells]
    exact_mod_cast (show E.card ≤ 2*t by omega)
  have hx : ((Q \ low t w k Q).card:ℝ)*k ≤ ∑ n∈E,(C n:ℝ) := by
    exact_mod_cast arc_total t w k hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (w:ℝ))
  change _ ≤ B*((E.filter f).card:ℝ)*w
  linarith only [hm,hg,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hx hB.le,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (t:ℝ)*w)]

lemma scale_choice (b : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ,
    16*t ≤ u → u+h ≤ 17*t → (t:ℝ) ≤ h*(log t)^b →
    1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
    ∀ w : ℕ, (log t)^(2*b+12) ≤ w → w ≤ t →
    let A := stock t u h d r
    (t:ℝ) ≤ (log t)^(4*b+15)*((fullrows t u h w A ((log t)^(4*b+15))).card:ℝ) := by
  filter_upwards [large_eventually,stock_size b] with t hl hs u h d r hu hu' hh hd hd' hc w hw hw' A
  have hp : 0 < log t := by linarith only [hl.h₁]
  let D := (log t)^(2*b+12)
  let k := ⌊(w:ℝ)/D⌋₊
  have hD : 0 < D := by unfold D;positivity
  have hw₀ : 0 < w := by exact_mod_cast hD.trans_le hw
  have hk : (k:ℝ)*D ≤ w := (le_div_iff₀ hD).mp (Nat.floor_le (by positivity))
  have hk' : (w:ℝ) ≤ 2*(k:ℝ)*D := by
    have h₀ : 1 ≤ k := Nat.le_floor ((one_le_div hD).mpr hw)
    have h₁ : (w:ℝ)/D < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have h₂ : (1:ℝ) ≤ k := by exact_mod_cast h₀
    rw [←div_le_iff₀ hD]
    linarith
  have hm := hs u h d r hu hu' hh hd hd' hc w k hw₀ hw' hk
  have hA : A ⊆ Ioc u (u+h) := fun _ hx => (mem_filter.mp (mem_inter.mp hx).1).1
  apply rows_size hw₀ (by omega) hA (by linarith only [hl.h₁]) (by positivity) k
  rw [show 4*b+15=(2*b+2)+(2*b+12)+1 by omega,pow_succ (log t) ((2*b+2)+(2*b+12)),
    pow_add (log t) (2*b+2)]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul hm hk' (Nat.cast_nonneg w) (by positivity)) hp.le
  unfold D at h₁
  linarith only [h₁]
end
end Barycenter.NearFour

-- WideEnd
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

variable {c k m w y : ℕ} {B : ℝ} {Q : Finset ℕ}

open RowsPrime (line)

def Realized (t u h d r w n p : ℕ) :=
  p∈line u h d r ∧ n-p∈line u h d r ∧ p≠n-p ∧ Nat.dist p (n-p)<w ∧
    Pair n p ∧ Mid n p ∧
    ∀ e : ℕ, e ≤ 1 → abundant n e p t ∧ abundant n e (n-p) t

lemma realize (ht : 8192 ≤ t) (hs : p∈audience t w (stock t u h d r) n) :
    262144 ≤ n ∧ Even n ∧ n ≡ 2*r [MOD d] ∧ Realized t u h d r w n p := by
  obtain ⟨hp,hq,h₀,h₁,h₂,h₃⟩ := audience_ok hs
  obtain ⟨hp₀,hp₁⟩ := mem_inter.mp hp
  obtain ⟨hq₀,hq₁⟩ := mem_inter.mp hq
  have hp₂ := (mem_filter.mp hp₁).1
  have hq₂ := (mem_filter.mp hq₁).1
  have h₄ := (mem_filter.mp hp₂).2
  have h₅ := (mem_filter.mp hq₂).2
  have h₆ := mem_Ioc.mp (mem_filter.mp hp₂).1
  have h₇ := mem_Ioc.mp (mem_filter.mp hq₂).1
  have hz : link t (n-p) p := by
    unfold link overlap
    rw [inter_comm]
    exact h₂
  have hv := (h₄.odd_of_ne_two (by omega)).add_odd (h₅.odd_of_ne_two (by omega))
  rw [h₃] at hv
  have hm := ((mem_filter.mp hp₀).2.2).add ((mem_filter.mp hq₀).2.2)
  rw [h₃,←two_mul] at hm
  refine ⟨by omega,hv,hm,hp₀,hq₀,h₀,h₁,⟨by omega,h₄,h₅⟩,by unfold Mid;omega,?_⟩
  intro e he
  have h₈ := child_count (by omega) hp₂ hq₂ h₂ he
  have h₉ := child_count (by omega) hq₂ hp₂ hz he
  rw [h₃] at h₈
  rw [add_comm (n-p),h₃] at h₉
  exact ⟨h₈,h₉⟩

theorem windows (b : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ,
    16*t ≤ u → u+h ≤ 17*t → (t:ℝ) ≤ h*(log t)^b →
    1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
    ∀ w : ℕ, (log t)^(2*b+12) ≤ w → w ≤ t →
    ∃ R ⊆ Ioc (2*u) (2*u+2*h), (t:ℝ) ≤ (log t)^(4*b+15)*(R.card:ℝ) ∧
      ∀ n∈R, 262144 ≤ n ∧ Even n ∧ n ≡ 2*r [MOD d] ∧
        ∃ J : Finset ℕ, (w:ℝ) ≤ (log t)^(4*b+15)*(J.card:ℝ) ∧
        ∀ p∈J, Realized t u h d r w n p := by
  filter_upwards [scale_choice b,eventually_ge_atTop 8192] with t H ht u h d r hu hu' hh hd hd' hc w hw hw'
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  have hw₀ : (0:ℝ) < w := (by positivity : 0 < (log t)^(2*b+12)).trans_le hw
  let Q := stock t u h d r
  refine ⟨fullrows t u h w Q ((log t)^(4*b+15)),filter_subset ..,
    H u h d r hu hu' hh hd hd' hc w hw hw',?_⟩
  intro n hn
  have hv : (w:ℝ) ≤ (log t)^(4*b+15)*((audience t w Q n).card:ℝ) := (mem_filter.mp hn).2
  have h₀ : (audience t w Q n).Nonempty := by
    by_contra! h₀
    rw [h₀,card_empty,Nat.cast_zero,mul_zero] at hv
    exact hw₀.not_ge hv
  obtain ⟨i,hi⟩ := h₀
  obtain ⟨ha,hb,he,_⟩ := realize ht hi
  exact ⟨ha,hb,he,audience t w Q n,hv,fun _ h => (realize ht h).2.2.2⟩
end
end Barycenter.NearFour
#print axioms Barycenter.NearFour.low_bound
#print axioms Barycenter.NearFour.audience_bound
#print axioms Barycenter.NearFour.arc_total
#print axioms Barycenter.NearFour.stock_size
#print axioms Barycenter.NearFour.rows_size
#print axioms Barycenter.NearFour.scale_choice
#print axioms Barycenter.NearFour.realize
#print axioms Barycenter.NearFour.windows
