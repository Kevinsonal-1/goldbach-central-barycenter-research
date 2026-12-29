-- Many common exact distances and independently selectable exact offsets on the surviving labels.
-- Partial result for L-goldbach-gn11-central-barycenter. See INTERVAL-OFFSETS.md.
-- Extends the shared-distance construction of IntervalLaunch.
import IntervalLaunch

-- distMain
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


open Diagonal (rectangle distance_card)

def offsets (t : ℕ) := range (48*t) ×ˢ range (48*t)
def group (t : ℕ) (P : Finset ℕ) (z : ℕ × ℕ) :=
  P.filter fun p => z∈rectangle (48*t) p
def weight (t : ℕ) : ℝ := 256*(log (48*t:ℕ))^4
def preferred (t : ℕ) (P : Finset ℕ) :=
  (offsets t).filter fun z => (P.card:ℝ) ≤ 2*weight t*((group t P z).card:ℝ)

lemma weights (t : ℕ) (hp : p∈rich t) :
    ((offsets t).card:ℝ) ≤ weight t*((rectangle (48*t) p).card:ℝ) := by
  obtain ⟨h₀,h₁⟩ := (mem_filter.mp hp).2
  let N := 48*t
  have h0 : (N:ℝ) ≤ 16*(distances N p 0).card*(log N)^2 := by
    rw [distance_card,show 4*p+2*0=4*p by omega]
    exact le_of_not_gt h₀
  have h1 : (N:ℝ) ≤ 16*(distances N p 1).card*(log N)^2 := by
    rw [distance_card,show 4*p+2*1=4*p+2 by omega]
    exact le_of_not_gt h₁
  unfold offsets rectangle weight
  simp only [card_product,card_range,Nat.cast_mul]
  simp only [N,Nat.cast_mul] at h0 h1
  refine (mul_le_mul h0 h1 (by positivity) (by positivity)).trans_eq ?_
  ring

lemma group_total (t : ℕ) (P : Finset ℕ) :
    ∑ z ∈ offsets t, ((group t P z).card:ℝ) =
      ∑ p ∈ P, ((rectangle (48*t) p).card:ℝ) := by
  have he (p : ℕ) (_ : p∈P) : (offsets t).filter (fun z => z∈rectangle (48*t) p) = rectangle (48*t) p := by
    apply filter_mem_eq_inter.trans
    apply inter_eq_right.mpr
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    have := distance_info h₁
    have := distance_info h₂
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  rw [sum_congr rfl (fun p hp => congrArg (fun A : Finset (ℕ × ℕ) => (A.card:ℝ))
    (he p hp).symm)]
  unfold group
  simp_rw [← sum_boole]
  rw [sum_comm]

lemma preferred_lower (hp : P ⊆ rich t) (hne : P.Nonempty) :
    ((offsets t).card:ℝ) ≤ 2*weight t*((preferred t P).card:ℝ) := by
  have hw : 0 ≤ weight t := by unfold weight;positivity
  have h₁ := sum_le_sum (s:=P) (fun p h => weights t (hp h))
  rw [sum_const,nsmul_eq_mul,←mul_sum,←group_total] at h₁
  let good (z : ℕ × ℕ) := (P.card:ℝ) ≤ 2*weight t*((group t P z).card:ℝ)
  have h₂ (z : ℕ × ℕ) :
      2*weight t*((group t P z).card:ℝ) ≤ (P.card:ℝ) +
      (if good z then 2*weight t*(P.card:ℝ) else 0) := by
    split
    · have hu : ((group t P z).card:ℝ) ≤ P.card :=
        Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      linarith only [Nat.cast_nonneg (α:=ℝ) P.card,
        mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*weight t by positivity)]
    next hz =>
      rw [add_zero]
      exact (lt_of_not_ge hz).le
  have h₃ := sum_le_sum (s:=offsets t) (fun z _ => h₂ z)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at h₃
  change 2*weight t * _ ≤ _ + ((preferred t P).card:ℝ) * _ at h₃
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card by exact_mod_cast card_pos.mpr hne)
  linarith only [h₁,h₃]

#print axioms preferred_lower
end
end Barycenter.IntervalLaunch
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


def lookup (z : ℕ × ℕ) (e : ℕ) := if e=0 then z.1 else z.2

lemma weight_limit (ht : 8192 ≤ t) :
    weight t ≤ 4096*(log t)^4 := by
  have hu : log (48*t:ℕ) ≤ 2*log t := by
    have h := log_le_log (by positivity : 0 < ((48*t:ℕ):ℝ))
      (by exact_mod_cast (show 48*t ≤ t^2 by nlinarith) : ((48*t:ℕ):ℝ) ≤ (t:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  unfold weight
  linarith only [pow_le_pow_left₀ (log_natCast_nonneg _) hu 4]

lemma profile_size (ht : 8192 ≤ t) (hp : P ⊆ rich t) (hne : P.Nonempty) :
    (t:ℝ)^2 ≤ 4*(log t)^4*((preferred t P).card:ℝ) := by
  have hh := preferred_lower hp hne
  rw [offsets,card_product,card_range,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (weight_limit ht)
    (Nat.cast_nonneg (α:=ℝ) (preferred t P).card),sq_nonneg (t:ℝ)]

lemma progression (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
      ∃ P : Finset ℕ, P ⊆ line u h d r ∧ P ⊆ rich t ∧
        (t:ℝ) ≤ 2*(log t)^(b*2+2)*(P.card:ℝ) := by
  filter_upwards [RowSpectrum.long_count b,RowSpectrum.rare_loss (b*2+2),
    eventually_ge_atTop (8192:ℕ)] with t hl hr ht u h d r hu hu' hh hd hd' hc
  let U := line u h d r
  have hs : U ⊆ slice t := by
    intro i hi
    obtain ⟨hi₁,hp,_⟩ := mem_filter.mp hi
    have := mem_Ioc.mp hi₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩
  have hm := hl u h d r (by omega) (by omega) hh hd hd' hc
  have ha : (U \ rich t).card ≤ (scarce (48*t)).card :=
    (card_le_card (sdiff_subset_sdiff hs (Subset.refl _))).trans (RowSpectrum.lost_card (by omega))
  have hc₁ : (U.card:ℝ) ≤ ((scarce (48*t)).card:ℝ)+(U ∩ rich t).card := by
    exact_mod_cast (show U.card ≤ (scarce (48*t)).card+(U ∩ rich t).card by
      have := card_sdiff_add_card_inter U (rich t)
      omega)
  refine ⟨U ∩ rich t,inter_subset_left,inter_subset_right,?_⟩
  linarith only [hm,hr,mul_le_mul_of_nonneg_right hc₁
    (pow_nonneg (log_natCast_nonneg t) (b*2+2))]

lemma preferred_source {z : ℕ × ℕ} (ht : 8192 ≤ t) (hl : 2 ≤ log t)
    (hq : P ⊆ line u h d r) (hp : P ⊆ rich t)
    (hm : (t:ℝ) ≤ 2*(log t)^(b*2+2)*(P.card:ℝ)) (hz : z∈preferred t P) :
    source t u h d r (lookup z) (group t P z) ∧
      (t:ℝ) ≤ 8192*(log t)^(2*(b+1)+6)*((group t P z).card:ℝ) := by
  constructor
  · intro p hp'
    obtain ⟨hp₀,hz'⟩ := mem_filter.mp hp'
    obtain ⟨hx,hy⟩ := mem_product.mp hz'
    refine ⟨hq hp₀,(mem_filter.mp (hp hp₀)).1,fun e he => ?_⟩
    interval_cases e
    · exact hx
    exact hy
  have he := (mem_filter.mp hz).2
  have hw := weight_limit ht
  let Z := ((group t P z).card:ℝ)
  have hn : 0 ≤ Z := Nat.cast_nonneg _
  have hu : (P.card:ℝ) ≤ 8192*(log t)^4*Z := by
    linarith only [he,mul_le_mul_of_nonneg_right hw hn]
  have hd : 2 ≤ (log t)^2 := by nlinarith only [hl]
  rw [show 2*(b+1)+6=(b*2+2)+4+2 by omega,pow_add,pow_add]
  change (t:ℝ) ≤ 8192*((log t)^(b*2+2)*(log t)^4*(log t)^2)*Z
  have he₀ := log_natCast_nonneg t
  linarith only [hm,mul_le_mul_of_nonneg_left hu (pow_nonneg he₀ (b*2+2)),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (log t)^(b*2+2)*(log t)^4*Z by positivity)]

#print axioms profile_size
#print axioms preferred_source
end
end Barycenter.IntervalLaunch
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


def regular (b : ℕ) := 2*(b+1)+6
def ample_rows (b t : ℕ) (Z : Finset ℕ) :=
  (t:ℝ) ≤ 65536*(log t)^(regular b)*(Z.card:ℝ)

theorem many_distances (b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
      ∃ Z ⊆ offsets t, (t:ℝ)^2 ≤ 4*(log t)^4*(Z.card:ℝ) ∧ ∀ z∈Z,
        ∃ R ⊆ Ioc (2*u) (2*u+2*h), ample_rows b t R ∧
          ∀ n∈R, assembly (b+1) v B C D t u h d r n (lookup z) := by
  filter_upwards [progression b,launch_from_seed (b+1) v B C D,
    eventually_ge_atTop (8192:ℕ),log_event 2] with t hs hl ht hg u h d r hu hu' hh hd hd' hc
  obtain ⟨P,hP,hq,hm⟩ := hs u h d r hu hu' hh hd hd' hc
  have hne : P.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at hm
    exact (by positivity : 0 < (t:ℝ)).not_ge hm
  refine ⟨preferred t P,filter_subset ..,profile_size ht hq hne,fun z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := preferred_source ht hg hP hq hm hz
  exact hl u h d r hu hu' (lookup z) (group t P z) h₁ h₂

#print axioms many_distances
end
end Barycenter.IntervalLaunch

-- distFlip
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


lemma flip_count {α β : Type} (A : Finset α) (U : Finset β) (P : α → β → Prop) :
    ∑ a ∈ A, ((U.filter (P a)).card:ℝ) =
      ∑ u ∈ U, ((A.filter fun a => P a u).card:ℝ) := by
  simp_rw [← sum_boole]
  rw [sum_comm]

lemma swap_dense {α β : Type} {A : Finset α} {U : Finset β} (P : α → β → Prop)
    {T K : ℝ} (hp : 0 ≤ K) (ha : A.Nonempty) (hu : (U.card:ℝ) ≤ 2*T)
    (hm : ∀ a∈A, T ≤ K*((U.filter (P a)).card:ℝ)) :
    ∃ R ⊆ U, T ≤ 2*K*(R.card:ℝ) ∧
      ∀ u∈R, (A.card:ℝ) ≤ 4*K*((A.filter fun a => P a u).card:ℝ) := by
  let V := fun u => A.filter fun a => P a u
  let test := fun u => (A.card:ℝ) ≤ 4*K*((V u).card:ℝ)
  let R := U.filter test
  have h₀ := sum_le_sum (s:=A) hm
  rw [sum_const,nsmul_eq_mul,← mul_sum,flip_count] at h₀
  have h₁ (u : β) :
      4*K*((V u).card:ℝ) ≤ (A.card:ℝ) + if test u then 4*K*(A.card:ℝ) else 0 := by
    split
    · have hv : ((V u).card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      linarith only [Nat.cast_nonneg (α:=ℝ) A.card,
        mul_le_mul_of_nonneg_left hv (show 0 ≤ 4*K by positivity)]
    next h => rw [add_zero]; exact (lt_of_not_ge h).le
  have h₂ := sum_le_sum (s:=U) (fun u _ => h₁ u)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at h₂
  change 4*K * _ ≤ _ + (R.card:ℝ) * _ at h₂
  refine ⟨R,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by exact_mod_cast card_pos.mpr ha)
  linarith only [h₀,h₂,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) A.card)]

def desired (t u h d r n : ℕ) (z : ℕ × ℕ) (p : ℕ) :=
  parent u h d r n p ∧ ∀ e≤1,
    first_step (8*t) n p e (lookup z e) ∧ first_step (8*t) n (n-p) e (lookup z e)


def cost_row (b t : ℕ) : ℝ := 65536*(log t)^(regular b)
def cost_label (b t : ℕ) : ℝ := 1073741824*(log t)^(4*(b+1)+12)

lemma nonempty_real {α : Type} {X : Finset α} {T K : ℝ}
    (ht : 0<T) (h : T ≤ K*(X.card:ℝ)) : X.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at h
  exact ht.not_ge h

lemma first_swap {Z : Finset (ℕ × ℕ)} (ht : 1 ≤ t) (hh : h ≤ t)
    (hz : (t:ℝ)^2 ≤ 4*(log t)^4*(Z.card:ℝ))
    (hall : ∀ z∈Z, ∃ R ⊆ Ioc (2*u) (2*u+2*h), ample_rows b t R ∧
      ∀ n∈R, assembly (b+1) v B C D t u h d r n (lookup z)) :
    ∃ R ⊆ Ioc (2*u) (2*u+2*h), (t:ℝ) ≤ 2*cost_row b t*(R.card:ℝ) ∧
    ∀ n∈R, ∃ W ⊆ Z, (t:ℝ)^2 ≤ 16*(log t)^4*cost_row b t*(W.card:ℝ) ∧
      ∀ z∈W, assembly (b+1) v B C D t u h d r n (lookup z) := by
  let U := Ioc (2*u) (2*u+2*h)
  let test := fun (z : ℕ × ℕ) (n : ℕ) => assembly (b+1) v B C D t u h d r n (lookup z)
  have hp : 0 ≤ cost_row b t := by unfold cost_row;positivity
  have hn := nonempty_real (by positivity : 0 < (t:ℝ)^2) hz
  have hu : (U.card:ℝ) ≤ 2*t := by
    exact_mod_cast (show U.card ≤ 2*t by simp [U];omega)
  have hc (z) (h₁ : z∈Z) : (t:ℝ) ≤ cost_row b t*((U.filter (test z)).card:ℝ) := by
    obtain ⟨S,hs,hm,hf⟩ := hall z h₁
    have hsub : S ⊆ U.filter (test z) := fun n h => mem_filter.mpr ⟨hs h,hf n h⟩
    exact LE.le.trans hm (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hp)
  obtain ⟨R,hR,hs,hf⟩ := swap_dense test hp hn hu hc
  refine ⟨R,hR,hs,fun n hn => ⟨Z.filter (fun z => test z n),filter_subset ..,?_,
    fun _ h => (mem_filter.mp h).2⟩⟩
  linarith only [hz,mul_le_mul_of_nonneg_left (hf n hn) (show 0 ≤ (log t)^4 by positivity)]

#print axioms swap_dense
#print axioms first_swap
end
end Barycenter.IntervalLaunch

-- distTranspose
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


def cost_dist (b t : ℕ) : ℝ := 64*(log t)^4*cost_row b t*cost_label b t

def valid_row (v B C D t d r n : ℕ) :=
  262144 ≤ n ∧ Even n ∧ n ≡ 2*r [MOD d] ∧ joint v B C D (8*t) n

lemma second_swap {W : Finset (ℕ × ℕ)} (ht : 1 ≤ t) (hh : h ≤ t)
    (hw : (t:ℝ)^2 ≤ 16*(log t)^4*cost_row b t*(W.card:ℝ))
    (hall : ∀ z∈W, assembly (b+1) v B C D t u h d r n (lookup z)) :
    valid_row v B C D t d r n ∧
    ∃ J ⊆ Ioc u (u+h), (t:ℝ) ≤ 2*cost_label b t*(J.card:ℝ) ∧
      ∀ p∈J, ∃ G ⊆ W, (t:ℝ)^2 ≤ cost_dist b t*(G.card:ℝ) ∧
        ∀ z∈G, desired t u h d r n z p := by
  let U := Ioc u (u+h)
  let test := desired t u h d r n
  have hp : 0 ≤ cost_label b t := by unfold cost_label;positivity
  have hn := nonempty_real (by positivity : 0 < (t:ℝ)^2) hw
  have hu : (U.card:ℝ) ≤ 2*t := by
    exact_mod_cast (show U.card ≤ 2*t by simp [U];omega)
  have hc (z) (h₁ : z∈W) : (t:ℝ) ≤ cost_label b t*((U.filter (test z)).card:ℝ) := by
    obtain ⟨_,_,_,_,S,hm,hf⟩ := hall z h₁
    have hsub : S ⊆ U.filter (test z) :=
      fun p h => mem_filter.mpr ⟨(mem_filter.mp (hf p h).1.1).1,hf p h⟩
    exact hm.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hp)
  obtain ⟨J,hJ,hs,hf⟩ := swap_dense test hp hn hu hc
  obtain ⟨z,hz⟩ := hn
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hall z hz
  refine ⟨⟨h₁,h₂,h₃,h₄⟩,J,hJ,hs,fun p hn => ⟨W.filter (fun z => test z p),filter_subset ..,?_,
    fun _ h => (mem_filter.mp h).2⟩⟩
  unfold cost_dist
  have hr : 0 ≤ cost_row b t := by unfold cost_row;positivity
  linarith only [hw,mul_le_mul_of_nonneg_left (hf p hn)
    (show 0 ≤ (log t)^4*cost_row b t by positivity)]

lemma coordinate {G : Finset (ℕ × ℕ)} (hg : G ⊆ offsets t) (he : e ≤ 1) :
    G.card ≤ (48*t)*(G.image (fun z => lookup z e)).card := by
  let X := G.image (fun z => lookup z e)
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · have hs : G ⊆ X ×ˢ range (48*t) := by
      intro z hz
      exact mem_product.mpr ⟨mem_image.mpr ⟨z,hz,rfl⟩,(mem_product.mp (hg hz)).2⟩
    have h := card_le_card hs
    rw [card_product,card_range,mul_comm] at h
    exact h
  have hs : G ⊆ range (48*t) ×ˢ X := by
    intro z hz
    exact mem_product.mpr ⟨(mem_product.mp (hg hz)).1,mem_image.mpr ⟨z,hz,rfl⟩⟩
  have h := card_le_card hs
  rw [card_product,card_range] at h
  exact h

def rich_parent (b t u h d r n p : ℕ) :=
  parent u h d r n p ∧ ∀ e≤1, ∃ X : Finset ℕ,
    (t:ℝ) ≤ 48*cost_dist b t*(X.card:ℝ) ∧
    ∀ x∈X, first_step (8*t) n p e x ∧ first_step (8*t) n (n-p) e x

lemma independent {G : Finset (ℕ × ℕ)} (ht : 1 ≤ t)
    (hg : G ⊆ offsets t) (hm : (t:ℝ)^2 ≤ cost_dist b t*(G.card:ℝ))
    (ha : ∀ z∈G, desired t u h d r n z p) : rich_parent b t u h d r n p := by
  obtain ⟨z,hz⟩ := nonempty_real (by positivity : 0 < (t:ℝ)^2) hm
  refine ⟨(ha z hz).1,fun e he => ⟨G.image (fun z => lookup z e),?_,?_⟩⟩
  · have hc : (G.card:ℝ) ≤ 48*t*((G.image (fun z => lookup z e)).card:ℝ) := by
      exact_mod_cast coordinate hg he
    have hp : 0 ≤ cost_dist b t := by unfold cost_dist cost_row cost_label;positivity
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (t:ℝ))
    linarith only [hm,mul_le_mul_of_nonneg_left hc hp]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (ha y hy).2 e he

#print axioms second_swap
#print axioms coordinate
#print axioms independent
end
end Barycenter.IntervalLaunch

-- distFinal
namespace Barycenter.IntervalLaunch
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


theorem many_per_parent (b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
      ∃ R ⊆ Ioc (2*u) (2*u+2*h), (t:ℝ) ≤ 2*cost_row b t*(R.card:ℝ) ∧
        ∀ n∈R, valid_row v B C D t d r n ∧
          ∃ J ⊆ Ioc u (u+h), (t:ℝ) ≤ 2*cost_label b t*(J.card:ℝ) ∧
            ∀ p∈J, rich_parent b t u h d r n p := by
  filter_upwards [many_distances b v B C D,eventually_ge_atTop 1]
    with t hs ht u h d r hu hu' hh hd hd' hc
  obtain ⟨Z,hZ,hz,hall⟩ := hs u h d r hu hu' hh hd hd' hc
  have hht : h ≤ t := by omega
  obtain ⟨R,hR,hr,hF⟩ := first_swap ht hht hz hall
  refine ⟨R,hR,hr,fun n hn => ?_⟩
  obtain ⟨W,hW,hw,hW'⟩ := hF n hn
  obtain ⟨hv,J,hJ,hj,hJ'⟩ := second_swap ht hht hw hW'
  refine ⟨hv,J,hJ,hj,fun p hp => ?_⟩
  obtain ⟨G,hG,hg,hG'⟩ := hJ' p hp
  exact independent ht (hG.trans (hW.trans hZ)) hg hG'

lemma cost_formula (b t : ℕ) :
    48*cost_dist b t = 216172782113783808*(log t)^(6*b+28) := by
  unfold cost_dist cost_row cost_label regular
  rw [show 6*b+28=4+(2*(b+1)+6)+(4*(b+1)+12) by omega]
  rw [pow_add (log t) (4+(2*(b+1)+6)),pow_add (log t) 4]
  ring

#print axioms cost_formula
#print axioms many_per_parent
end
end Barycenter.IntervalLaunch
