-- True parent and child primes at exact zero error in every sufficiently long progression window.
-- Partial result. Compile RowSpectrum and PrimeParents first.
import RowSpectrum
import PrimeParents

-- ShortRare
namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

private theorem scaled_regular (A : ℕ) {s : ℕ → ℝ}
    (pos : ∀ m : ℕ, Even m → 2 ≤ m → 1 ≤ s m)
    (mean : meanError s =O[atTop] (fun N : ℕ => (N:ℝ)^2/(log N)^A)) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ((scarce N).card:ℝ)*(log N)^A ≤ C * N := by
  obtain ⟨D,_,hD⟩ := mean.exists_pos
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hslow : ∀ᶠ N : ℕ in atTop, (48)*(log N)^2 ≤ Real.sqrt N := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    have ht := ((tendsto_const_nhds (x:=48)).mul ho).eventually
      (gt_mem_nhds (by simp : (48:ℝ)*0<1))
    filter_upwards [hcast.eventually ht,eventually_ge_atTop (1:ℕ)] with N h hN
    change 48*((Real.log N)^(2:ℝ)/(N:ℝ)^(1/2:ℝ))<1 at h
    rw [Real.rpow_two,← Real.sqrt_eq_rpow,← mul_div_assoc,
      div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hN))] at h
    exact h.le
  refine ⟨4*D,?_⟩
  filter_upwards [hD,hslow,eventually_ge_atTop (2:ℕ)] with N hd hs hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1<N by omega))

  have hpw : 6*Real.sqrt N * (log N)^2 ≤ (N:ℝ)/8 := by
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    rw [← sq,Real.sq_sqrt hn.le] at h
    linarith
  have h := scarce_estimate hN pos hpw
  rw [Real.norm_of_nonneg (by unfold meanError; positivity),Real.norm_of_nonneg (by positivity)] at hd
  have h' := h.trans hd
  rw [← mul_div_assoc D,le_div_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_right _ hn
  linarith

lemma rare_loss (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, 2*((scarce (48*t)).card:ℝ)*(log t)^a ≤ t := by
  obtain ⟨C,hC⟩ := scaled_regular (a+1) (fun _ => one_le_goldbachBinarySingularSeries_of_even)
    (Window.goldbachBinaryWeighted_mean_isBigO (a+1))
  have h48 : Tendsto (fun t : ℕ => 48*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 48*t by omega) tendsto_id
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (96*C)
  filter_upwards [h48.eventually hC,hL,eventually_ge_atTop (2:ℕ)] with t hc hl ht
  change 96*C < log t at hl
  change ((scarce (48*t)).card:ℝ)*(log (48*t:ℕ))^(a+1) ≤ C * ((48*t:ℕ):ℝ) at hc
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  have he : log t ≤ log (48*t:ℕ) :=
    log_le_log (by positivity) (by exact_mod_cast (show t ≤ 48*t by omega))
  have hs := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he (a+1))
    (Nat.cast_nonneg _)).trans hc
  rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at hs
  apply le_of_mul_le_mul_right _ hp
  linarith only [hs,mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg t)]
end
end Barycenter.RowSpectrum

-- ShortFull
namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}

open RowsPrime (line sw_power line_sum)
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect

lemma long_count (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h q r : ℕ, t ≤ u → u+h ≤ 20*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ q → (q:ℝ) ≤ (log t)^b → r.Coprime q →
      (t:ℝ) ≤ ((line u h q r).card:ℝ)*(log t)^(b*2+2) := by
  obtain ⟨C,hC,H⟩ := sw_power (b*2+1) b
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large_eventually,hg.eventually (eventually_ge_atTop (80*C)),
    eventually_ge_atTop 20] with t hl hc ht u h q r hu hu' hh hq hq' hr
  change 80*C ≤ log t at hc
  have hp : 4 ≤ log t := by linarith only [hl.h₁]
  have hp' : 0 < log t := by linarith
  have err (y : ℕ) (hy : t ≤ y) (hy' : y ≤ 20*t) :
      |thetaAP y q r - (y:ℝ)/q.totient| *(log t)^(b*2) ≤ (t:ℝ)/4 := by
    have hy₀ : (2:ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
    have he := log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast hy : (t:ℝ) ≤ y)
    have hs := H y hy₀ q r hq (hq'.trans (pow_le_pow_left₀ hp'.le he _)) hr
    apply le_of_mul_le_mul_right _ hp'
    rw [mul_assoc,←pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le he _) (abs_nonneg _)) (hs.trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left (by exact_mod_cast hy' : (y:ℝ) ≤ 20*t) hC.le]
  have hx : (t:ℝ) ≤ (h:ℝ)/q.totient*(log t)^(b*2) := by
    apply hh.trans
    have hf : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [pow_mul,sq,div_mul_eq_mul_div,le_div_iff₀ hf,mul_assoc]
    have he : (q.totient:ℝ) ≤ (log t)^b := le_trans (by exact_mod_cast Nat.totient_le q) hq'
    gcongr
  have he : ∑ i∈line u h q r, log i ≤ ((line u h q r).card:ℝ)*(2*log t) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    have hi' := mem_Ioc.mp (mem_filter.mp hi).1
    have hh' : (i:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast (show i ≤ t^2 by nlinarith)
    have hh₁ := log_le_log (by exact_mod_cast (show 0 < i by omega) : 0 < (i:ℝ)) hh'
    rwa [Real.log_pow,Nat.cast_ofNat] at hh₁
  have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hp'.le _)).trans
    (err u hu (by omega))
  have h₂ := (mul_le_mul_of_nonneg_right (neg_le_abs _) (pow_nonneg hp'.le _)).trans
    (err (u+h) (by omega) hu')
  rw [line_sum,Nat.cast_add,add_div] at h₂
  rw [show b*2+2=b*2+1+1 by omega,pow_succ,pow_succ]
  linarith only [h₁,h₂,hx,mul_le_mul_of_nonneg_right he (pow_nonneg hp'.le (b*2)),
    mul_le_mul_of_nonneg_left hp (by positivity :
      0 ≤ ((line u h q r).card:ℝ)*(log t)^(b*2)*log t)]


lemma lost_card (ht : 1 ≤ t) :
    ((slice t) \ (rich t)).card ≤ (scarce (48*t)).card := by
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



lemma popular_subset {t : ℕ} (ht : 1 ≤ t) (Q : Finset ℕ) (hq : Q ⊆ rich t) :
    ∃ d : ℕ × ℕ, ∃ P : Finset ℕ, P ⊆ Q ∧
      (Q.card:ℝ) ≤ 256 * (log (48*t:ℕ))^4 * P.card ∧
      ∀ p ∈ P, d.1 ∈ distances (48*t) p 0 ∧ d.2 ∈ distances (48*t) p 1 := by
  let N := 48*t
  let Z := range N ×ˢ range N
  let L := log N
  have hn : 0 < N := by unfold N; omega
  have nz : Z.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hn,mem_range.mpr hn⟩⟩
  have sub (p : ℕ) (_ : p∈Q) : rectangle N p ⊆ Z := by
    intro d hd
    obtain ⟨h₀,h₁⟩ := mem_product.mp hd
    have := distance_info h₀
    have := distance_info h₁
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have size (p : ℕ) (h : p∈Q) :
      (Z.card:ℝ) ≤ (256*L^4)*(rectangle N p).card := by
    obtain ⟨h₀,h₁⟩ := (mem_filter.mp (hq h)).2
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
  obtain ⟨d,_,hd⟩ := popular Q Z nz (rectangle N) sub (256*L^4) (by positivity) size
  refine ⟨d,_,filter_subset _ _,hd,?_⟩
  intro p hp
  exact mem_product.mp (mem_filter.mp hp).2



end
end Barycenter.RowSpectrum
namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}


open RowsPrime (line)
def Full (p s : ℕ) : Prop :=
  262144 ≤ p+s ∧ Even (p+s) ∧ Pair (p+s) p ∧ Mid (p+s) p ∧
    ∀ e : ℕ, e ≤ 1 → Exact (p+s) e p

lemma within (ht : 8192 ≤ t) (hP : P ⊆ slice t) :
    ∃ Q ⊆ P, (P.card:ℝ) ≤ (scarce (48*t)).card+256*(log (48*t:ℕ))^4*(Q.card:ℝ) ∧
      ∀ p∈Q,∀ s∈Q,Full p s := by
  obtain ⟨d,Q,hsub,hsize,hgood⟩ := popular_subset (t:=t) (by omega)
    (P ∩ rich t) inter_subset_right
  have hs₀ := hsub.trans inter_subset_left
  have hs₁ := hs₀.trans hP
  refine ⟨Q,hs₀,?_,?_⟩
  · have hc : (P \ rich t).card ≤ (scarce (48*t)).card :=
      (card_le_card (sdiff_subset_sdiff hP (Subset.refl _))).trans (lost_card (by omega))
    have hc₁ : (P.card:ℝ) ≤ ((scarce (48*t)).card:ℝ)+(P ∩ rich t).card := by
      exact_mod_cast (show P.card ≤ (scarce (48*t)).card+(P ∩ rich t).card by
        have h := card_sdiff_add_card_inter P (rich t)
        omega)
    linarith only [hc₁,hsize]
  intro p hp s hs'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (hs₁ hp)
  obtain ⟨h₃,h₄⟩ := mem_filter.mp (hs₁ hs')
  have := mem_Ioc.mp h₁
  have := mem_Ioc.mp h₃
  have odd₁ := h₂.odd_of_ne_two (by omega)
  have odd₂ := h₄.odd_of_ne_two (by omega)
  refine ⟨by omega,odd₁.add_odd odd₂,⟨by omega,h₂,by simpa using h₄⟩,by unfold Mid; omega,?_⟩
  intro e he
  interval_cases e
  · exact cross_exact (hs₁ hp) (hs₁ hs') (by decide) (hgood p hp).1 (hgood s hs').1
  · exact cross_exact (hs₁ hp) (hs₁ hs') (by decide) (hgood p hp).2 (hgood s hs').2


theorem short_families (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
      ∃ Q ⊆ line u h d r, (t:ℝ) ≤ 8192*(log t)^(2*b+6)*(Q.card:ℝ) ∧
        ∀ p∈Q,∀ s∈Q,Full p s := by
  filter_upwards [long_count b,rare_loss (b*2+2),eventually_ge_atTop (8192:ℕ)]
    with t hl hr ht u h d r hu hu' hh hd hd' hc
  have hs : line u h d r ⊆ slice t := by
    intro i hi
    obtain ⟨hi₁,hp,_⟩ := mem_filter.mp hi
    have := mem_Ioc.mp hi₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩
  have hm := hl u h d r (by omega) (by omega) hh hd hd' hc
  obtain ⟨Q,hq,he,hf⟩ := within ht hs
  refine ⟨Q,hq,?_,hf⟩
  have ht' : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  have hu₀ : log (48*t:ℕ) ≤ 2*log t := by
    have h := log_le_log (by positivity : 0 < ((48*t:ℕ):ℝ))
      (by exact_mod_cast (show 48*t ≤ t^2 by nlinarith) : ((48*t:ℕ):ℝ) ≤ (t:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  have hx := pow_le_pow_left₀ (log_natCast_nonneg _) hu₀ 4
  rw [show 2*b+6=(b*2+2)+4 by omega,pow_add]
  linarith only [hm,hr,mul_le_mul_of_nonneg_right he (pow_nonneg ht'.le (b*2+2)),
    mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (Q.card:ℝ)*(log t)^(b*2+2))]
end
end Barycenter.RowSpectrum

-- ShortLoad
namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}


def cells (u h : ℕ) := Ioc (2*u) (2*u+2*h)
def fiber (P : Finset ℕ) (n : ℕ) := P.offDiag.filter fun x => x.1+x.2=n
def labels (P : Finset ℕ) (n : ℕ) := (fiber P n).image Prod.fst
def loaded (P : Finset ℕ) (u h : ℕ) :=
  (cells u h).filter fun n => P.card^2 ≤ 8*h*(labels P n).card

lemma labels_card (P : Finset ℕ) (n : ℕ) : (labels P n).card = (fiber P n).card := by
  apply card_image_of_injOn
  rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
  have hi := (mem_filter.mp hij).2
  have hk := (mem_filter.mp hkl).2
  simp only at he hi hk
  exact Prod.ext he (show j=l by omega)

lemma label_info (hi : p∈labels P n) : p∈P ∧ n-p∈P ∧ p ≠ n-p ∧ p+(n-p)=n := by
  obtain ⟨⟨i,j⟩,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨hi,hij⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hi
  simp only at hij h₁ h₂ h₃
  change i∈P ∧ n-i∈P ∧ i ≠ n-i ∧ i+(n-i)=n
  rw [show n-i=j by omega]
  exact ⟨h₁,h₂,h₃,hij⟩

lemma loaded_card (hh : 0 < h) (hs : P ⊆ Ioc u (u+h)) (hc : 2 ≤ P.card) :
    P.card ≤ 4*(loaded P u h).card := by
  have hf : P.offDiag.card = ∑ i∈cells u h,(labels P i).card := by
    simp_rw [labels_card]
    unfold fiber
    apply card_eq_sum_card_fiberwise (f:=fun x : ℕ × ℕ => x.1+x.2)
    intro x hx
    have h₁ := mem_Ioc.mp (hs (mem_offDiag.mp hx).1)
    have h₂ := mem_Ioc.mp (hs (mem_offDiag.mp hx).2.1)
    exact mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩
  let R := fun n => P.card^2 ≤ 8*h*(labels P n).card
  have hu (n : ℕ) : 8*h*(labels P n).card ≤
      P.card^2+(if R n then 8*h*P.card else 0) := by
    split
    · have he : labels P n ⊆ P := fun _ hx => (label_info hx).1
      exact (Nat.mul_le_mul_left _ (card_le_card he)).trans (Nat.le_add_left _ _)
    next hx => exact (lt_of_not_ge hx).le.trans (Nat.le_add_right _ _)
  have hb := sum_le_sum (s:=cells u h) (fun n _ => hu n)
  rw [← mul_sum,←hf,sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hb
  have hg : (cells u h).card=2*h := by simp [cells]
  rw [hg,offDiag_card] at hb
  have he : P.card*P.card ≤ 2*(P.card*P.card-P.card) := by
    have := Nat.mul_le_mul_right P.card hc
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*h*P.card)
  unfold loaded
  change _ ≤ 2*h*P.card*(4*((cells u h).filter R).card)
  linarith only [hb,Nat.mul_le_mul_left (4*h) he]
end
end Barycenter.RowSpectrum

-- ShortConclusion
namespace Barycenter.RowSpectrum
open Finset Filter Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {i j p s n e₀ t N a v x d u h r b : ℕ} {P E S : Finset ℕ}


open RowsPrime (line)
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect

theorem interval_rows (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
      ∃ R ⊆ Ioc (2*u) (2*u+2*h),
        (t:ℝ) ≤ 32768*(log t)^(2*b+6)*(R.card:ℝ) ∧
        ∀ n∈R, 262144 ≤ n ∧ Even n ∧ n ≡ 2*r [MOD d] ∧
          ∃ J : Finset ℕ, (t:ℝ) ≤ 536870912*(log t)^(4*b+12)*(J.card:ℝ) ∧
          ∀ p∈J, p ∈ line u h d r ∧ n-p ∈ line u h d r ∧ p ≠ n-p ∧
            Pair n p ∧ Mid n p ∧ ∀ e : ℕ, e ≤ 1 → Exact n e p ∧ Exact n e (n-p) := by
  filter_upwards [short_families b,large_eventually,Twin.slow (2*b+6+1),eventually_ge_atTop 16]
    with t H hl hs ht u h d r hu hu' hh hd hd' hc
  obtain ⟨Q,hq,he,hf⟩ := H u h d r hu hu' hh hd hd' hc
  have hp : 0 < log t := by linarith only [hl.h₁]
  have hh' : 0 < h := by
    by_contra! h₀
    rw [show h=0 by omega,Nat.cast_zero,zero_mul] at hh
    exact (by positivity : 0 < (t:ℝ)).not_ge hh
  have hk : 2 ≤ Q.card := by
    rw [pow_succ] at hs
    have hh₀ : log t ≤ 8192*(Q.card:ℝ) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (log t)^(2*b+6))
      linarith only [hs,he]
    exact_mod_cast (show (2:ℝ) ≤ Q.card by linarith only [hl.h₁,hh₀])
  have hg := loaded_card hh' (show Q ⊆ Ioc u (u+h) from hq.trans (filter_subset ..)) hk
  refine ⟨loaded Q u h,filter_subset ..,?_,?_⟩
  · have h₀ : (Q.card:ℝ) ≤ 4*((loaded Q u h).card:ℝ) := by exact_mod_cast hg
    linarith only [he,mul_le_mul_of_nonneg_left h₀ (pow_nonneg hp.le (2*b+6))]
  intro n hn
  have hv := (mem_filter.mp hn).2
  have hx : (t:ℝ) ≤ 536870912*(log t)^(4*b+12)*((labels Q n).card:ℝ) := by
    have hj : (Q.card:ℝ)^2 ≤ 8*t*((labels Q n).card:ℝ) := by
      exact_mod_cast hv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show h ≤ t by omega)))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (t:ℝ))
    rw [show 4*b+12=(2*b+6)*2 by omega,pow_mul]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,
      mul_le_mul_of_nonneg_left hj (sq_nonneg ((log t)^(2*b+6)))]
  have h₁ (p : ℕ) (hp : p∈labels Q n) :
      Full p (n-p) ∧ Full (n-p) p ∧ p+(n-p)=n := by
    obtain ⟨hp₁,hp₂,_,h₀⟩ := label_info hp
    exact ⟨hf _ hp₁ _ hp₂,hf _ hp₂ _ hp₁,h₀⟩
  have hn₀ : 0 < (labels Q n).card := by
    by_contra! h₀
    rw [show (labels Q n).card=0 by omega,mul_zero] at hv
    nlinarith
  obtain ⟨p,hp₀⟩ := card_pos.mp hn₀
  obtain ⟨h₀,_,h₂⟩ := h₁ p hp₀
  unfold Full at h₀
  rw [h₂] at h₀
  refine ⟨h₀.1,h₀.2.1,?_,labels Q n,hx,?_⟩
  · obtain ⟨hp₁,hp₂,_,_⟩ := label_info hp₀
    have hm := ((mem_filter.mp (hq hp₁)).2.2).add ((mem_filter.mp (hq hp₂)).2.2)
    rwa [h₂,← two_mul] at hm
  intro i hi
  obtain ⟨hi₁,hi₂,hi₃,_⟩ := label_info hi
  obtain ⟨hi₄,hi₅,h₀'⟩ := h₁ i hi
  unfold Full at hi₄ hi₅
  rw [h₀'] at hi₄
  rw [add_comm (n-i),h₀'] at hi₅
  exact ⟨hq hi₁,hq hi₂,hi₃,hi₄.2.2.1,hi₄.2.2.2.1,fun e he₀ =>
    ⟨hi₄.2.2.2.2 _ he₀,hi₅.2.2.2.2 _ he₀⟩⟩
end
end Barycenter.RowSpectrum
#print axioms Barycenter.RowSpectrum.rare_loss
#print axioms Barycenter.RowSpectrum.long_count
#print axioms Barycenter.RowSpectrum.lost_card
#print axioms Barycenter.RowSpectrum.popular_subset
#print axioms Barycenter.RowSpectrum.within
#print axioms Barycenter.RowSpectrum.short_families
#print axioms Barycenter.RowSpectrum.loaded_card
#print axioms Barycenter.RowSpectrum.interval_rows
