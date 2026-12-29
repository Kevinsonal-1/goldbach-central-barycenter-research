-- Unconditional cancellation of the rough model off major arcs.
-- The remaining input concerns only actual prime pairs.
import MinorCorrelation

-- RShift
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

def stripe (W d c h : ℕ) := (Icc 1 W).filter fun n => d ∣ n ∧ c ∣ n+h

lemma joint_mod {n n₀ : ℕ} (hd : d ∣ n₀) (hc : c ∣ n₀+h) :
    d ∣ n ∧ c ∣ n+h ↔ n ≡ n₀ [MOD Nat.lcm d c] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
  have hs := Nat.modEq_zero_iff_dvd.mpr hd
  have ht := Nat.modEq_zero_iff_dvd.mpr hc
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr h₁).trans hs.symm,
      Nat.ModEq.add_right_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr h₂).trans ht.symm)⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨Nat.modEq_zero_iff_dvd.mp (h₁.trans hs),
    Nat.modEq_zero_iff_dvd.mp ((h₂.add_right h).trans ht)⟩

lemma residue_shift (n₀ : ℕ) (hm : 0 < m) :
    ∃ a < m, ∀ n : ℕ, n ≡ n₀ [MOD m] ↔ m ∣ n+a := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let a := (-(n₀:ZMod m)).val
  have he : m ∣ n₀+a := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,ZMod.natCast_zmod_val,add_neg_cancel]
  have hs := Nat.modEq_zero_iff_dvd.mpr he
  exact ⟨a,ZMod.val_lt _,fun n =>
    ⟨fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_right a).trans hs),
      fun h => Nat.ModEq.add_right_cancel' a ((Nat.modEq_zero_iff_dvd.mpr h).trans hs.symm)⟩⟩

lemma extra_wave {a W : ℕ} (ha : a < m) (α : ℝ) :
    ‖waves (W+a) m α‖ ≤ ‖waves W m α‖ + 1 := by
  have hm : 0 < m := by omega
  have h₁ : W/m ≤ (W+a)/m := Nat.div_le_div_right (by omega)
  have h₂ : (W+a)/m ≤ W/m + 1 := by
    have hh := Nat.lt_mul_div_succ W hm
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hm]
    rw [Nat.mul_succ] at hh
    rw [Nat.succ_mul,Nat.succ_mul,mul_comm (W/m)]
    omega
  by_cases ht : (W+a)/m = W/m
  · rw [waves,waves,ht]
    linarith
  have he : Icc 1 ((W+a)/m) = insert (W/m+1) (Icc 1 (W/m)) := by
    have he' : (W+a)/m = W/m+1 := by omega
    rw [he']
    generalize W/m = q
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [waves,waves,he,sum_insert (by simp),add_comm]
  exact (norm_add_le _ _).trans_eq (by rw [norm_e])

lemma progress_wave (W : ℕ) (hd : 0<d) (hc : 0<c) (h : ℕ) (α : ℝ) :
    ‖∑ n∈stripe W d c h,e (α*n)‖ ≤ ‖waves W (Nat.lcm d c) α‖ + 1 := by
  let m := Nat.lcm d c
  have hm : 0 < m := Nat.lcm_pos hd hc
  by_cases ht : (stripe W d c h).Nonempty
  · obtain ⟨n₀,hn⟩ := ht
    obtain ⟨hd',hc'⟩ := (mem_filter.mp hn).2
    obtain ⟨a,ha,hs⟩ := residue_shift n₀ hm
    have hi (n : ℕ) : d∣n ∧ c∣n+h ↔ m ∣ n+a := (joint_mod hd' hc').trans (hs n)
    have he : (∑ n∈stripe W d c h,e (α*n)) * e (α*a) = waves (W+a) m α := by
      rw [sum_mul,wave_eq _ _ hm]
      apply sum_bij' (fun n _ => n+a) (fun n _ => n-a)
      · intro n hv
        obtain ⟨hw,hv⟩ := mem_filter.mp hv
        have := mem_Icc.mp hw
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(hi n).mp hv⟩
      · intro n hv
        obtain ⟨hw,hv⟩ := mem_filter.mp hv
        have := mem_Icc.mp hw
        have ht' := Nat.le_of_dvd this.1 hv
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
          (hi _).mpr (by rwa [Nat.sub_add_cancel (by omega)])⟩
      · exact fun _ _ => Nat.add_sub_cancel _ _
      · intro n hv
        obtain ⟨hw,hv⟩ := mem_filter.mp hv
        exact Nat.sub_add_cancel (ha.le.trans (Nat.le_of_dvd (mem_Icc.mp hw).1 hv))
      intro n _
      rw [←e_add,Nat.cast_add,mul_add]
    have ht' := extra_wave (W:=W) ha α
    rwa [←he,norm_mul,norm_e,mul_one] at ht'
  rw [not_nonempty_iff_eq_empty.mp ht,sum_empty,norm_zero]
  positivity

#print axioms progress_wave
end
end Barycenter.Correlation


-- RCoef
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

def thin (z t : ℕ) := z.primesLE.powerset.filter fun T => T.card ≤ t
def wide (z t : ℕ) := z.primesLE.powerset.filter fun T => t < T.card

def charge (T : Finset ℕ) (n : ℕ) := if modP T ∣ n then (-1:ℂ)^T.card else 0

def screen (z t n : ℕ) := ∑ T ∈ thin z t, charge T n
def waste (z t n : ℕ) := ∑ T ∈ wide z t, charge T n

lemma ie_cut (z t n : ℕ) : rwgt z.primesLE n = screen z t n + waste z t n := by
  rw [ie (show pure z.primesLE from fun p hp => (Nat.mem_primesLE.mp hp).2)]
  simpa only [thin,wide,charge,screen,waste,not_le] using
    (sum_filter_add_sum_filter_not z.primesLE.powerset (fun T => T.card ≤ t)
      (fun T => charge T n)).symm

lemma gram_factor {p : ℕ} (hp : 2 ≤ p) :
    1 + 2*(1/(p:ℝ)) ≤ ((p:ℝ)/(p-1))^2 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hh : 0 < (p:ℝ) - 1 := by linarith
  field_simp
  nlinarith

lemma gram_mass (z : ℕ) :
    ∑ T∈z.primesLE.powerset, (2:ℝ)^T.card / (modP T:ℝ) ≤ (gain z)^2 := by
  have he : (∑ T∈z.primesLE.powerset, (2:ℝ)^T.card / (modP T:ℝ)) =
      ∏ l∈z.primesLE, (1+2*(1/(l:ℝ))) := by
    rw [prod_one_add]
    refine sum_congr rfl fun T _ => ?_
    simp only [modP,prod_mul_distrib,prod_const,prod_div_distrib,Nat.cast_prod]
    ring
  rw [he,gain,←prod_pow]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ hp => gram_factor (Nat.mem_primesLE.mp hp).2.two_le)

lemma screen_mass (z t : ℕ) :
    ∑ T∈thin z t, 1/(modP T:ℝ) ≤ (gain z)^2 := by
  have hs : thin z t ⊆ z.primesLE.powerset := filter_subset _ _
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity)).trans (gram_mass z))
  exact sum_le_sum fun _ _ => div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num))
    (by positivity)

lemma waste_mass (z t : ℕ) :
    ∑ T∈wide z t, 1/(modP T:ℝ) ≤ (gain z)^2/(2:ℝ)^t := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  have hs : wide z t ⊆ z.primesLE.powerset := filter_subset _ _
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity)).trans (gram_mass z))
  refine sum_le_sum fun T hT => ?_
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hT).2.le)
    (by positivity)

lemma charge_sum {T : Finset ℕ} (hp : pure T) (W : ℕ) :
    ∑ n∈Icc 1 W, ‖charge T n‖ ≤ W * (1/(modP T:ℝ)) := by
  have he : ((∑ n∈Icc 1 W, ‖charge T n‖:ℝ):ℂ) = waves W (modP T) 0 := by
    rw [wave_eq _ _ (mod_pos hp),sum_filter,Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold charge
    split <;> simp
  have hh := trivial_wave (mod_pos hp) W 0
  rw [←he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))] at hh
  rwa [←mul_div_assoc,mul_one]

lemma sieve_sum (W z : ℕ) (S : Finset (Finset ℕ)) (hs : S ⊆ z.primesLE.powerset)
    (hc : ∑ T∈S, 1/(modP T:ℝ) ≤ L) :
    ∑ n∈Icc 1 W, ‖∑ T∈S, charge T n‖ ≤ W * L := by
  refine (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun T ht => charge_sum (all_pure (hs ht)) W).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

lemma waste_sum (W z t : ℕ) :
    ∑ n∈Icc 1 W, ‖waste z t n‖ ≤ W * ((gain z)^2/(2:ℝ)^t) :=
  sieve_sum W z _ (filter_subset _ _) (waste_mass z t)

lemma screen_sum (W z t : ℕ) :
    ∑ n∈Icc 1 W, ‖screen z t n‖ ≤ W * (gain z)^2 :=
  sieve_sum W z _ (filter_subset _ _) (screen_mass z t)

#print axioms screen_sum
#print axioms waste_sum
end
end Barycenter.Correlation


-- RMulti
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}


def doubleSet (z t : ℕ) := thin z t ×ˢ thin z t

def combined (r : Finset ℕ × Finset ℕ) := modP (r.1 ∪ r.2)

lemma lump_pure {r : Finset ℕ × Finset ℕ} (hr : r∈doubleSet z t) :
    pure r.1 ∧ pure r.2 ∧ pure (r.1∪r.2) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr
  have hp := all_pure (mem_filter.mp h₁).1
  have hq := all_pure (mem_filter.mp h₂).1
  exact ⟨hp,hq,fun p hh => (mem_union.mp hh).elim (hp p) (hq p)⟩

lemma lump_lcm {r : Finset ℕ × Finset ℕ} (hr : r∈doubleSet z t) :
    combined r = Nat.lcm (modP r.1) (modP r.2) := by
  obtain ⟨h₁,h₂,h₃⟩ := lump_pure hr
  apply Nat.dvd_antisymm
  · apply (dividing h₃).mpr
    intro p hp
    rcases mem_union.mp hp with hs|hs
    · exact dvd_trans (dvd_prod_of_mem (fun x : ℕ => x) hs) (Nat.dvd_lcm_left _ _)
    exact dvd_trans (dvd_prod_of_mem (fun x : ℕ => x) hs) (Nat.dvd_lcm_right _ _)
  exact Nat.lcm_dvd ((dividing h₁).mpr (fun p hp =>
    dvd_prod_of_mem (fun x : ℕ => x) (mem_union_left _ hp)))
    ((dividing h₂).mpr (fun p hp =>
    dvd_prod_of_mem (fun x : ℕ => x) (mem_union_right _ hp)))

lemma lump_card {r : Finset ℕ × Finset ℕ} (hr : r∈doubleSet z t) :
    (r.1 ∪ r.2).card ≤ 2*t := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr
  rw [two_mul]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)

lemma lump_range (hz : 2 ≤ z) {r : Finset ℕ × Finset ℕ} (hr : r∈doubleSet z t) :
    combined r ∈ Icc 1 (z^(2*t)) := by
  refine mem_Icc.mpr ⟨mod_pos (lump_pure hr).2.2,?_⟩
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr
  have he : r.1 ∪ r.2 ⊆ z.primesLE :=
    union_subset (mem_powerset.mp (mem_filter.mp h₁).1) (mem_powerset.mp (mem_filter.mp h₂).1)
  unfold combined modP
  refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => (Nat.mem_primesLE.mp (he hp)).1)).trans ?_
  rw [prod_const]
  exact Nat.pow_le_pow_right (by omega) (lump_card hr)

lemma lump_preimage (z t d : ℕ) :
    ((doubleSet z t).filter fun r => combined r = d).card ≤ (2^t)^4 := by
  let S := (doubleSet z t).filter fun r => combined r = d
  by_cases ht : S.Nonempty
  · obtain ⟨r,hr⟩ := ht
    have hh (u : Finset ℕ × Finset ℕ) (hu : u∈S) : d.primeFactors = u.1∪u.2 := by
      obtain ⟨hs,he⟩ := mem_filter.mp hu
      rw [←he]
      exact factors (lump_pure hs).2.2
    have hc : d.primeFactors.card ≤ 2*t := by
      rw [hh r hr]
      exact lump_card (mem_filter.mp hr).1
    have hi : S ⊆ d.primeFactors.powerset ×ˢ d.primeFactors.powerset := by
      intro u hu
      rw [hh u hu]
      exact mem_product.mpr ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩
    refine (card_le_card hi).trans ?_
    rw [card_product,card_powerset,←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change S.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
  exact Nat.zero_le _

lemma lump_sum (hz : 2 ≤ z) (t : ℕ) (F : ℕ → ℝ) (hf : ∀ n, 0 ≤ F n) :
    ∑ r∈doubleSet z t,F (combined r) ≤ ((2:ℝ)^t)^4 * ∑ d∈Icc 1 (z^(2*t)), F d := by
  have he : ∑ r∈doubleSet z t,F (combined r) =
      ∑ d∈Icc 1 (z^(2*t)),∑ r∈doubleSet z t with combined r=d, F d := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_ite_eq,ite_eq_left (lump_range hz hr)]
  rw [he,mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lump_preimage z t d) (hf d)

#print axioms lump_sum
end
end Barycenter.Correlation


-- RHeavy
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}


def residual (z t h n : ℕ) :=
  rwgt z.primesLE n * rwgt z.primesLE (n+h) - screen z t n * screen z t (n+h)

def loss (W z t h : ℕ) :=
  ∑ n∈Icc 1 W, ‖residual z t h n‖

lemma residual_cost (z t n h : ℕ) :
    ‖residual z t h n‖ ≤ ‖waste z t n‖ + ‖screen z t n‖ * ‖waste z t (n+h)‖ := by
  have he : residual z t h n =
      waste z t n * rwgt z.primesLE (n+h) + screen z t n * waste z t (n+h) := by
    rw [residual,ie_cut z t n,ie_cut z t (n+h)]
    ring
  have ht : ‖rwgt z.primesLE (n+h)‖ ≤ 1 := by unfold rwgt; split <;> simp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add_left (mul_le_of_le_one_right (norm_nonneg _) ht) _

lemma waste_slice {n W : ℕ} (hn : n∈Icc 1 W) (X z t : ℕ) :
    ∑ h∈range X,‖waste z t (n+h)‖ ≤ ((W+X:ℕ):ℝ) * ((gain z)^2/2^t) := by
  have hi : Function.Injective (fun h => n+h) := fun _ _ he => Nat.add_left_cancel he
  have hs : (range X).image (fun h => n+h) ⊆ Icc 1 (W+X) := by
    intro y hy
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    have := mem_range.mp hh
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [← sum_image (f:=fun n => ‖waste z t n‖) hi.injOn]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans (waste_sum _ _ _)

lemma total_loss (X W z t : ℕ) :
    ∑ h∈range X, loss W z t h ≤
      X*(W*((gain z)^2/(2:ℝ)^t)) + W*(gain z)^2 * (((W+X:ℕ):ℝ)*((gain z)^2/2^t)) := by
  unfold loss
  rw [sum_comm]
  have hh (n : ℕ) (hn : n∈Icc 1 W) :
      (∑ h∈range X, ‖residual z t h n‖) ≤
        X*‖waste z t n‖ + ‖screen z t n‖ * (((W+X:ℕ):ℝ)*((gain z)^2/2^t)) := by
    refine (sum_le_sum (fun h _ => residual_cost z t n h)).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (waste_slice hn X z t) (norm_nonneg _)) _
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,←mul_sum,←sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (waste_sum _ _ _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (screen_sum _ _ _) (by positivity))

def debris (W z t X : ℕ) (K : ℝ) := (range X).filter fun h => K < loss W z t h

lemma debris_cost {W : ℕ} (h₀ : 0 < X) (hw : W ≤ 10*X)
    (hl : 1000000 ≤ L) (hg : gain z ≤ 2*L)
    (ht : L^(4*b+24) ≤ (2:ℝ)^t) :
    ((debris W z t X (X / L^(2*b+5))).card:ℝ) ≤ X / L^(2*b+1) := by
  have hp : 0 < L := by linarith
  have hv : 0 < (X:ℝ)/L^(2*b+5) := by positivity
  apply (mul_le_mul_iff_left₀ hv).mp
  have hi : ((debris W z t X (X/L^(2*b+5))).card:ℝ) * (X/L^(2*b+5)) ≤
      ∑ h∈range X,loss W z t h := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (fun h hh => (mem_filter.mp hh).2.le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg (fun _ _ => norm_nonneg _))
  refine (hi.trans (total_loss X W z t)).trans ?_
  have h₁ : (W:ℝ) ≤ L*X := by
    have hx : (W:ℝ) ≤ 10*X := by exact_mod_cast hw
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h₂ : ((W+X:ℕ):ℝ) ≤ L*X := by
    have hx : ((W+X:ℕ):ℝ) ≤ 11*X := by exact_mod_cast (show W+X ≤ 11*X by omega)
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h₃ : gain z ≤ L^2 := by nlinarith
  have h₄ := gain_pos z
  calc
    _ ≤ X*(L*X*((L^2)^2/L^(4*b+24))) + L*X*(L^2)^2 * (L*X*((L^2)^2/L^(4*b+24))) := by gcongr
    _ = (X:ℝ)^2*(L^5+L^10)/L^(4*b+24) := by ring
    _ ≤ (X:ℝ)^2*L^18/L^(4*b+24) := by
      have hu : L^5+L^10 ≤ L^18 := by
        have ha : 1 ≤ L := by linarith
        rw [show 18=10+8 by rfl,pow_add L 10 8]
        have hb : 2 ≤ L^8 := (by linarith : 2 ≤ L).trans (le_self_pow₀ ha (by decide))
        linarith only [pow_le_pow_right₀ ha (by decide : 5≤10),
          mul_le_mul_of_nonneg_left hb (show 0 ≤ L^10 by positivity)]
      gcongr
    _ = _ := by
      rw [pow_add L (4*b),pow_mul L 4,pow_add L (2*b) 1,pow_add L (2*b) 5,pow_mul L 2]
      field_simp
      ring

#print axioms debris_cost
end
end Barycenter.Correlation


-- RLight
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}


def lightPair (W z t h : ℕ) (α : ℝ) :=
  ∑ n∈Icc 1 W, screen z t n * screen z t (n+h) * e (α*n)

def stripeSum (W h : ℕ) (α : ℝ) (r : Finset ℕ × Finset ℕ) :=
  ((-1:ℂ)^r.1.card * (-1:ℂ)^r.2.card) *
    ∑ n∈stripe W (modP r.1) (modP r.2) h, e (α*n)

lemma double_charge (W h : ℕ) (α : ℝ) (r : Finset ℕ × Finset ℕ) :
    ∑ n∈Icc 1 W, charge r.1 n * charge r.2 (n+h) * e (α*n) = stripeSum W h α r := by
  rw [stripeSum,stripe,sum_filter,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold charge
  by_cases h₁ : modP r.1 ∣ n <;> by_cases h₂ : modP r.2 ∣ n+h <;> simp [h₁,h₂]

lemma light_expand (W z t h : ℕ) (α : ℝ) :
    lightPair W z t h α = ∑ r∈doubleSet z t, stripeSum W h α r := by
  rw [lightPair]
  simp_rw [← double_charge]
  rw [sum_comm (s:=doubleSet z t)]
  refine sum_congr rfl fun n _ => ?_
  rw [screen,screen,doubleSet,sum_product]
  simp only [sum_mul,mul_sum]
  exact sum_comm

lemma stripe_bound {r : Finset ℕ × Finset ℕ} (hr : r∈doubleSet z t) (W h : ℕ) (α : ℝ) :
    ‖stripeSum W h α r‖ ≤ ‖waves W (combined r) α‖ + 1 := by
  rw [stripeSum,norm_mul,norm_mul,norm_pow,norm_pow,norm_neg,norm_one,one_pow,one_pow,one_mul,one_mul,
    lump_lcm hr]
  exact progress_wave W (mod_pos (lump_pure hr).1) (mod_pos (lump_pure hr).2.1) h α

lemma light_bound (W t h : ℕ) (hz : 2 ≤ z) (α : ℝ) :
    ‖lightPair W z t h α‖ ≤
      ((2:ℝ)^t)^4 * ((∑ d∈Icc 1 (z^(2*t)), ‖waves W d α‖) + (z^(2*t):ℕ)) := by
  rw [light_expand]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun r hr => stripe_bound hr W h α).trans ?_)
  have ht := lump_sum hz t (fun d => ‖waves W d α‖+1) (fun _ => by positivity)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one] using ht

#print axioms light_bound
end
end Barycenter.Correlation


-- RTypeI
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {W M : ℕ} {P : ℝ}

lemma minor_phase (hx : 0<X) (hl : 0 < log X) (hu : ‖u‖=1) (hs : ¬Major X b u) :
    ∃ α : ℝ, u = e α ∧ α ∈ minorArcs ((log X)^b) ((X:ℝ)/(log X)^b) := by
  obtain ⟨α,rfl⟩ := wave_form hu
  let P := (log X)^b
  let Q := (X:ℝ)/P
  let v := ⌊α+1/Q⌋
  let β : ℝ := α-v
  have he : e α = e β := by
    rw [show α = β + v by dsimp [β];ring,e_add,e_intCast,mul_one]
  refine ⟨β,he,?_,?_⟩
  · change β ∈ Set.Icc (-(1/Q)) (1-1/Q)
    dsimp [β,v]
    constructor <;> linarith [Int.floor_le (α+1/Q),Int.lt_floor_add_one (α+1/Q)]
  intro hm
  simp only [majorArcs,majorArcDenoms,Set.mem_iUnion] at hm
  obtain ⟨q,hq,a,ha,hβ⟩ := hm
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast h₁
  apply hs
  refine ⟨a,q,h₁,mem_range.mp (mem_filter.mp ha).1,(Nat.le_floor_iff (by positivity)).mp h₂,β-(a:ℝ)/q,?_,?_⟩
  · rw [mem_majorArc_iff,Int.cast_natCast] at hβ
    have hQ : 0 < (X:ℝ)/(log X)^b := by positivity
    exact hβ.trans ((one_div_le_one_div_of_le hQ (le_mul_of_one_le_left hQ.le hq')).trans_eq
      (by rw [one_div,inv_div]))
  rw [he,show (a:ℝ)/q+(β-(a:ℝ)/q)=β by ring]

lemma sum_typeI (hx : 0<X) (hl : 1000000 ≤ log X)
    (hp : 1 ≤ P) (hq : 2*P ≤ X/P)
    (hm : (M:ℝ) ≤ X/P) (hw : W ≤ 10*X)
    (ha : α ∈ minorArcs P ((X:ℝ)/P)) :
    (∑ d∈Icc 1 M, ‖waves W d α‖) + (M:ℝ) ≤ (log X)^3 * (X/P) := by
  have hp' : 0 < P := by linarith
  obtain ⟨a,q,h₁,h₂,hcop,happ⟩ := mem_minorArcs_approx hp hq ha
  have hq₁ : 1 ≤ q := by exact_mod_cast (hp.trans h₁.le)
  have hq₂ : (0:ℝ) < q := by linarith
  have happ' : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 :=
    happ.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq₂) (by rw [sq]; gcongr))
  have hf : (∑ d∈Icc 1 M, ‖waves W d α‖) ≤
      36*(1+log (max M 1:ℕ))*(((M:ℝ)+q)*log (2*(q:ℝ)) + W/q) := by
    have ht := AnalyticNumberTheory.ExponentialSums.typeI_bilinear_exp_sum_bound
      hq₁ hcop happ' M (Nat.cast_nonneg (α:=ℝ) W)
    rw [Nat.floor_natCast] at ht
    simpa only [waves,e,Complex.ofReal_mul] using ht
  have hu : (X:ℝ)/P ≤ X := div_le_self (by positivity) hp
  have hW : (W:ℝ)/q ≤ 10*(X/P) := by
    rw [←mul_div_assoc]
    exact div_le_div₀ (by positivity) (by exact_mod_cast hw) hp' h₁.le
  have hM : 1 ≤ ((max M 1:ℕ):ℝ) := by exact_mod_cast le_max_right _ _
  have hm' : ((max M 1:ℕ):ℝ) ≤ X := by
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (hm.trans hu) (by linarith)
  have hmL : 1+log (max M 1:ℕ) ≤ 2*log X := by
    linarith [log_le_log (by linarith : 0 < ((max M 1:ℕ):ℝ)) hm']
  have hqL : log (2*(q:ℝ)) ≤ 2*log X := by
    rw [Real.log_mul (by norm_num) hq₂.ne']
    linarith [log_le_log hq₂ (h₂.trans hu),Real.log_two_lt_d9]
  have hh : (M:ℝ)+q ≤ 2*(X/P) := by linarith
  have hL : 0 ≤ log (2*(q:ℝ)) := log_nonneg (by linarith)
  have hL' : 0 ≤ log (max M 1:ℕ) := log_nonneg hM
  have h₃ : ((M:ℝ)+q)*log (2*(q:ℝ)) + W/q ≤ 14*log X*(X/P) := by
    have hr := mul_le_mul hh hqL hL (by positivity)
    linarith only [hr,hW,mul_le_mul_of_nonneg_right (by linarith : 1≤log X)
      (show 0 ≤ (X:ℝ)/P by positivity)]
  calc
    _ ≤ 36*(2*log X)*(14*log X*(X/P)) + X/P :=
      add_le_add (hf.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmL (by norm_num)) h₃
        (by positivity) (by positivity))) hm
    _ = (1008*(log X)^2+1)*(X/P) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he : 1 ≤ (log X)^2 := one_le_pow₀ (by linarith)
      linarith only [he,mul_le_mul_of_nonneg_right hl (sq_nonneg (log X))]

#print axioms minor_phase
#print axioms sum_typeI
end
end Barycenter.Correlation


-- RChoose
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}


def reach (b : ℕ) := 20*b+120

lemma locate (hl : 2 ≤ L) (hk : L^(4*b+25) ≤ (2:ℝ)^k) :
    ∃ t : ℕ, L^(4*b+24) ≤ (2:ℝ)^t ∧ (2:ℝ)^t ≤ L^(4*b+25) := by
  have h₁ : 1 ≤ L := by linarith
  have hs : ∃ t : ℕ, L^(4*b+24) ≤ (2:ℝ)^t :=
    ⟨k,(pow_le_pow_right₀ h₁ (by omega)).trans hk⟩
  let t := Nat.find hs
  refine ⟨t,Nat.find_spec hs,?_⟩
  by_cases ht : t=0
  · rw [ht,pow_zero]
    exact one_le_pow₀ h₁
  have hi : (2:ℝ)^(t-1) < L^(4*b+24) :=
    lt_of_not_ge (Nat.find_min hs (show t-1 < t by omega))
  rw [←Nat.sub_add_cancel (show 1 ≤ t by omega) ,pow_succ]
  exact (mul_le_mul hi.le hl (by norm_num) (by positivity)).trans_eq (pow_succ L (4*b+24)).symm

lemma choose_cut (hx : 16 ≤ X) (hl : 1000000 ≤ log X)
    (h : Level (16*X) z k (precision (reach b))) :
    ∃ t : ℕ, (log X)^(4*b+24) ≤ (2:ℝ)^t ∧ (2:ℝ)^t ≤ (log X)^(4*b+25) ∧
      ((z^(2*t):ℕ):ℝ) ≤ X/(log X)^(reach b) ∧
      2*(log X)^(reach b) ≤ X/(log X)^(reach b) := by
  have hp : 1 ≤ log X := by linarith
  have hz := h.1
  have hp' : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1≤z by omega)
  have hs : (log X)^(reach b) ≤ (z:ℝ) := by
    refine le_trans ?_ h.2.2.1
    exact (pow_le_pow_left₀ (by positivity) (log_stretch hx).1 _).trans
      (pow_le_pow_right₀ (by linarith [(log_stretch hx).1]) (by unfold precision; omega))
  have hs' : (log X)^(4*b+25) ≤ (z:ℝ) :=
    (pow_le_pow_right₀ hp (by unfold reach; omega)).trans hs
  have hk : (z:ℝ)^2 ≤ (2:ℝ)^k :=
    (pow_le_pow_right₀ hp' (by decide : 2 ≤ 10)).trans h.2.2.2.2.1
  obtain ⟨t,h₁,h₂⟩ := locate (by linarith : 2 ≤ log X)
    (hs'.trans ((le_self_pow₀ hp' (by decide : 2≠0)).trans hk))
  have ht : 2*t ≤ k := by
    have he : (2:ℝ)^(2*t) ≤ 2^k := by
      rw [mul_comm (2:ℕ),pow_mul]
      exact (pow_le_pow_left₀ (by positivity) (h₂.trans hs') 2).trans hk
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp he
  have hw : (z:ℝ)^(k+199) ≤ X := by
    norm_cast
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16)
    refine le_trans ?_ h.2.2.2.2.2
    rw [show k+200=k+199+1 by omega,pow_succ' z (k+199)]
    exact Nat.mul_le_mul_right _ hz
  refine ⟨t,h₁,h₂,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (z:ℝ)^(2*t))).trans ?_
    rw [←pow_succ]
    exact (pow_le_pow_right₀ hp' (by omega)).trans hw
  rw [le_div_iff₀ (by positivity)]
  have hf : (2:ℝ) ≤ z := by exact_mod_cast (show 2≤z by omega)
  refine (mul_le_mul (mul_le_mul hf hs (by positivity) (by positivity)) hs
    (by positivity) (by positivity)).trans ?_
  rw [show (z:ℝ)*z*z = z^3 by ring]
  exact (pow_le_pow_right₀ hp' (by omega)).trans hw

lemma short_scale {P : ℝ} (hl : 2 ≤ L) (ht : (2:ℝ)^t ≤ L^(4*b+25)) (hp : 0 ≤ P) :
    ((2:ℝ)^t)^4 * (L^3*(P/L^(reach b))) ≤ P/L^(2*b+5) := by
  have h₁ : 1 ≤ L := by linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 4)
    (by positivity : 0 ≤ L^3 * (P/L^(reach b)))).trans ?_
  rw [←pow_mul,←mul_div_assoc,←mul_div_assoc,←mul_assoc,←pow_add,
    div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,←pow_add,
    mul_comm P]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by unfold reach;omega)) hp

#print axioms choose_cut
#print axioms short_scale
end
end Barycenter.Correlation


-- RTrue
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}


lemma rough_rwgt (z n : ℕ) : (rough z n:ℂ) = (gain z:ℂ) * rwgt z.primesLE n := by
  unfold rough rwgt avoid
  split <;> simp

lemma vanishing (hz : 2 ≤ z) (h : ℕ) : delta (rough z) h 0 = 0 := by
  have hh : ¬ (∀ l∈z.primesLE, ¬l ∣ 0) :=
    fun h => h 2 (Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩) (dvd_zero _)
  rw [delta,rough,ite_eq_right hh,zero_mul]

lemma rough_split (hz : 2 ≤ z) (W t h : ℕ) (α : ℝ) :
    linearSum (delta (rough z) h) 0 (W+1) (e α) =
      (gain z:ℂ)^2 * (lightPair W z t h α +
        ∑ n∈Icc 1 W, residual z t h n * e (α*n)) := by
  rw [linearSum,show range (W+1)=insert 0 (Icc 1 W) by
    ext i; simp only [mem_range,mem_insert,mem_Icc];omega,
    sum_insert (by simp),zero_add,vanishing hz,Complex.ofReal_zero,zero_mul,zero_add,
    lightPair,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [zero_add,e_pow,delta,Complex.ofReal_mul,rough_rwgt,rough_rwgt,residual]
  ring

lemma rough_norm (hz : 2 ≤ z) (W t h : ℕ) (α : ℝ) :
    ‖linearSum (delta (rough z) h) 0 (W+1) (e α)‖ ≤
      (gain z)^2 * (‖lightPair W z t h α‖ + loss W z t h) := by
  rw [rough_split hz W t,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (gain_pos z)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  exact (norm_sum_le _ _).trans_eq (by simp [loss,norm_e])

#print axioms rough_norm
end
end Barycenter.Correlation


-- RRoughMinor
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {W : ℕ}

lemma choose_light (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hz : 2 ≤ z)
    (ht : (2:ℝ)^t ≤ (log X)^(4*b+25))
    (hm : ((z^(2*t):ℕ):ℝ) ≤ X/(log X)^(reach b))
    (hq : 2*(log X)^(reach b) ≤ X/(log X)^(reach b))
    (hw : W ≤ 10*X)
    (ha : α ∈ minorArcs ((log X)^(reach b)) ((X:ℝ)/(log X)^(reach b))) :
    ‖lightPair W z t h α‖ ≤ X / (log X)^(2*b+5) := by
  refine (light_bound W t h hz α).trans ?_
  have hs := sum_typeI (by omega) hl (one_le_pow₀ (by linarith)) hq hm hw ha
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    (short_scale (by linarith) ht (by positivity))

lemma tiny_form (X b : ℕ) : tiny X b = X/(log X)^(2*b+1) := by
  rw [tiny,pow_succ (log X) (2*b),mul_comm (2:ℕ) b,pow_mul]

lemma model_target (hl : 1000000 ≤ log X) (hg : gain z ≤ 2*log X)
    (h₁ : A ≤ X/(log X)^(2*b+5)) (h₂ : B ≤ X/(log X)^(2*b+5)) :
    (gain z)^2 * (A+B) ≤ tiny X b + tiny X b := by
  have hp : 0 < log X := by linarith
  have hs : gain z ≤ (log X)^2 := by nlinarith
  have ht : (gain z)^2 * (X/(log X)^(2*b+5)) ≤ tiny X b := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gain_pos z).le hs 2)
      (by positivity : 0 ≤ (X:ℝ)/(log X)^(2*b+5))).trans_eq ?_
    rw [tiny_form,show 2*b+5 = 2*b+1+4 by omega,pow_add _ (2*b+1)]
    field_simp
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ht)
    ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ht)

def RoughMinor (X z b : ℕ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ tiny X b ∧
    ∀ h<X, h∉E → ∀ u : ℂ, ‖u‖=1 → ¬Major X (reach b) u →
      ‖linearSum (delta (rough z) h) 0 (10*X) u‖ ≤ tiny X b + tiny X b

lemma rough_minor (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hg : gain z ≤ 2*log X)
    (hs : Level (16*X) z k (precision (reach b))) : RoughMinor X z b := by
  let W := 10*X-1
  obtain ⟨t,h₁,h₂,hm,hq⟩ := choose_cut hx hl hs
  have hw : W ≤ 10*X := by unfold W;omega
  have hz := (level_size hs).1
  refine ⟨debris W z t X (X / (log X)^(2*b+5)),?_,?_⟩
  · rw [tiny_form]
    exact debris_cost (by omega) hw hl hg h₁
  intro h hh he u hu hminor
  have hd : loss W z t h ≤ X/(log X)^(2*b+5) :=
    le_of_not_gt fun ht => he (mem_filter.mpr ⟨mem_range.mpr hh,ht⟩)
  obtain ⟨α,rfl,ha⟩ := minor_phase (by omega) (by linarith) hu hminor
  have hr := rough_norm hz W t h α
  rw [show W+1=10*X by unfold W;omega] at hr
  exact hr.trans (model_target hl hg (choose_light hx hl hz h₂ hm hq hw ha) hd)

theorem rough_minor_event (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z k, Level (16*X) z k (precision (reach b)) → RoughMinor X z b := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (16:ℕ),hlog.eventually_ge_atTop 1000000,
    precise_wave (precision (reach b))] with X hx hl hg
  exact fun z k h => rough_minor hx hl (hg z k h).1 h

#print axioms rough_minor_event
end
end Barycenter.Correlation


-- RWindow
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {r a : ℕ}

lemma major_mono (hl : 1 ≤ log X) (hr : b ≤ r) (hu : Major X b u) : Major X r u := by
  obtain ⟨a,q,h₁,h₂,h₃,β,h₄,he⟩ := hu
  have hi := pow_le_pow_right₀ hl hr
  exact ⟨a,q,h₁,h₂,h₃.trans hi,β,h₄.trans (div_le_div_of_nonneg_right hi (by positivity)),he⟩

lemma tiny_mono (hl : 1 ≤ log X) (hr : b ≤ r) : tiny X r ≤ tiny X b := by
  unfold tiny
  have hi := pow_le_pow_right₀ hl hr
  gcongr

lemma width_mono (hl : 2 ≤ log X) (hr : b < r) : widthCost X r ≤ widthCost X b/2 := by
  refine le_trans ?_ (level_up hl (Nat.cast_nonneg (α:=ℝ) (X/64)) b)
  unfold widthCost
  have hi := pow_le_pow_right₀ (by linarith : 1 ≤ log X) (show b+1 ≤ r from hr)
  gcongr

def PairMinor (X b a : ℕ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)/(log X)^b ∧
    ∀ h<4*(X/64), 0 < h → 2 ∣ h → h∉E → ∀ u : ℂ, ‖u‖=1 → ¬Major X a u →
      ‖linearSum (delta theta h) 0 (10*X) u‖ ≤ (X:ℝ)/(log X)^b

def PrimeCancellation : Prop :=
  ∀ b : ℕ, ∃ a : ℕ, ∀ᶠ X : ℕ in atTop, PairMinor X b a

lemma prime_pair_sub (z h m : ℕ) (u : ℂ) :
    linearSum (primePair z h) 0 m u =
      linearSum (delta theta h) 0 m u - linearSum (delta (rough z) h) 0 m u := by
  simp only [linearSum,primePair,delta,Complex.ofReal_sub,← sum_sub_distrib,sub_mul]

lemma gap_from_prime (hx : 11 ≤ X) (hz : 2 ≤ z) (hh : h<X) (hu : ‖u‖=1)
    (hw : 76*Real.sqrt X*(log X)^2 ≤ widthCost X b/4)
    (ht : tiny X b + tiny X b ≤ widthCost X b/4)
    (hs : 2 ∣ h → ‖linearSum (delta theta h) 0 (10*X) u‖ ≤ tiny X b)
    (hr : ‖linearSum (delta (rough z) h) 0 (10*X) u‖ ≤ tiny X b + tiny X b) :
    ‖linearSum (pair z h) 0 (10*X) u‖ ≤ 3*(widthCost X b)/4 := by
  have hv : ‖linearSum (primePair z h) 0 (10*X) u‖ ≤ widthCost X b/2 := by
    by_cases hd : 2 ∣ h
    · rw [prime_pair_sub]
      exact (norm_sub_le _ _).trans ((add_le_add (hs hd) hr).trans
        (by linarith only [ht,show 0 ≤ tiny X b by unfold tiny; positivity]))
    refine (odd_sum_cost hx hz hd hh.le hu).trans ?_
    linarith only [hw,show 0 ≤ Real.sqrt X*(log X)^2 by positivity]
  have hi := pair_sum_cost (z:=z) hx hh.le hu
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hi hv).trans ?_)
  linarith only [hw,show 0 ≤ Real.sqrt X*(log X)^2 by positivity]

#print axioms gap_from_prime
end
end Barycenter.Correlation


-- RFinish
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {r a : ℕ}

lemma strip_model
    (hx : 11 ≤ X) (hl : 2 ≤ log X) (hz : 2 ≤ z)
    (hw : 76*Real.sqrt X*(log X)^2 ≤ widthCost X b/4)
    (ht : 1 ≤ tiny X b ∧ tiny X b + tiny X b ≤ widthCost X b/4)
    (hr : b ≤ r) (ha : a ≤ reach r)
    (hm : MajorBound X z (reach r)) (hc : ControlledCross z X (reach r))
    (hs : PairMinor X (2*b+1) a) (hf : RoughMinor X z r) :
    ∃ E : Finset ℕ, Long (mob z) X (X/64) ((log X)^b) E := by
  have h₀ : 1 ≤ log X := by linarith
  have h₁ := tiny_mono h₀ hr
  have h₂ := tiny_mono h₀ (show b ≤ reach r by unfold reach;omega)
  have h₃ := width_mono hl (show b < reach r by unfold reach;omega)
  obtain ⟨R,hR,hR'⟩ := hm
  obtain ⟨S,hS,hS'⟩ := hs
  obtain ⟨T,hT,hT'⟩ := two_cross hc
  obtain ⟨U,hU,hU'⟩ := hf
  rw [←tiny_form X b] at hS
  let E := insert 0 R ∪ S ∪ T ∪ U
  refine ⟨E,?_,?_⟩
  · have hi : (E.card:ℝ) ≤ (R.card:ℝ)+1+S.card+T.card+U.card := by
      norm_cast
      exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_insert_le _ _) _)) _)) _)
    change (E.card:ℝ) ≤ widthCost X b
    linarith only [hi,hR,hS,hT,hU,ht.1,ht.2,h₁,h₂,h₃]
  intro h hh he u hu
  have hh' : h<X := by omega
  simp only [E,mem_union,mem_insert,not_or] at he
  change ‖linearSum (delta (mob z) h) 0 (10*X) u‖ ≤ widthCost X b
  by_cases hj : Major X (reach r) u
  · exact (hR' h hh' he.1.1.1.2 u hj).trans (by linarith only [ht.1,ht.2,h₂])
  have hi (hd : 2 ∣ h) : ‖linearSum (delta theta h) 0 (10*X) u‖ ≤ tiny X b := by
    rw [tiny_form]
    exact hS' h hh (Nat.pos_of_ne_zero he.1.1.1.1) hd he.1.1.2 u hu
      (fun hv => hj (major_mono h₀ ha hv))
  have hu' := hU' h hh' he.2 u hu hj
  have hg := gap_from_prime hx hz hh' hu hw ht.2 hi (hu'.trans (add_le_add h₁ h₁))
  obtain ⟨hf₁,hf₂⟩ := hT' h hh' he.1.2 u hu
  rw [split_pair]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add hg hf₁)) hf₂).trans
    (by linarith only [h₃])

theorem mangoldt_of_prime (hs : PrimeCancellation) : MangoldtShifted := by
  intro b
  obtain ⟨a,ha⟩ := hs (2*b+1)
  let r := b+a
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,level_exists (precision (reach r)),cross_level (reach r),
    major_uniform (reach r),rough_minor_event r,tiny_event b,width_event b,
    hlog.eventually_ge_atTop 2,eventually_ge_atTop (11:ℕ)] with X h hL hc hm hf ht hw hl hx
  obtain ⟨z,k,hk'⟩ := hL
  have hk := hk' (16*X) (by omega) (by omega)
  obtain ⟨hz,hd,_⟩ := level_size hk
  obtain ⟨hg,hh⟩ := hc z k hk
  obtain ⟨E,he⟩ := strip_model hx hl hz hw.2 ht (show b≤r by unfold r; omega)
    (by unfold reach r;omega) (hm z k hk) hh h (hf z k hk)
  exact ⟨z,E,hz,hd,hg,he⟩

theorem dyadic_of_prime (hs : PrimeCancellation) : DyadicUniformity :=
  dyadic_of_mangoldt (mangoldt_of_prime hs)

#print axioms mangoldt_of_prime
#print axioms dyadic_of_prime
end
end Barycenter.Correlation

namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}
open BaryAverage PairWindow.Mean

theorem prime_rows (h : PrimeCancellation) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) :=
  quantitative_rows (dyadic_of_prime h) a b

theorem prime_third (h : PrimeCancellation) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) :=
  one_third (dyadic_of_prime h)

#print axioms prime_rows
#print axioms prime_third
end
end Barycenter.Correlation
