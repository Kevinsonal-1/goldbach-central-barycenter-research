-- One anchored dyadic window suffices. The sieve level can vary across scales.
import WindowCorrelation
import LocalCorrelation

-- DCover
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


def envelope (S : Finset (Finset ℕ)) (n : ℕ) :=
  ∑ T∈S, ‖charge T n‖

lemma envelope_pos (S : Finset (Finset ℕ)) (n : ℕ) :
    0 ≤ envelope S n := sum_nonneg (fun _ _ => norm_nonneg _)

lemma prime_up (hz : z ≤ Z) : z.primesLE ⊆ Z.primesLE := by
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hz,(Nat.mem_primesLE.mp hp).2⟩

lemma gain_up (hz : z ≤ Z) : gain z ≤ gain Z := by
  unfold gain
  refine prod_le_prod_of_subset_of_one_le₀ (prime_up hz) ?_ ?_
  · intro p hp
    have hi : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact div_nonneg (by positivity) (by linarith)
  intro p hp _
  have hi : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma thin_up (hz : z ≤ Z) (t : ℕ) : thin z t ⊆ thin Z t := by
  intro T hT
  obtain ⟨hi,hc⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hi).trans (prime_up hz)),hc⟩

lemma wide_up (hz : z ≤ Z) (t : ℕ) : wide z t ⊆ wide Z t := by
  intro T hT
  obtain ⟨hi,hc⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hi).trans (prime_up hz)),hc⟩

lemma screen_env (hz : z ≤ Z) (t n : ℕ) : ‖screen z t n‖ ≤ envelope (thin Z t) n :=
  (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (thin_up hz t)
    (fun _ _ _ => norm_nonneg _))

lemma waste_env (hz : z ≤ Z) (t n : ℕ) : ‖waste z t n‖ ≤ envelope (wide Z t) n :=
  (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (wide_up hz t)
    (fun _ _ _ => norm_nonneg _))

lemma abs_sieve_sum (W z : ℕ) (S : Finset (Finset ℕ)) (hs : S ⊆ z.primesLE.powerset)
    (hc : ∑ T∈S, 1/(modP T:ℝ) ≤ L) :
    ∑ n∈Icc 1 W, envelope S n ≤ W * L := by
  unfold envelope
  rw [sum_comm]
  refine (sum_le_sum fun T ht => charge_sum (all_pure (hs ht)) W).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

lemma env_waste (W z t : ℕ) :
    ∑ n∈Icc 1 W, envelope (wide z t) n ≤ W * ((gain z)^2/(2:ℝ)^t) :=
  abs_sieve_sum W z _ (filter_subset _ _) (waste_mass z t)

lemma env_screen (W z t : ℕ) :
    ∑ n∈Icc 1 W, envelope (thin z t) n ≤ W * (gain z)^2 :=
  abs_sieve_sum W z _ (filter_subset _ _) (screen_mass z t)


#print axioms gain_up
#print axioms env_waste
end
end Barycenter.Correlation


-- DLoss
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


def margin (Z t h n : ℕ) :=
  envelope (wide Z t) n + envelope (thin Z t) n * envelope (wide Z t) (n+h)

lemma margin_pos (Z t h n : ℕ) : 0 ≤ margin Z t h n :=
  add_nonneg (envelope_pos _ _) (mul_nonneg (envelope_pos _ _) (envelope_pos _ _))

def baseError (W Z t h : ℕ) := ∑ n∈Icc 1 W, margin Z t h n

def crossResidue (z y t h n : ℕ) :=
  rwgt z.primesLE n * rwgt y.primesLE (n+h) - screen z t n * screen y t (n+h)

lemma cross_residue (hz : z ≤ Z) (hy : y ≤ Z) (t n h : ℕ) :
    ‖crossResidue z y t h n‖ ≤ margin Z t h n := by
  have he : crossResidue z y t h n =
      waste z t n * rwgt y.primesLE (n+h) + screen z t n * waste y t (n+h) := by
    rw [crossResidue,ie_cut z t n,ie_cut y t (n+h)]
    ring
  have ht : ‖rwgt y.primesLE (n+h)‖ ≤ 1 := by unfold rwgt; split <;> simp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) ht).trans (waste_env hz _ _))
    (mul_le_mul (screen_env hz _ _) (waste_env hy _ _) (norm_nonneg _) (envelope_pos _ _))

lemma env_slice {n W : ℕ} (hn : n∈Icc 1 W) (X z t : ℕ) :
    ∑ h∈range X,envelope (wide z t) (n+h) ≤ ((W+X:ℕ):ℝ) * ((gain z)^2/2^t) := by
  have hi : Function.Injective (fun h => n+h) := fun _ _ he => Nat.add_left_cancel he
  have hs : (range X).image (fun h => n+h) ⊆ Icc 1 (W+X) := by
    intro y hy
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    have := mem_range.mp hh
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [← sum_image (f:=fun n => envelope (wide z t) n) hi.injOn]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => envelope_pos _ _)).trans (env_waste _ _ _)

lemma env_total (X W z t : ℕ) :
    ∑ h∈range X, baseError W z t h ≤
      X*(W*((gain z)^2/(2:ℝ)^t)) + W*(gain z)^2 * (((W+X:ℕ):ℝ)*((gain z)^2/2^t)) := by
  unfold baseError
  rw [sum_comm]
  have hh (n : ℕ) (hn : n∈Icc 1 W) :
      (∑ h∈range X, margin z t h n) ≤
        X*envelope (wide z t) n + envelope (thin z t) n * (((W+X:ℕ):ℝ)*((gain z)^2/2^t)) := by
    unfold margin
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (env_slice hn X z t) (envelope_pos _ _)) _
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,←mul_sum,←sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (env_waste _ _ _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (env_screen _ _ _) (by positivity))

def shadowBad (W z t X : ℕ) (K : ℝ) := (range X).filter fun h => K < baseError W z t h

lemma shadowBad_cost {W : ℕ} (h₀ : 0 < X) (hw : W ≤ 10*X)
    (hl : 1000000 ≤ L) (hg : gain z ≤ 2*L)
    (ht : L^(4*b+24) ≤ (2:ℝ)^t) :
    ((shadowBad W z t X (X / L^(2*b+5))).card:ℝ) ≤ X / L^(2*b+1) := by
  have hp : 0 < L := by linarith
  have hv : 0 < (X:ℝ)/L^(2*b+5) := by positivity
  apply (mul_le_mul_iff_left₀ hv).mp
  have hi : ((shadowBad W z t X (X/L^(2*b+5))).card:ℝ) * (X/L^(2*b+5)) ≤
      ∑ h∈range X,baseError W z t h := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (fun h hh => (mem_filter.mp hh).2.le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg (fun _ _ => margin_pos _ _ _ _))
  refine (hi.trans (env_total X W z t)).trans ?_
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

#print axioms shadowBad_cost
end
end Barycenter.Correlation


-- DLight
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


def twoLight (W z y t h : ℕ) (α : ℝ) :=
  ∑ n∈Icc 1 W, screen z t n * screen y t (n+h) * e (α*n)

lemma two_expand (W z y t h : ℕ) (α : ℝ) :
    twoLight W z y t h α = ∑ r∈thin z t ×ˢ thin y t, stripeSum W h α r := by
  rw [twoLight]
  simp_rw [← double_charge]
  rw [sum_comm (s:=thin z t ×ˢ thin y t)]
  refine sum_congr rfl fun n _ => ?_
  rw [screen,screen,sum_product]
  simp only [sum_mul,mul_sum]
  exact sum_comm

lemma two_bound (W t h : ℕ) (hZ : 2 ≤ Z) (hz : z ≤ Z) (hy : y ≤ Z) (α : ℝ) :
    ‖twoLight W z y t h α‖ ≤
      ((2:ℝ)^t)^4 * ((∑ d∈Icc 1 (Z^(2*t)), ‖waves W d α‖) + (Z^(2*t):ℕ)) := by
  have hi : thin z t ×ˢ thin y t ⊆ doubleSet Z t := by
    intro r hr
    exact mem_product.mpr ⟨thin_up hz t (mem_product.mp hr).1,thin_up hy t (mem_product.mp hr).2⟩
  rw [two_expand]
  refine (norm_sum_le _ _).trans
    ((sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => norm_nonneg _)).trans
      ((sum_le_sum fun r hr => stripe_bound hr W h α).trans ?_))
  have ht := lump_sum hZ t (fun d => ‖waves W d α‖+1) (fun _ => by positivity)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one] using ht

lemma two_choose (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hZ : 2 ≤ Z)
    (hz : z ≤ Z) (hy : y ≤ Z)
    (ht : (2:ℝ)^t ≤ (log X)^(4*b+25))
    (hm : ((Z^(2*t):ℕ):ℝ) ≤ X/(log X)^(reach b))
    (hq : 2*(log X)^(reach b) ≤ X/(log X)^(reach b))
    (hw : W ≤ 10*X)
    (ha : α ∈ minorArcs ((log X)^(reach b)) ((X:ℝ)/(log X)^(reach b))) :
    ‖twoLight W z y t h α‖ ≤ X / (log X)^(2*b+5) := by
  refine (two_bound W t h hZ hz hy α).trans ?_
  have hs := sum_typeI (by omega) hl (one_le_pow₀ (by linarith)) hq hm hw ha
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    (short_scale (by linarith) ht (by positivity))

#print axioms two_choose
end
end Barycenter.Correlation


-- DPair
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


lemma two_vanish (hz : 2 ≤ z) (y h : ℕ) : link (rough z) (rough y) h 0 = 0 := by
  have hh : ¬ (∀ l∈z.primesLE, ¬l ∣ 0) :=
    fun h => h 2 (Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩) (dvd_zero _)
  rw [link,rough,ite_eq_right hh,zero_mul]

lemma two_split (hz : 2 ≤ z) (W y t h : ℕ) (α : ℝ) :
    linearSum (link (rough z) (rough y) h) 0 (W+1) (e α) =
      ((gain z:ℂ)*(gain y:ℂ)) * (twoLight W z y t h α +
        ∑ n∈Icc 1 W, crossResidue z y t h n * e (α*n)) := by
  rw [linearSum,show range (W+1)=insert 0 (Icc 1 W) by
    ext i; simp only [mem_range,mem_insert,mem_Icc];omega,
    sum_insert (by simp),zero_add,two_vanish hz,Complex.ofReal_zero,zero_mul,zero_add,
    twoLight,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [zero_add,e_pow,link,Complex.ofReal_mul,rough_rwgt,rough_rwgt,crossResidue]
  ring

lemma two_norm (hz : 2 ≤ z) (hp : z ≤ Z) (hy : y ≤ Z) (hw : W ≤ 10*X)
    (t h : ℕ) (α : ℝ) :
    ‖linearSum (link (rough z) (rough y) h) 0 (W+1) (e α)‖ ≤
      (gain Z)^2 * (‖twoLight W z y t h α‖ + baseError (10*X) Z t h) := by
  rw [two_split hz W y t,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (gain_pos z),abs_of_pos (gain_pos y),sq]
  refine mul_le_mul (mul_le_mul (gain_up hp) (gain_up hy) (gain_pos y).le (gain_pos Z).le)
    ?_ (norm_nonneg _) (mul_nonneg (gain_pos Z).le (gain_pos Z).le)
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_e,mul_one]
  refine (sum_le_sum (fun n _ => cross_residue hp hy t n h)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hw) (fun _ _ _ => margin_pos _ _ _ _)

def TwoMinor (X Z b : ℕ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ tiny X b ∧
    ∀ h<X, h∉E → ∀ u : ℂ, ‖u‖=1 → ¬Major X (reach b) u →
      ∀ z y : ℕ, 2 ≤ z → z ≤ Z → y ≤ Z → ∀ m ≤ 10*X,
        ‖linearSum (link (rough z) (rough y) h) 0 m u‖ ≤ tiny X b + tiny X b

theorem two_minor (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hg : gain Z ≤ 2*log X)
    (hs : Level (16*X) Z k (precision (reach b))) : TwoMinor X Z b := by
  obtain ⟨t,h₁,h₂,hm,hq⟩ := choose_cut hx hl hs
  refine ⟨shadowBad (10*X) Z t X (X / (log X)^(2*b+5)),?_,?_⟩
  · rw [tiny_form]
    exact shadowBad_cost (by omega) le_rfl hl hg h₁
  intro h hh he u hu hminor z y hz hp hy m hu'
  have hd : baseError (10*X) Z t h ≤ X/(log X)^(2*b+5) :=
    le_of_not_gt fun ht => he (mem_filter.mpr ⟨mem_range.mpr hh,ht⟩)
  obtain ⟨α,rfl,ha⟩ := minor_phase (by omega) (by linarith) hu hminor
  cases m with
  | zero =>
    simp only [linearSum,range_zero,sum_empty,norm_zero,tiny_form]
    have hv : 0 < log X := by linarith
    positivity
  | succ W =>
    have hw : W ≤ 10*X := by omega
    exact (two_norm hz hp hy hw t h α).trans
      (model_target hl hg (two_choose hx hl (hz.trans hp) hp hy h₂ hm hq hw ha) hd)

#print axioms two_norm
#print axioms two_minor
end
end Barycenter.Correlation


-- DGeometry
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


variable {P : ℕ → ℕ}

def patchModel (H : ℕ) (P : ℕ → ℕ) (n : ℕ) :=
  if 64 ≤ n/(4*H) then rough (P (n/(4*H))) n else theta n

lemma mesh_index (hH : 0 < H) (hi : stepStart H i ≤ n) (hu : n < stepStart H i + 4*H) :
    n/(4*H) = i := by
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega),mul_comm]
    simpa only [stepStart,Nat.mul_succ] using hu
  rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
  exact hi

lemma mesh_late (P : ℕ → ℕ) (hH : 0 < H) (ht : 64 ≤ i)
    (hi : stepStart H i ≤ n) (hu : n < stepStart H i + 4*H) :
    patchModel H P n = rough (P i) n := by
  rw [patchModel,mesh_index hH hi hu,ite_eq_left ht]

lemma mesh_window (P : ℕ → ℕ) (hH : 0 < H) (i : ℕ) :
    parcel (theta-patchModel H P) H i =
      if 64 ≤ i then parcel (theta-rough (P i)) H i else 0 := by
  funext x
  by_cases hn : x.val < 4*H
  · have h := mesh_index (n:=stepStart H i+x.val) hH (by omega : stepStart H i ≤ _) (by omega)
    by_cases hi : 64 ≤ i <;> simp [parcel,place,hn,patchModel,h,hi]
  split <;> simp [parcel,place,hn]

lemma mesh_range (hx : 20 ≤ X) (hZ : gain Z ≤ 2*log X) (hP : ∀ i, P i ≤ Z) (H : ℕ) :
    Limits X (patchModel H P) (2*log X) ∧ Limits X (theta-patchModel H P) (2*log X) := by
  constructor
  · intro n hn
    unfold patchModel
    split
    · exact rough_limit ((gain_up (hP _)).trans hZ) n hn
    exact theta_limit hx n hn
  intro n hn
  rw [Pi.sub_apply,patchModel]
  split
  · exact balanced_limit hx ((gain_up (hP _)).trans hZ) n hn
  rw [sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (log_natCast_nonneg _)

def Fit (X H : ℕ) (P : ℕ → ℕ) (δ : ℝ) :=
  ∀ i : ℕ, 64 ≤ i → stepStart H i ≤ 16*X →
    Uniform.small (parcel (theta-rough (P i)) H i) δ

lemma mesh_small (hH : 0<H) (hd : 0 ≤ δ) (hp : Fit X H P δ) (hi : stepStart H i ≤ 16*X) :
    Uniform.small (parcel (theta-patchModel H P) H i) δ := by
  rw [mesh_window P hH]
  split
  next ht => exact hp i ht hi
  exact small_cap (fun _ => by simpa using hd)

lemma mesh_mutual (hH : 0<H) (hh : H ≤ X) (hl : 0 ≤ L) (hd : 0 ≤ δ)
    (hw : Fit X H P δ) (hg : Limits X v₀ (2*L)) :
    Mutual X H (theta-patchModel H P) v₀ (massCost H L δ) ∧
    Mutual X H v₀ (theta-patchModel H P) (massCost H L δ) := by
  constructor <;> intro i j _ _ ht hu
  · exact small_mixed (mesh_small hH hd hw ht) (cap_parcel hg (by positivity) hh hu)
  unfold massCost
  rw [mul_comm (δ^4)]
  exact small_mixed (cap_parcel hg (by positivity) hh ht) (mesh_small hH hd hw hu)

#print axioms mesh_window
#print axioms mesh_mutual
end
end Barycenter.Correlation


-- DIntervals
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


variable {P : ℕ → ℕ}

def CrossCap (X Z h : ℕ) (u : ℂ) (K : ℝ) :=
  ∀ z y : ℕ, 2 ≤ z → z ≤ Z → y ≤ Z → ∀ m ≤ 10*X,
    ‖linearSum (link (rough z) (rough y) h) 0 m u‖ ≤ K

lemma line_split (w : ℕ → ℝ) (a m n : ℕ) (u : ℂ) :
    linearSum w a (m+n) u = linearSum w a m u + linearSum w (a+m) n u := by
  unfold linearSum
  rw [sum_range_add]
  simp only [add_assoc]

lemma cross_slice (hc : CrossCap X Z h u K) (hz : 2 ≤ z) (hp : z ≤ Z) (hy : y ≤ Z)
    (ha : a+m ≤ 10*X) :
    ‖linearSum (link (rough z) (rough y) h) a m u‖ ≤ 2*K := by
  have ht := hc z y hz hp hy
  have hs := shifted_add (link (rough z) (rough y) h) a m u
  rw [←sub_eq_of_eq_add' hs]
  exact (norm_sub_le _ _).trans ((add_le_add (ht (a+m) ha) (ht a (by omega))).trans_eq
    (two_mul _).symm)

lemma grid_slice (hH : 0 < H) (hp : ∀ i, 2 ≤ P i ∧ P i ≤ Z) (hc : CrossCap X Z h u K)
    (hi : 64 ≤ i) (hj : 64 ≤ j)
    (ha : a+m ≤ 10*X)
    (h₁ : stepStart H i ≤ a) (h₂ : a+m ≤ stepStart H i + 4*H)
    (h₃ : stepStart H j ≤ a+h) (h₄ : a+h+m ≤ stepStart H j + 4*H) :
    ‖linearSum (link (patchModel H P) (patchModel H P) h) a m u‖ ≤ 2*K := by
  refine le_trans (le_of_eq (congrArg norm ?_))
    (cross_slice hc (hp i).1 (hp i).2 (hp j).2 ha)
  refine sum_congr rfl fun n hn => ?_
  have := mem_range.mp hn
  rw [link,link,mesh_late P hH hi (by omega) (by omega),mesh_late P hH hj (by omega) (by omega)]

lemma grid_split (hH : 0 < H) (hp : ∀ i, 2 ≤ P i ∧ P i ≤ Z) (hc : CrossCap X Z h u K)
    (hi : i∈Ico 64 (clips X H)) :
    ‖linearSum (link (patchModel H P) (patchModel H P) h) (stepStart H i) (4*H) u‖ ≤ 4*K := by
  let r := h%(4*H)
  let q := h/(4*H)
  have hr : r<4*H := Nat.mod_lt _ (by omega)
  have hd : stepStart H q + r = h := Nat.div_add_mod h (4*H)
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  have ha : stepStart H i + 4*H ≤ 10*X := by
    rw [show stepStart H i + 4*H = stepStart H (i+1) by simp [stepStart,Nat.mul_succ]]
    exact (Nat.mul_le_mul_left _ (show i+1≤clips X H by omega)).trans (clip_end _ _)
  have he : stepStart H (i+q) = stepStart H i+stepStart H q := by simp [stepStart,mul_add]
  have hf : stepStart H (i+q+1) = stepStart H (i+q)+4*H := by simp [stepStart,Nat.mul_succ]
  have ht := line_split (link (patchModel H P) (patchModel H P) h) (stepStart H i) (4*H-r) r u
  rw [Nat.sub_add_cancel hr.le] at ht
  rw [ht]
  refine (norm_add_le _ _).trans ((add_le_add
    (grid_slice (a:=stepStart H i) (m:=4*H-r) (j:=i+q) hH hp hc h₁ (h₁.trans (Nat.le_add_right _ _)) (by omega) (by omega) (by omega)
      (by omega) (by omega))
    (grid_slice (a:=stepStart H i+(4*H-r)) (m:=r) (j:=i+q+1) hH hp hc h₁ ((h₁.trans (Nat.le_add_right _ _)).trans (Nat.le_succ _)) (by omega) (by omega) (by omega)
      (by omega) (by omega))).trans_eq (by ring))

#print axioms grid_split
end
end Barycenter.Correlation


-- DWhole
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}

variable {P : ℕ → ℕ}

lemma mesh_whole (hH : 0<H) (ht : 256*H ≤ X) (hh : h<X)
    (hw : Limits X (patchModel H P) L) (hp : ∀ i, 2 ≤ P i ∧ P i ≤ Z)
    (hk : 0 ≤ K) (hc : CrossCap X Z h u K) (hu : ‖u‖=1) :
    ‖linearSum (delta (patchModel H P) h) 0 (10*X) u‖ ≤
      260*H*L^2 + (clips X H:ℝ)*(4*K) := by
  change ‖linearSum (link (patchModel H P) (patchModel H P) h) 0 (10*X) u‖ ≤ _
  let M := clips X H
  let r := 10*X%(4*H)
  let G := link (patchModel H P) (patchModel H P) h
  have hr : r<4*H := Nat.mod_lt _ (by omega)
  have hm : 64 ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : 0<4*H)).mpr (by omega)
  have hd : stepStart H M + r = 10*X := Nat.div_add_mod _ _
  have heq : linearSum G 0 (10*X) u =
      linearSum G 0 (stepStart H 64) u +
        (∑ i∈Ico 64 M,linearSum G (stepStart H i) (4*H) u) +
          linearSum G (stepStart H M) r u := by
    rw [←hd,shifted_add,←clips_sum G H M,←clips_sum G H 64,
      sum_range_add_sum_Ico _ hm]
  have h₁ : ‖linearSum G 0 (stepStart H 64) u‖ ≤ 256*H*L^2 := by
    have hi : stepStart H 64 = 256*H := by unfold stepStart;ring
    rw [hi]
    exact (simple_link hw hw hh (by omega) hu).trans_eq (by push_cast;ring)
  have h₂ : ‖∑ i∈Ico 64 M,linearSum G (stepStart H i) (4*H) u‖ ≤ (M:ℝ)*(4*K) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => grid_split hH hp hc hi).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 64) (by positivity)
  have h₃ : ‖linearSum G (stepStart H M) r u‖ ≤ 4*H*L^2 :=
    (simple_link hw hw hh hd.le hu).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hr.le) (sq_nonneg _))
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq (by unfold M;ring))

#print axioms mesh_whole
end
end Barycenter.Correlation


-- DCost
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


lemma cutoff_range (hl : 1000000 ≤ L) (hs : (H:ℝ)*L^(b+6) ≤ X) : 256*H ≤ X := by
  have hi : 256 ≤ L^(b+6) := (by linarith : 256 ≤ L).trans
    (le_self_pow₀ (by linarith) (by omega))
  have hj : (256:ℝ)*H ≤ X := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans hs
  exact_mod_cast hj

lemma patch_bound (hH : 0<H) (hl : 1000000 ≤ log X)
    (hu : (H:ℝ)*(log X)^(b+6) ≤ X) (hv : (X:ℝ) ≤ 2*H*(log X)^(b+6))
    (hc : b+5 ≤ c) :
    tiny X c ≤ X/(log X)^(b+1) ∧
    260*H*(2*log X)^2 + (clips X H:ℝ)*(4*(tiny X c + tiny X c)) ≤ X/(log X)^(b+1) := by
  let L := log X
  have hp : 1 ≤ L := by unfold L;linarith
  have hp' : 0 < L := by linarith
  have ht := (grid_scales hH hl hv).1
  have hg : tiny X c ≤ X/L^(b+7+(b+2)) := by
    rw [tiny_form]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hp (by omega))
  refine ⟨hg.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hp (by omega))),?_⟩
  have h₁ : 260*H*(2*L)^2 ≤ X/L^(b+2) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hu
    have hf : 1040 ≤ L^2 := (by unfold L;linarith : 1040 ≤ L).trans
      (le_self_pow₀ hp (by decide))
    rw [show b+6=b+2+2+2 by omega,pow_add _ (b+2+2),pow_add _ (b+2)]
    rw [show 260*H*(2*L)^2*L^(b+2) = H*(L^(b+2)*L^2*1040) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)
  have h₂ : (clips X H:ℝ)*(4*(tiny X c + tiny X c)) ≤ 8*(X/L^(b+2)) := by
    have hq : 0 ≤ tiny X c := by rw [tiny_form];exact div_nonneg (by positivity) (by positivity)
    refine (mul_le_mul ht (mul_le_mul_of_nonneg_left (add_le_add hg hg) (by norm_num : (0:ℝ)≤4))
      (by positivity) (by positivity)).trans_eq ?_
    change L^b*L^7*(4*_) = _
    rw [pow_add L (b+7) (b+2),pow_add L b 7]
    field_simp
    ring
  refine (add_le_add h₁ h₂).trans ?_
  have h₃ : 9*((X:ℝ)/L^(b+2)) ≤ L*(X/L^(b+2)) :=
    mul_le_mul_of_nonneg_right (by unfold L;linarith) (by positivity)
  have h₄ : L*((X:ℝ)/L^(b+2)) = X/L^(b+1) := by
    rw [pow_succ L (b+1)]
    field_simp
  change (X:ℝ)/L^(b+2)+8*(X/L^(b+2)) ≤ X/L^(b+1)
  linarith only [h₃,h₄]

#print axioms patch_bound
end
end Barycenter.Correlation


-- DPatch
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


variable {P : ℕ → ℕ}

def ModelMinor (X b a : ℕ) (G : ℕ → ℝ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ X/(log X)^(b+1) ∧
    ∀ h<X, h∉E → ∀ u : ℂ, ‖u‖=1 → ¬Major X a u →
      ‖linearSum (delta G h) 0 (10*X) u‖ ≤ X/(log X)^(b+1)

lemma patch_sum_split (G : ℕ → ℝ) (h m : ℕ) (u : ℂ) :
    linearSum (delta theta h) 0 m u =
      linearSum (link (theta-G) theta h) 0 m u +
        linearSum (link G (theta-G) h) 0 m u +
        linearSum (delta G h) 0 m u := by
  unfold linearSum
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [link,Pi.sub_apply,delta,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

lemma patch_rebuild (G : ℕ → ℝ) (hl : 1000000 ≤ log X)
    (h₁ : LinkSmall X b (theta-G) theta)
    (h₂ : LinkSmall X b G (theta-G))
    (h₃ : ModelMinor X b (reach c) G) : PairMinor X b (reach c) := by
  have hp : 1 ≤ log X := by linarith
  obtain ⟨E,hE,he⟩ := h₁
  obtain ⟨F,hF,hf⟩ := h₂
  obtain ⟨R,hR,hr⟩ := h₃
  have hs : 4*((X:ℝ)/(log X)^(b+1)) ≤ X/(log X)^b := by
    have hv := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ log X)
      (by positivity : 0 ≤ (X:ℝ)/(log X)^(b+1))
    exact hv.trans_eq (by rw [pow_succ];field_simp)
  refine ⟨E∪F∪R,?_,?_⟩
  · have hi : ((E∪F∪R).card:ℝ) ≤ (E.card:ℝ)+F.card+R.card := by
      norm_cast
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    linarith only [hi,hE,hF,hR,hs,show 0 ≤ (X:ℝ)/(log X)^(b+1) by positivity]
  intro h hh _ _ h₀ u hu hm
  simp only [mem_union,not_or] at h₀
  have hh' : h<X := by omega
  have hi := he h hh' h₀.1.1 u hu
  have hj := hf h hh' h₀.1.2 u hu
  have hk := hr h hh' h₀.2 u hu hm
  rw [patch_sum_split G]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hi hj)) hk).trans (by linarith only [hs,show 0 ≤ (X:ℝ)/(log X)^(b+1) by positivity]))


theorem patch_minor (hH : 0<H) (hl : 1000000 ≤ log X)
    (hu : (H:ℝ)*(log X)^(b+6) ≤ X) (hv : (X:ℝ) ≤ 2*H*(log X)^(b+6))
    (hc : b+5 ≤ c) (hm : TwoMinor X Z c) (hp : ∀ i, 2 ≤ P i ∧ P i ≤ Z)
    (hw : Limits X (patchModel H P) (2*log X)) :
    ModelMinor X b (reach c) (patchModel H P) := by
  obtain ⟨ht,hs⟩ := patch_bound hH hl hu hv hc
  obtain ⟨E,hE,he⟩ := hm
  have hk : 0 ≤ tiny X c := by
    have h : 0 < log X := by linarith
    rw [tiny_form]
    positivity
  refine ⟨E,hE.trans ht,fun h hh hi u hj hk' => ?_⟩
  exact (mesh_whole hH (cutoff_range hl hu) hh hw hp (add_nonneg hk hk)
    (he h hh hi u hj hk') hj).trans hs

theorem pair_of_patches (hx : 20 ≤ X) (hH : 0<H) (hl : 1000000 ≤ log X)
    (hu : (H:ℝ)*(log X)^(b+6) ≤ X) (hv : (X:ℝ) ≤ 2*H*(log X)^(b+6))
    (hd : 0 ≤ δ) (hd' : δ*(log X)^(4*b+20) ≤ 1) (hc : b+5 ≤ c)
    (hZ : gain Z ≤ 2*log X) (hm : TwoMinor X Z c) (hp : ∀ i, 2 ≤ P i ∧ P i ≤ Z)
    (hf : Fit X H P δ) : PairMinor X b (reach c) := by
  obtain ⟨hw,hw'⟩ := mesh_range hx hZ (fun i => (hp i).2) H
  have hh : H ≤ X := by have := cutoff_range hl hu;omega
  have ht := theta_limit hx
  have h₁ := (mesh_mutual hH hh (log_natCast_nonneg _) hd hf ht).1
  have h₂ := (mesh_mutual hH hh (log_natCast_nonneg _) hd hf hw).2
  exact patch_rebuild _ hl (choose_link hH hl hu hv hd hd' hw' ht h₁)
    (choose_link hH hl hu hv hd hd' hw hw' h₂) (patch_minor hH hl hu hv hc hm hp hw)

#print axioms patch_minor
#print axioms pair_of_patches
end
end Barycenter.Correlation


-- DShort
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


lemma linear_rebase (w : ℕ → ℝ) (a m : ℕ) (hu : ‖u‖=1) :
    ‖linearSum w a m u‖ = ‖linearSum (fun n => w (a+n)) 0 m u‖ := by
  have he : linearSum w a m u = u^a * linearSum (fun n => w (a+n)) 0 m u := by
    simp only [linearSum,mul_sum,zero_add]
    exact sum_congr rfl fun n _ => by rw [pow_add];ring
  rw [he,norm_mul,norm_pow,hu,one_pow,one_mul]

lemma local_restrict (hbig : 2*H ≤ J) (hl : 24 ≤ L) (hh : slack r L ≤ H)
    (hc : ∀ n<a+4*J, |w n| ≤ 2*L) :
    Local w a H (spare r L)
      (localExceptional w a J ((H:ℝ)/(slack r L)^2)) := by
  intro h h₀ he u hu
  obtain ⟨h₁,_,_,h₂,_⟩ := power_fit r hl
  have hi : h<4*J := by omega
  let _ : NeZero (4*J-h) := ⟨by omega⟩
  let g := fun n => delta w h (a+n)
  have hf (v : ℂ) (hv : ‖v‖=1) :
      ‖linearSum g 0 (4*J-h) v‖ ≤ H/(slack r L)^2 := by
    rw [←linear_rebase _ a _ hv]
    exact outside_local (by positivity) hi he hv
  have hp (n : ℕ) (hn : n < 4*J-h) : |g n| ≤ (2*L)^2 := by
    rw [show g n = w (a+n)*w (a+n+h) by rfl,abs_mul,sq]
    exact mul_le_mul (hc _ (by omega)) (hc _ (by omega)) (abs_nonneg _) (by linarith)
  rw [linear_rebase _ _ _ hu]
  exact (subinterval (a:=0) (m:=4*H-h) (by omega) (by omega) h₁ hh (by linarith : 1≤2*L)
    hp hf hu).trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

lemma restrict_budget {P M : ℝ} (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hl : 24 ≤ L) (hn : M ≤ P*L^q)
    (hd : 0 ≤ δ) (hs : δ ≤ 1/L^(q+10*r+16)) :
    δ^8*M^5 ≤ spare r L*P*(P/(slack r L)^2)^4 := by
  have hv : 1 ≤ L := by linarith
  refine (mul_le_mul (pow_le_pow_left₀ hd hs 8) (pow_le_pow_left₀ hm hn 5)
    (by positivity) (by positivity)).trans ?_
  unfold spare slack
  rw [one_div,inv_pow,←pow_mul,mul_pow,←pow_mul,div_pow,←pow_mul,←pow_mul]
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,one_mul,div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [←pow_add]
  have hb : L^(q*5+(8*r+10+(8*r+13)*(2*4))) ≤ L^((q+10*r+16)*8) :=
    pow_le_pow_right₀ hv (by omega)
  calc
    _ = P^5*L^(q*5+(8*r+10+(8*r+13)*(2*4))) := by rw [pow_add L (q*5)];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (pow_nonneg hp 5)).trans_eq (by ring)

theorem restrict_small (hH : 0 < H) (hbig : 2*H ≤ J) (hl : 24 ≤ L)
    (hh : slack r L ≤ H) (hn : ((16*J+1:ℕ):ℝ) ≤ H*L^q)
    (hd : 0 ≤ δ) (hs : δ ≤ 1/L^(q+10*r+16))
    (hc : ∀ n<a+4*J, |w n| ≤ 2*L) (hu : Uniform.small (place w a J) δ) :
    Uniform.small (place w a H) (aim r L) := by
  have hp : 0 < L := by linarith
  obtain ⟨_,h₁,_,_,h₂⟩ := power_fit r hl
  refine small_of_local h₁ (by positivity : 0 ≤ 2*L) (fun n h => hc n (by omega)) ?_
    (local_restrict hbig hl hh hc) h₂
  apply (mul_le_mul_iff_left₀ (show 0 < ((H:ℝ)/(slack r L)^2)^4 by unfold slack;positivity)).mp
  exact (local_count _ _ _ _).trans ((local_small hu).trans
    (restrict_budget (by positivity) (by positivity) hl hn hd hs))

#print axioms local_restrict
#print axioms restrict_small
end
end Barycenter.Correlation


-- DScale
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


lemma long_power (d : ℕ) : ∀ᶠ X : ℕ in atTop, (log X)^d ≤ ((X/64:ℕ):ℝ) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [log_event d,hg.eventually_ge_atTop 1] with X h hl
  exact (pow_le_pow_right₀ hl (show d ≤ 8*d+13 by omega)).trans h

lemma subdivision (A r : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ H : ℕ, 0<H ∧ (H:ℝ)*(log X)^A ≤ X ∧
      (X:ℝ) ≤ 2*H*(log X)^A ∧ slack r (log X) ≤ H ∧ X ≤ H*H := by
  let d := 8*r+13+A+A
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [long_power d,hg.eventually_ge_atTop 1] with X h hl
  change 1 ≤ log X at hl
  have hp : 0 < log X := by linarith
  have hh : (log X)^d*64 ≤ X := by
    refine (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤64)).trans ?_
    exact_mod_cast Nat.div_mul_le_self X 64
  have hk : (log X)^A ≤ X := by
    refine (pow_le_pow_right₀ hl (show A ≤ d by unfold d;omega)).trans ?_
    linarith only [hh,show 0 ≤ (log X)^d by positivity]
  obtain ⟨H,hH,_,h₁,h₂⟩ := select_r (one_le_pow₀ hl) hk
  have h₃ : 2*(log X)^(8*r+13+A) ≤ H := by
    apply (mul_le_mul_iff_left₀ (show 0 < (log X)^A by positivity)).mp
    unfold d at hh
    rw [pow_add _ (8*r+13+A) A] at hh
    linarith only [hh,h₂,show 0 ≤ (log X)^(8*r+13+A)*(log X)^A by positivity]
  have h₄ : (log X)^(8*r+13) ≤ H :=
    (pow_le_pow_right₀ hl (by omega : 8*r+13≤8*r+13+A)).trans (by linarith)
  have h₅ : 2*(log X)^A ≤ H :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega : A≤8*r+13+A))
      (by norm_num : (0:ℝ)≤2)).trans h₃
  refine ⟨H,hH,h₁,h₂,h₄,?_⟩
  have ht : (X:ℝ) ≤ H*H := by linarith only [h₂,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg H)]
  exact_mod_cast ht

lemma local_radius {A' : ℕ} (hx : 1 ≤ X) (hl : 1000000 ≤ log X)
    (hv : (X:ℝ) ≤ 2*H*(log X)^A') (hy : Y≤16*X) :
    ((16*(Y/64)+1:ℕ):ℝ) ≤ H*(log X)^(A'+1) := by
  have hi : ((16*(Y/64)+1:ℕ):ℝ) ≤ 5*X := by exact_mod_cast (show 16*(Y/64)+1≤5*X by omega)
  rw [pow_succ]
  have hp : 0 < log X := by linarith
  refine hi.trans ?_
  linarith only [hv,mul_le_mul_of_nonneg_left (show 10 ≤ log X by linarith)
    (show 0 ≤ (H:ℝ)*(log X)^A' by positivity)]

lemma step_big (hi : 64 ≤ i) (hY : Y=stepStart H i) :
    2*H ≤ Y/64 ∧ H ≤ Y := by
  have ht : 4*H*64 ≤ Y := (Nat.mul_le_mul_left _ hi).trans_eq hY.symm
  omega

lemma adjacent_log (hx : 0 < X) (hl : 1000000 ≤ log X) (hy : X ≤ Y*Y) :
    1 ≤ log Y ∧ log X ≤ (log Y)^2 := by
  have hp : (0:ℝ)<Y := by
    have h₀ : Y≠0 := by intro h;subst Y;simp at hy;omega
    positivity
  have hh : log X ≤ 2*log Y := by
    rw [two_mul,← Real.log_mul hp.ne' hp.ne']
    exact log_le_log (by positivity) (by exact_mod_cast hy)
  constructor <;> nlinarith

#print axioms subdivision
#print axioms adjacent_log
end
end Barycenter.Correlation


-- DOne
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


/-- At each sufficiently large integer Y, test only the one interval
[Y,Y+4⌊Y/64⌋). Its sieve level is allowed to vary with Y. -/
def SingleWindow : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, ∀ᶠ Y : ℕ in atTop, ∃ z : ℕ,
    2 ≤ z ∧ (z:ℝ) ≤ (log Y)^B ∧
      Uniform.small (place (theta-rough z) Y (Y/64)) (aim r (log Y))

/-- The original dyadic hypothesis with a polylogarithmic upper bound
on the common sieve level. -/
def PolyDyadic : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, ∃ δ : ℝ,
    2 ≤ z ∧ z^82 ≤ X/64 ∧ gain z ≤ 2*log X ∧ (z:ℝ) ≤ (log X)^B ∧
    0 ≤ δ ∧ δ*(log X)^r ≤ 1 ∧
    ∀ J : ℕ, 2*X ≤ 4*(J-X/64-1) → J ≤ 4*(2*X) →
      Uniform.small (liftAt theta J (X/64) - liftAt (rough z) J (X/64)) δ

lemma relax_small (hd : 0 ≤ δ) (he : δ ≤ η) (hs : Uniform.small f δ) :
    Uniform.small f η := by
  unfold Uniform.small at *
  exact hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd he _) (by positivity))

theorem single_of_poly (hs : PolyDyadic) : SingleWindow := by
  intro r
  obtain ⟨B,hB⟩ := hs r
  refine ⟨B,?_⟩
  filter_upwards [hB,eventually_ge_atTop (4:ℕ)] with X h hx
  obtain ⟨z,δ,hz,_,_,hu,hd,he,hs⟩ := h
  have hf := hs (X+X/64) (by omega) (by omega)
  rw [support_shift,Nat.add_sub_cancel] at hf
  have hp : 0 < log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  exact ⟨z,hz,hu,relax_small hd ((le_div_iff₀ (by positivity)).mpr he) hf⟩

lemma step_fit {D : ℕ}
    (hx : 20 ≤ X) (hl : 1000000 ≤ log X) (hH : 0<H)
    (hv : (X:ℝ) ≤ 2*H*(log X)^(b+6))
    (hh : slack r (log X) ≤ H) (hu : X ≤ H*H)
    (hi : 64 ≤ i) (hY : Y=stepStart H i) (hy : Y ≤ 16*X)
    (hZ : gain Z ≤ 2*log X) (hm : (log (16*X:ℕ))^D ≤ Z)
    (hs : ∃ z : ℕ, 2 ≤ z ∧ (z:ℝ) ≤ (log Y)^D ∧
      Uniform.small (place (theta-rough z) Y (Y/64))
        (aim (2*(b+6+1+10*r+16)) (log Y))) :
    ∃ z : ℕ, 2 ≤ z ∧ z ≤ Z ∧ Uniform.small (parcel (theta-rough z) H i) (aim r (log X)) := by
  obtain ⟨h₁,h₂⟩ := step_big hi hY
  have hp : 0 < log X := by linarith
  obtain ⟨hw,hw'⟩ := adjacent_log (by omega : 0<X) hl
    (hu.trans (Nat.mul_le_mul h₂ h₂))
  obtain ⟨z,hz,hb,hs⟩ := hs
  have hr : z ≤ Z := by
    have h₃ : log Y ≤ log (16*X:ℕ) := log_le_log
      (by exact_mod_cast (show 0<Y by omega)) (by exact_mod_cast hy)
    have h₄ := hb.trans ((pow_le_pow_left₀ (by linarith : 0 ≤ log Y) h₃ _).trans hm)
    exact_mod_cast h₄
  refine ⟨z,hz,hr,?_⟩
  rw [parcel,←hY]
  refine restrict_small hH h₁ (by linarith : 24 ≤ log X) hh (local_radius (by omega) hl hv hy)
    (by unfold aim;positivity) ?_ (fun n hn => balanced_limit hx ((gain_up hr).trans hZ) n (by omega)) hs
  unfold aim
  rw [pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hw' _)

#print axioms single_of_poly
#print axioms step_fit
end
end Barycenter.Correlation


-- DSingle
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


lemma fit_collection
    (hZ : 2 ≤ Z)
    (h : ∀ i : ℕ, 64 ≤ i → stepStart H i ≤ 16*X →
      ∃ z : ℕ, 2 ≤ z ∧ z ≤ Z ∧ Uniform.small (parcel (theta-rough z) H i) δ) :
    ∃ P : ℕ → ℕ, (∀ i, 2 ≤ P i ∧ P i ≤ Z) ∧ Fit X H P δ := by
  have hp (i : ℕ) : ∃ z : ℕ, (2 ≤ z ∧ z ≤ Z) ∧
      (64 ≤ i → stepStart H i ≤ 16*X → Uniform.small (parcel (theta-rough z) H i) δ) := by
    by_cases hn : 64 ≤ i ∧ stepStart H i ≤ 16*X
    · obtain ⟨z,hz,hu,hs⟩ := h i hn.1 hn.2
      exact ⟨z,⟨hz,hu⟩,fun _ _ => hs⟩
    exact ⟨Z,⟨hZ,le_rfl⟩,fun hi hu => False.elim (hn ⟨hi,hu⟩)⟩
  choose P hP using hp
  exact ⟨P,fun i => (hP i).1,fun i => (hP i).2⟩

theorem prime_of_single (hs : SingleWindow) : PrimeCancellation := by
  intro b
  let r := 4*b+20
  obtain ⟨D,hD⟩ := hs (2*(b+6+1+10*r+16))
  obtain ⟨Y₀,h₀⟩ := eventually_atTop.1 hD
  let c := b+D+5
  let R := precision (reach c)
  refine ⟨reach c,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (Y₀*Y₀),eventually_ge_atTop (20:ℕ),
    hg.eventually_ge_atTop 1000000,subdivision (b+6) r,level_exists R,precise_wave R]
    with X h₁ hx hl hH hZ hw
  change 1000000 ≤ log X at hl
  obtain ⟨H,hH,hu,hv,hh,ht⟩ := hH
  obtain ⟨Z,k,hk⟩ := hZ
  have hL := hk (16*X) (by omega) (by omega)
  have hZ' := (hw Z k hL).1
  have hR : (log (16*X:ℕ))^D ≤ Z :=
    (pow_le_pow_right₀ (by linarith [hL.2.1] : 1 ≤ log (16*X:ℕ))
      (show D ≤ 2*(R+6) by unfold R precision reach c;omega)).trans hL.2.2.1
  have hp : 0 < log X := by linarith
  have hfits (i : ℕ) (hi : 64 ≤ i) (hY : stepStart H i ≤ 16*X) :
      ∃ z : ℕ, 2 ≤ z ∧ z ≤ Z ∧ Uniform.small (parcel (theta-rough z) H i) (aim r (log X)) := by
    have h₂ : Y₀ ≤ H := by
      by_contra! h₄
      exact (Nat.not_lt_of_ge (h₁.trans ht)) (Nat.mul_self_lt_mul_self h₄)
    have h₃ := h₂.trans (step_big hi (rfl : stepStart H i = stepStart H i)).2
    exact step_fit hx hl hH hv hh ht hi rfl hY hZ' hR (h₀ _ h₃)
  obtain ⟨P,hP,hf⟩ := fit_collection (level_size hL).1 hfits
  exact pair_of_patches hx hH hl hu hv (by unfold aim;positivity)
    (by unfold aim r;rw [one_div,inv_mul_cancel₀ (by positivity)]) (by unfold c;omega)
    hZ' (two_minor (by omega : 16≤X) hl hZ' hL) hP hf

theorem fourth_of_single (hs : SingleWindow) : FourthCancellation :=
  fourth_of_prime (prime_of_single hs)

theorem fourth_of_poly (hs : PolyDyadic) : FourthCancellation :=
  fourth_of_single (single_of_poly hs)

#print axioms prime_of_single
#print axioms fourth_of_single
#print axioms fourth_of_poly
end
end Barycenter.Correlation


-- DReverse
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


/-- The converse works for every admissible Level at the chosen exponent.
The exponent may be required to exceed any prescribed threshold. -/
def LevelLong (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ b U : ℕ, ∃ A : ℕ, U ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ z k : ℕ,
    Level (16*X) z k A → ∃ E : Finset ℕ, Long (w z) X (X/64) ((log X)^b) E

lemma level_mangoldt (hs : PrimeCancellation) : LevelLong mob := by
  intro b U
  obtain ⟨a,ha⟩ := hs (2*b+1)
  let r := b+a+U
  refine ⟨precision (reach r),by unfold precision reach r;omega,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,cross_level (reach r),major_uniform (reach r),rough_minor_event r,
    tiny_event b,width_event b,hlog.eventually_ge_atTop 2,eventually_ge_atTop (11:ℕ)]
    with X h hc hm hf ht hw hl hx
  intro z k hk
  exact strip_model hx hl (level_size hk).1 hw.2 ht (show b≤r by unfold r;omega)
    (by unfold reach r;omega) (hm z k hk) (hc z k hk).2 h (hf z k hk)

lemma level_theta (hs : PrimeCancellation) : LevelLong (fun z => theta-rough z) := by
  intro b U
  obtain ⟨A,hA,hB⟩ := level_mangoldt hs (b+1) U
  refine ⟨A,hA,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hB,precise_wave A,power_event b,hg.eventually_ge_atTop 2,
    eventually_ge_atTop (11:ℕ)] with X hh hz hv hl hx
  change 2 ≤ log X at hl
  intro z k hk
  obtain ⟨E,hc⟩ := hh z k hk
  have hw := (hz z k hk).1
  have hp : 0 < log X := by linarith
  have hL := level_up hl (Nat.cast_nonneg (α:=ℝ) (X/64)) b
  refine ⟨E,?_,fun h he hE u hu => ?_⟩
  · exact hc.1.trans (hL.trans (half_le_self (by positivity)))
  have h₁ := prime_sum_cost hx (by omega : h≤X) hw hu
  rw [norm_sub_rev] at h₁
  have h₂ := (hc.2 h he hE u hu).trans hL
  have h₃ : 64*Real.sqrt X*(log X)^2 ≤ ((X/64:ℕ):ℝ)/((log X)^b)^2/2 := by
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith only [hv]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_halves _))

def LevelWindows : Prop :=
  ∀ r U : ℕ, ∃ A : ℕ, U ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ z k : ℕ,
    Level (16*X) z k A → ∀ J ≤ 8*X,
      Uniform.small (place (theta-rough z) (J-X/64) (X/64)) (aim r (log X))

theorem level_windows (hs : PrimeCancellation) : LevelWindows := by
  intro r U
  obtain ⟨A,hA,hB⟩ := level_theta hs (8*r+13) U
  refine ⟨A,hA,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hB,precise_wave A,log_event r,hg.eventually_ge_atTop 24,
    eventually_ge_atTop (11:ℕ)] with X hh hz hv hl hx
  intro z k hk a ha
  obtain ⟨E,hc⟩ := hh z k hk
  have hi := lift_of_long hx hl (by omega : 5*(X/64) ≤ X) ha
    (hz z k hk).1 hv hc
  rwa [support_shift] at hi

#print axioms level_theta
#print axioms level_windows
end
end Barycenter.Correlation


-- DCanonical
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


lemma level_cap {D : ℕ} (hx : 16 ≤ X) (hl : 2 ≤ log X)
    (hk : Level (16*X) z k D) : (z:ℝ) ≤ (log X)^(2*(2*(D+6)+2)) := by
  have hi : log (16*X:ℕ) ≤ (log X)^2 := (log_stretch hx).2.trans
    (by nlinarith)
  rw [pow_mul]
  exact hk.2.2.2.1.trans (pow_le_pow_left₀ (by linarith [hk.2.1]) hi _)

theorem poly_of_level (hs : LevelWindows) : PolyDyadic := by
  intro r
  obtain ⟨D,_,hd⟩ := hs r 0
  refine ⟨2*(2*(D+6)+2),?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hd,level_exists D,precise_wave D,eventually_ge_atTop (16:ℕ),
    hg.eventually_ge_atTop 2] with X hh hL hw hx hl
  change 2 ≤ log X at hl
  obtain ⟨z,k,hk⟩ := hL
  have hi := hk (16*X) (by omega) (by omega)
  obtain ⟨hz,hb,_⟩ := level_size hi
  have hp : 0 < log X := by linarith
  refine ⟨z,aim r (log X),hz,hb,(hw z k hi).1,level_cap hx hl hi,by unfold aim;positivity,
    by rw [aim,one_div,inv_mul_cancel₀ (by positivity)],fun J _ hj => ?_⟩
  rw [support_shift]
  exact hh z k hi J (by omega)

lemma compare_windows {d : ℕ}
    (hl : 1000000 ≤ log X) (hx : 20 ≤ X) (hA : 1 ≤ d) (hH : 0 < H)
    (hu : (H:ℝ)*(log X)^d ≤ X) (hv : (X:ℝ) ≤ 2*H*(log X)^d)
    (hh : slack r (log X) ≤ H)
    (hz : gain z ≤ 2*log X)
    (hw : ∀ J ≤ 8*(3*X), Uniform.small (place (theta-rough z) (J-3*X/64) (3*X/64))
      (aim (d+1+10*r+16) (log (3*X:ℕ)))) :
    OnWindows X H z (aim r (log X)) := by
  have hp : 1 ≤ log X := by linarith
  have ht : 128*H ≤ X := by
    have hk : 128 ≤ (log X)^d := (by linarith : 128≤log X).trans
      (le_self_pow₀ hp (by omega))
    have h₁ : (128:ℝ)*H ≤ X := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans hu
    exact_mod_cast h₁
  have h₂ : log X ≤ log (3*X:ℕ) :=
    log_le_log (by positivity) (by exact_mod_cast (show X ≤ 3*X by omega))
  have h₃ : 0 < log (3*X:ℕ) := by linarith
  intro J _ hj
  rw [support_shift]
  have hi := hw (J-H+3*X/64) (by omega)
  rw [Nat.add_sub_cancel] at hi
  refine restrict_small hH (by omega : 2*H≤3*X/64) (by linarith : 24≤log X)
    hh (local_radius (by omega) hl hv (by omega)) (by unfold aim;positivity) ?_
    (fun n hn => balanced_limit hx hz n (by omega)) hi
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h₂ _)

theorem windows_of_level (hs : LevelWindows) : PolyWindows := by
  intro d r hd
  obtain ⟨D,_,hD⟩ := hs (d+1+10*r+16) 0
  obtain ⟨X₀,h₀⟩ := eventually_atTop.1 hD
  refine ⟨2*(2*(D+6)+2),?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop X₀,level_exists D,precise_wave D,subdivision d r,
    eventually_ge_atTop (20:ℕ),hg.eventually_ge_atTop 1000000] with X h₁ hL hw hH hx hl
  change 1000000 ≤ log X at hl
  obtain ⟨H,hH,hu,hv,hh,_⟩ := hH
  obtain ⟨z,k,hk⟩ := hL
  have hi := hk (16*X) (by omega) (by omega)
  have hm := hk (16*(3*X)) (by omega) (by omega)
  have hz := (hw z k hi).1
  have hp : 0 < log X := by linarith
  refine ⟨H,z,aim r (log X),hH,hu,hv,hi.1,level_cap (by omega) (by linarith) hi,
    hz,by unfold aim;positivity,by rw [aim,one_div,inv_mul_cancel₀ (by positivity)],?_⟩
  exact compare_windows hl hx hd hH hu hv hh hz (h₀ (3*X) (by omega) z k hm)

#print axioms poly_of_level
#print axioms windows_of_level
end
end Barycenter.Correlation


-- DEquivalence
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


theorem level_iff_fourth : LevelWindows ↔ FourthCancellation :=
  ⟨fun h => fourth_of_poly (poly_of_level h),fun h => level_windows (fourth_iff_prime.mp h)⟩

theorem windows_iff_fourth : PolyWindows ↔ FourthCancellation :=
  ⟨fourth_of_windows,fun h => windows_of_level (level_iff_fourth.mpr h)⟩

theorem poly_iff_fourth : PolyDyadic ↔ FourthCancellation :=
  ⟨fourth_of_poly,fun h => poly_of_level (level_iff_fourth.mpr h)⟩

theorem single_iff_fourth : SingleWindow ↔ FourthCancellation :=
  ⟨fourth_of_single,fun h => single_of_poly (poly_iff_fourth.mpr h)⟩

theorem single_iff_windows : SingleWindow ↔ PolyWindows :=
  single_iff_fourth.trans windows_iff_fourth.symm

theorem dyadic_of_single (h : SingleWindow) : DyadicUniformity :=
  dyadic_of_fourth (fourth_of_single h)

#print axioms level_iff_fourth
#print axioms windows_iff_fourth
#print axioms poly_iff_fourth
#print axioms single_iff_fourth
#print axioms single_iff_windows
#print axioms dyadic_of_single

open BaryAverage PairWindow.Mean

theorem single_rows (h : SingleWindow) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) :=
  quantitative_rows (dyadic_of_single h) a b

theorem single_third (h : SingleWindow) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) :=
  one_third (dyadic_of_single h)

#print axioms single_rows
#print axioms single_third
end
end Barycenter.Correlation

