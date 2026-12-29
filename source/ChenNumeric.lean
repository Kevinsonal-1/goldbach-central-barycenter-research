-- Kernel-checked estimates for both sums by 730 separate prime intervals.
-- Partial result. Compile ChenSelect first.
import ChenSelect

-- ChenTally
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

def cnum (i : ℕ) := 250*(1496-i)
def co : ℕ := 77*2701
def den : ℕ := 20*25*2701
def deltaNum (i : ℕ) := 31*(cnum i-co)
def polyNum (i : ℕ) := 6*den^3 + 6*deltaNum i*den^2 + 3*(deltaNum i)^2*den + (deltaNum i)^3
def penDen (i : ℕ) := if cnum i ≤ co then 775*(1496-i)*10 else 2387*polyNum i
def penNum (i : ℕ) := if cnum i ≤ co then 2887*2701 else 2387*polyNum i + 500*6*den^3
def roundUp (x y : ℕ) := 10000000*x/y+1
def penFee (i : ℕ) := roundUp (10001*penNum i) (10000*i*penDen i)
def fuelFee (i : ℕ) := roundUp (10001*3*((1000-i)*5000+1)) (10000*10000*i*(1996-i))
def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tally f j + f (270+j)

set_option maxRecDepth 8000 in
theorem penalty_limit : tally penFee 730 ≤ 15910000 := by decide +kernel
set_option maxRecDepth 8000 in
theorem fuel_limit : tally fuelFee 730 ≤ 5750000 := by decide +kernel

lemma tally_as_sum (f : ℕ → ℕ) (j : ℕ) :
    ∑ i∈range j, ((f (270+i)):ℝ)/10000000 = (tally f j:ℝ)/10000000 := by
  induction j with
  | zero => simp [tally]
  | succ j ih => rw [sum_range_succ,ih,tally,Nat.cast_add,add_div]

lemma round_le {x y : ℕ} (hy : 0 < y) : (x:ℝ)/y ≤ (roundUp x y:ℝ)/10000000 := by
  have h : 10000000*x < roundUp x y*y := Nat.lt_div_mul_add hy |>.trans_le (by unfold roundUp;rw [add_mul,one_mul])
  rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm]
  exact_mod_cast h.le
end
end Barycenter.Chen

-- ChenMass
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

def Weight (n p : ℕ) := log p / (p:ℝ) / log n

structure BaseSize (n : ℕ) : Prop where
  big : 2 ≤ n
  bound : 2*mertensOneBound ≤ log n/10000

lemma BaseSize.pos (h : BaseSize n) : 0 < log n := log_pos (by exact_mod_cast h.big)

lemma BaseSize.weight (h : BaseSize n) {p : ℕ} (hp : p.Prime) : 0 ≤ Weight n p :=
  div_nonneg (div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)) h.pos.le

lemma approx1 {p : ℕ} (hp : 1 ≤ p) :
    |∑ r∈p.primesLE, log r / (r:ℝ) - log p| ≤ mertensOneBound := by
  simpa only [Nat.floor_natCast] using abs_mertens_one_sub_log_le
    (x:=(p:ℝ)) (by exact_mod_cast hp)

lemma mass_window (h : BaseSize n) (S : Finset ℕ) (a : ℕ) (A : ℝ)
    (ha : (a:ℝ) ≤ A)
    (hs : ∀ p∈S, p.Prime ∧ n^a < p ∧ log p ≤ A*log n) :
    ∑ p∈S, Weight n p ≤ A-a+1/10000 := by
  have hb := h.big
  have hl := h.pos
  have hn : 1 ≤ n^a := one_le_pow₀ (by omega)
  rcases S.eq_empty_or_nonempty with e|e
  · rw [e,sum_empty];linarith
  let m := S.max' e
  have hm := hs m (S.max'_mem e)
  have hm' := hm.2.1
  have hsub : S ⊆ band (n^a) m := by
    intro p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨S.le_max' p hp,(hs p hp).1⟩,
      fun he => (hs p hp).2.1.not_ge (Nat.mem_primesLE.mp he).1⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => h.weight (band_pure _ _ p hp))).trans ?_
  unfold Weight band
  rw [← sum_div,div_le_iff₀ hl,Finset.sum_sdiff_eq_sub (Nat.primesLE_mono hm'.le)]
  have h₀ := (abs_le.mp (approx1 hn)).1
  rw [Nat.cast_pow,Real.log_pow] at h₀
  linarith only [h₀,hm.2.2,(abs_le.mp (approx1 (hn.trans hm'.le))).2,h.bound]

lemma mass_outer (h : BaseSize n) (a : ℕ) :
    ∑ p∈band (n^a) (n^(a+1)), Weight n p ≤ 10001/10000 := by
  have hb := h.big
  have h₀ := mass_window h (band (n^a) (n^(a+1))) a ((a:ℝ)+1) (by linarith)
  refine le_trans (h₀ ?_) (by linarith)
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₃⟩ := Nat.mem_primesLE.mp h₁
  refine ⟨h₃,lt_of_not_ge (fun hh => h₂ (Nat.mem_primesLE.mpr ⟨hh,h₃⟩)),?_⟩
  have hh := h₃.pos
  have hx := log_le_log (by positivity : 0 < (p:ℝ)) (by exact_mod_cast h₁ : (p:ℝ) ≤ (n:ℝ)^(a+1))
  simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using hx
end
end Barycenter.Chen

-- ChenSlice
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

def slice (n i : ℕ) := band (n^i) (n^(i+1))

lemma BaseSize.slice_info (h : BaseSize n) {p : ℕ} (hp : p ∈ slice n i) :
    p.Prime ∧ (i:ℝ)*log n ≤ log p ∧ log p ≤ (i+1:ℝ)*log n := by
  have hb := h.big
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₃⟩ := Nat.mem_primesLE.mp h₁
  have h₄ : n^i < p := lt_of_not_ge (fun hh => h₂ (Nat.mem_primesLE.mpr ⟨hh,h₃⟩))
  have hh := h₃.pos
  have hx := log_le_log (by positivity : 0 < (p:ℝ)) (by exact_mod_cast h₁ : (p:ℝ) ≤ (n:ℝ)^(i+1))
  have hy := log_le_log (by positivity : 0 < (n:ℝ)^i) (by exact_mod_cast h₄.le : (n:ℝ)^i ≤ p)
  exact ⟨h₃,by rwa [Real.log_pow] at hy,by simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using hx⟩

lemma sliced (h : BaseSize n) (f : ℕ → ℝ) (a j : ℕ) :
    ∑ p∈band (n^a) (n^(a+j)), f p = ∑ i∈range j,∑ p∈slice n (a+i), f p := by
  have hb := h.big
  induction j with
  | zero => simp [band]
  | succ j ih =>
    unfold slice at *
    rw [sum_range_succ,← ih,← sum_union (consecutive (n^a) (n^(a+j)) (n^(a+j+1)))]
    have hx := Nat.primesLE_mono (Nat.pow_le_pow_right (by omega : 0 < n)
      (by omega : a ≤ a+j))
    have hy := Nat.primesLE_mono (Nat.pow_le_pow_right (by omega : 0 < n)
      (by omega : a+j ≤ a+j+1))
    congr 1
    unfold band
    rw [← add_assoc]
    ext p
    simp only [mem_union,Finset.mem_sdiff]
    have h₁ : p ∈ (n^a).primesLE → p ∈ (n^(a+j)).primesLE := fun hh => hx hh
    have h₂ : p ∈ (n^(a+j)).primesLE → p ∈ (n^(a+j+1)).primesLE := fun hh => hy hh
    tauto

lemma whole_fee (h : BaseSize n) (f : ℕ → ℝ) (fee : ℕ → ℕ)
    (hm : ∀ i : ℕ, 270 ≤ i → i < 1000 →
       ∃ L : ℝ, 0 ≤ L ∧ L*(10001/10000) ≤ (fee i:ℝ)/10000000 ∧
          ∀ p∈slice n i, f p ≤ L * Weight n p) :
    ∑ p∈band (n^270) (n^1000), f p ≤ (tally fee 730:ℝ)/10000000 := by
  rw [sliced h f 270 730,← tally_as_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨L,hL,h₁,h₂⟩ := hm (270+i) (by omega) (by have := mem_range.mp hi;omega)
  refine (sum_le_sum h₂).trans (le_trans ?_ h₁)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mass_outer h _) hL
end
end Barycenter.Chen

-- ChenTaylor
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

def sieveArg (i : ℕ) := (1496-(i:ℝ))*10/2701

lemma pos_den (hi : i < 1000) : 0 < penDen i := by
  unfold penDen
  have hh : 0 < 1496-i := by omega
  split
  · positivity
  unfold polyNum den
  positivity

lemma mini_taylor (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    6*y^3+6*x*y^2+3*x^2*y+x^3 ≤ 6*y^3*exp (x/y) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ x/y by positivity) 4
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  norm_num [Finset.sum_range_succ,Nat.factorial]
  field_simp
  exact le_of_eq (by ring)

lemma upper_taylor (i : ℕ) :
    (polyNum i:ℝ) ≤ (6*den^3:ℝ)*exp ((deltaNum i:ℝ)/den) := by
  unfold polyNum
  push_cast
  exact mini_taylor _ _ (by positivity) (by norm_num [den])

lemma exact_pen (hi : i < 1000) :
    1+up (sieveArg i) ≤ (penNum i:ℝ)/penDen i := by
  have hn : i ≤ 1496 := by omega
  have ha : (i:ℝ) < 1000 := by exact_mod_cast hi
  have hx : cnum i ≤ co ↔ sieveArg i ≤ T := by
    rw [← Nat.cast_le (α:=ℝ)]
    unfold cnum co sieveArg T d
    push_cast [Nat.cast_sub hn]
    constructor <;> intro h <;> linarith
  by_cases he : cnum i ≤ co
  · rw [up,ite_eq_left (hx.mp he),add_sub_cancel,penNum,penDen,ite_eq_left he,ite_eq_left he]
    unfold K T d k sieveArg
    push_cast [Nat.cast_sub hn]
    have hp : 0 < 1496-(i:ℝ) := by linarith
    field_simp
    exact le_of_eq (by ring)
  have h₀ : (deltaNum i:ℝ)/den = k*(sieveArg i-T) := by
    have h₁ := (lt_of_not_ge he).le
    unfold deltaNum
    rw [Nat.cast_mul,Nat.cast_sub h₁]
    unfold cnum co den k sieveArg T d
    push_cast [Nat.cast_sub hn]
    ring
  have hp : 0 < (polyNum i:ℝ) := by unfold polyNum den; positivity
  have ht := upper_taylor i
  rw [h₀] at ht
  rw [up,ite_eq_right (mt hx.mpr he),show k*(T-sieveArg i)= -(k*(sieveArg i-T)) by ring,
    Real.exp_neg,penNum,penDen,ite_eq_right he,ite_eq_right he]
  rw [show k*T=2387/500 by norm_num [k,T,d]]
  generalize exp (k*(sieveArg i-T)) = ee at ht ⊢
  have hee : 0 < ee := pos_of_mul_pos_right (hp.trans_le ht) (by positivity)
  push_cast
  field_simp
  linarith only [ht]
end
end Barycenter.Chen

-- ChenPenalty
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

def farg (n p : ℕ) := (1497-log p/log n)*10/2701

lemma up_dec {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : up y ≤ up x := by
  have ht := tp
  have hk := kp
  have hh := Kp
  unfold up
  by_cases hy : y ≤ T
  · rw [ite_eq_left hy,ite_eq_left (h.trans hy)]
    gcongr
  rw [ite_eq_right hy]
  by_cases hx' : x ≤ T
  · rw [ite_eq_left hx']
    have he := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith : T-y≤0))
    refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ k*T)).trans ?_
    refine le_trans ?_ (show K/T-1 ≤ K/x-1 by gcongr)
    norm_num [K,T,k,d]
  rw [ite_eq_right hx']
  gcongr

lemma pen_step (h : BaseSize n) (hi : 270 ≤ i) (hi' : i < 1000) {p : ℕ}
    (hp : p∈slice n i) :
    (1+up (farg n p))/(p:ℝ) ≤ (penNum i:ℝ)/(i*penDen i)*Weight n p := by
  have hl := h.pos
  have hx : (i:ℝ) < 1000 := by exact_mod_cast hi'
  have hy : 0 < (i:ℝ) := by positivity
  have hz := pos_den hi'
  obtain ⟨h₀,h₁,h₂⟩ := h.slice_info hp
  have hh : sieveArg i ≤ farg n p := by
    unfold farg sieveArg
    linarith only [(div_le_iff₀ hl).mpr h₂]
  have hu := up_dec (by unfold sieveArg;linarith only [hx] : 0 < sieveArg i) hh
  have hpp := h₀.pos
  refine (div_le_div_of_nonneg_right ((add_le_add_right hu _).trans (exact_pen hi'))
    (by positivity : 0 ≤ (p:ℝ))).trans ?_
  unfold Weight
  field_simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)

theorem penalty_bound (h : BaseSize n) :
    ∑ p∈band (n^270) (n^1000),(1+up (farg n p))/(p:ℝ) ≤ 1591/1000 := by
  have ht : (tally penFee 730:ℝ) ≤ 15910000 := by exact_mod_cast penalty_limit
  refine (whole_fee h _ penFee ?_).trans (by linarith only [ht])
  intro i hi hi'
  refine ⟨(penNum i:ℝ)/(i*penDen i),by positivity,?_,fun _ hp => pen_step h hi hi' hp⟩
  have hh := pos_den hi'
  have hi₀ : 0 < i := by omega
  refine le_trans ?_ (round_le (x:=10001*penNum i) (y:=10000*i*penDen i) (by positivity))
  push_cast
  field_simp
  exact le_of_eq (by ring)
end
end Barycenter.Chen

-- ChenFuelGeom
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

def qs (t n p : ℕ) := (band (n^1000) (20*t)).filter fun q => p*q^2 ≤ 20*t
def fuelAt (t n p : ℕ) := ∑ q∈qs t n p,ratio t (p,q)/(factor (p,q):ℝ)

lemma fuel_as_sum (t n : ℕ) :
    fuel (region t (n^270) (n^1000)) (ratio t) =
      ∑ p∈band (n^270) (n^1000), fuelAt t n p := by
  unfold fuel region fuelAt qs
  rw [sum_filter,sum_product]
  exact sum_congr rfl fun _ _ => by rw [sum_filter]

lemma fuel_geom {i v : ℝ} (hv : 1000 ≤ v) (ht : 2*v ≤ 3000-i) :
    1000*(1996-i) ≤ v*(2997-i-v) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ht),sq_nonneg (v-1002)]

lemma qs_info (h : BaseSize n) (hc : 20*t < n^3000)
    {p q : ℕ} (hp : p∈slice n i) (hq : q∈qs t n p) :
    q.Prime ∧ n^1000 < q ∧ 1000*log n ≤ log q ∧ log q ≤ ((3000-(i:ℝ))/2)*log n := by
  have hb := h.big
  obtain ⟨h₁,h₂,_⟩ := h.slice_info hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  have h₃ := band_pure _ _ q hq
  have h₄ : n^1000 < q := lt_of_not_ge fun hh => (mem_sdiff.mp hq).2
    (Nat.mem_primesLE.mpr ⟨hh,h₃⟩)
  have pp := h₁.pos
  have qp := h₃.pos
  have hx := log_le_log (by positivity : 0 < (p:ℝ)*q^2)
    (by exact_mod_cast hq'.trans hc.le : (p:ℝ)*q^2 ≤ (n:ℝ)^3000)
  have hy := log_le_log (by positivity : 0 < (n:ℝ)^1000)
    (by exact_mod_cast h₄.le : (n:ℝ)^1000 ≤ q)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hx
  rw [Real.log_pow] at hy
  norm_num at hx hy
  exact ⟨h₃,h₄,hy,by linarith only [hx,h₂]⟩

lemma fuel_real {i P Q T U L : ℝ} (hi : 270 ≤ i) (hi' : i < 1000)
    (hl : 0 < L) (hp : i*L ≤ P) (hp' : P ≤ (i+1)*L) (hq : 1000*L ≤ Q)
    (hq' : Q ≤ (3000-i)/2*L) (ht : 2998*L ≤ T) (hu : U ≤ 3000*L) :
    U/(T-(P+Q)) ≤ 3/(i*(1996-i)) * (P/L) * (Q/L) := by
  have hw : 0 < T-(P+Q) := by
    linarith only [ht,hp',hq',mul_lt_mul_of_pos_right hi' hl,hl]
  have hi₀ : 0 < i := by linarith
  have h₀ : 0 < 1996-i := by linarith
  have hx := fuel_geom (i:=i) (v:=Q/L) ((le_div_iff₀ hl).mpr hq)
    (by rw [← mul_div_assoc,div_le_iff₀ hl];linarith only [hq'])
  have he : 1000*(1996-i)*L^2 ≤ Q*(T-(P+Q)) := by
    field_simp at hx
    have hh : 0 < Q := by linarith
    linarith only [hx,mul_le_mul_of_nonneg_left ht hh.le,mul_le_mul_of_nonneg_left hp' hh.le]
  refine (div_le_div_of_nonneg_right hu hw.le).trans ?_
  have hh : 0 < P := lt_of_lt_of_le (by positivity) hp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hh.le,
    mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1000*(1996-i)*L^2)]
end
end Barycenter.Chen

-- ChenFuelLimit
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open AnalyticNumberTheory.PrimeDistribution
variable {n i : ℕ}

lemma ratio_fee (h : BaseSize n) (ht : n^2998 ≤ t) (hc : 20*t < n^3000)
    (hi : 270 ≤ i) (hi' : i < 1000) {p q : ℕ}
    (hp : p∈slice n i) (hq : q∈qs t n p) :
    ratio t (p,q)/(factor (p,q):ℝ) ≤
      3/((i:ℝ)*(1996-i))*Weight n p*Weight n q := by
  have hb := h.big
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  obtain ⟨h₁,h₂,h₃⟩ := h.slice_info hp
  obtain ⟨h₄,_,h₅,h₆⟩ := qs_info h hc hp hq
  have pp := h₁.pos
  have qp := h₄.pos
  have hs := log_le_log (by positivity : 0 < (n:ℝ)^2998) (by exact_mod_cast ht : (n:ℝ)^2998 ≤ t)
  have hu := log_le_log (by positivity : 0 < 20*(t:ℝ)) (by exact_mod_cast hc.le : 20*(t:ℝ) ≤ (n:ℝ)^3000)
  rw [Real.log_pow] at hs hu
  norm_num at hs hu
  have hh := fuel_real (by exact_mod_cast hi : 270 ≤ (i:ℝ)) (by exact_mod_cast hi')
    h.pos h₂ h₃ h₅ h₆ hs hu
  simp only [ratio,factor,Nat.cast_mul,Weight]
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity : (p:ℝ) ≠ 0) (by positivity : (q:ℝ) ≠ 0)]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (p:ℝ)*q)).trans_eq ?_
  ring

def fuelCoeff (x : ℝ) := 3/(x*(1996-x))*((1000-x)/2+1/10000)
lemma inner_fee (h : BaseSize n) (ht : n^2998 ≤ t) (hc : 20*t < n^3000)
    (hi : 270 ≤ i) (hi' : i < 1000) {p : ℕ} (hp : p∈slice n i) :
    fuelAt t n p ≤ fuelCoeff i * Weight n p := by
  have hx : (i:ℝ) < 1000 := by exact_mod_cast hi'
  have hx' : 0 < 1996-(i:ℝ) := by linarith
  have hl := mass_window h (qs t n p) 1000 ((3000-(i:ℝ))/2) (by norm_num;linarith)
    (fun q hq => by
      obtain ⟨h₁,h₂,_,h₃⟩ := qs_info h hc hp hq
      exact ⟨h₁,h₂,h₃⟩)
  unfold fuelAt
  refine (sum_le_sum fun q hq => ratio_fee h ht hc hi hi' hp hq).trans ?_
  rw [← mul_sum]
  have hw := h.weight (h.slice_info hp).1
  refine (mul_le_mul_of_nonneg_left hl (by positivity :
    0 ≤ 3/((i:ℝ)*(1996-i))*Weight n p)).trans_eq ?_
  unfold fuelCoeff
  push_cast
  ring

theorem fuel_bound (h : BaseSize n) (ht : n^2998 ≤ t) (hc : 20*t < n^3000) :
    fuel (region t (n^270) (n^1000)) (ratio t) ≤ 575/1000 := by
  rw [fuel_as_sum]
  have hh : (tally fuelFee 730:ℝ) ≤ 5750000 := by exact_mod_cast fuel_limit
  refine (whole_fee h _ fuelFee ?_).trans (by linarith only [hh])
  intro i hi hi'
  have hp : 0 < i := by omega
  have hi₀ : i ≤ 1000 := hi'.le
  have hi₁ : i ≤ 1996 := by omega
  have hx : (i:ℝ) < 1000 := by exact_mod_cast hi'
  have hx' : 0 < 1996-(i:ℝ) := by linarith
  have hy : 0 < 1000-(i:ℝ) := by linarith
  refine ⟨fuelCoeff i,by unfold fuelCoeff;positivity,?_,fun _ hh => inner_fee h ht hc hi hi' hh⟩
  have hz : 0 < 1996-i := by omega
  refine le_trans ?_ (round_le (x:=10001*3*((1000-i)*5000+1))
    (y:=10000*10000*i*(1996-i)) (by positivity))
  unfold fuelCoeff
  push_cast [Nat.cast_sub hi₀,Nat.cast_sub hi₁]
  field_simp
  exact le_of_eq (by ring)
end
end Barycenter.Chen
#print axioms Barycenter.Chen.penalty_limit
#print axioms Barycenter.Chen.fuel_limit
#print axioms Barycenter.Chen.mass_window
#print axioms Barycenter.Chen.whole_fee
#print axioms Barycenter.Chen.exact_pen
#print axioms Barycenter.Chen.penalty_bound
#print axioms Barycenter.Chen.fuel_real
#print axioms Barycenter.Chen.fuel_bound
