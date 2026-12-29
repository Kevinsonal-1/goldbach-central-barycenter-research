-- Partial result, unconditional after import FourthTwo.
-- Adapts ../barycenter/ChenSwitch.lean, ChenBoard2.lean, ChenSelect.lean and ../barycenter-paths/RichThree.lean.
-- Explicit constant at fourth logarithmic power via the third Mertens theorem and a weighted diagonal cost.
import FourthTwo

-- ManyDensity
namespace Barycenter.AbundantTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

open AnalyticNumberTheory.PrimeDistribution
open scoped Topology

def scale (b : ℕ) := log b * localDensity b.primesLE

def mu := exp (-eulerMascheroniConstant)

lemma mu_pos : 0 < mu := exp_pos _

lemma scale_bounds : ∀ᶠ b : ℕ in atTop,
    (3/4)*mu ≤ scale b ∧ scale b ≤ (3/2)*mu ∧ scale b ≤ 1 := by
  have ht : Tendsto scale atTop (𝓝 mu) := by
    refine (mertens_third_theorem_tendsto.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
    filter_upwards with b
    simp only [Function.comp_apply,Nat.floor_natCast,scale,localDensity]
  have hlo : (3/4)*mu < mu := by linarith [mu_pos]
  have hhi : mu < (3/2)*mu := by linarith [mu_pos]
  have h1 : mu < 1 := exp_lt_one_iff.mpr (by linarith [one_half_lt_eulerMascheroniConstant])
  filter_upwards [ht.eventually (lt_mem_nhds hlo),ht.eventually (gt_mem_nhds hhi),
    ht.eventually (gt_mem_nhds h1)] with b h₀ h₁ h₂
  exact ⟨h₀.le,h₁.le,h₂.le⟩

lemma compare_density (hv : 16 ≤ v) (hvz : v ≤ z) (hzt : z ≤ t)
    (hu : scale v ≤ (3/2)*mu) (hl : (3/4)*mu ≤ scale z) :
    log v ≤ 2*log t*localDensity (band v z) := by
  have hv' : 0 < log v := log_pos (by exact_mod_cast (show 1 < v by omega))
  have hz' : 0 < z := by omega
  have ht := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hzt : (z:ℝ) ≤ t)
  have he : localDensity z.primesLE = localDensity (band v z)*localDensity v.primesLE :=
    (prod_sdiff (Nat.primesLE_mono hvz)).symm
  have hh : scale z*log v = log z*localDensity (band v z)*scale v := by
    unfold scale
    rw [he]
    ring
  have h₁ := mul_le_mul_of_nonneg_right hl hv'.le
  rw [hh] at h₁
  have hs := real_density (band v z)
  have hvp := (density_unit v).1
  have hvu : 0 ≤ scale v := mul_nonneg hv'.le hvp
  have h₂ := h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right ht hs) hu hvu
    (mul_nonneg (log_natCast_nonneg _) hs))
  apply le_of_mul_le_mul_left _ mu_pos
  linarith only [h₂]

lemma base_log {k : ℕ} (hl : Triple.Level t b k (Ac a+1))
    (h : (log t)^(B a) ≤ (v:ℝ)) :
    log b ≤ 1200*log v := by
  have hb := hl.1
  have hp : 1 ≤ log t := by linarith [hl.2.1]
  have he : (b:ℝ) ≤ (v:ℝ)^1200 := by
    have h₁ := pow_le_pow_right₀ hp (show 2*(Ac a+1+6)+2 ≤ B a*1200 by unfold Ac Jc B;omega)
    rw [pow_mul] at h₁
    exact hl.2.2.2.1.trans (h₁.trans (pow_le_pow_left₀ (by positivity) h _))
  have hh := log_le_log (by positivity) he
  rwa [Real.log_pow,show ((1200:ℕ):ℝ)=1200 by norm_num] at hh

#print axioms scale_bounds
#print axioms compare_density
#print axioms base_log
end
end Barycenter.AbundantTwo


-- ManySelect
namespace Barycenter.AbundantTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}
open Eight
lemma select_many (hI : Five.Input3) (a N : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ n v b j : ℕ,
    Sizes t a (n^270) (n^1000) v b (n^1498) (v^142) (n^1497) j (n^1000) ∧
    Five.Range3 (n^1498) ∧ log b ≤ 1200*log v ∧ N ≤ v ∧ v ≤ n ∧ n^2998 ≤ t ∧ 20*t < n^3000 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((level_exists (B a)).and ((hg.eventually_ge_atTop 6000).and
    ((Twin.slow (2*(2*(Ac a+1+6)+2))).and (eventually_ge_atTop (2^2998)))))
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hI
  filter_upwards [get_wide (Ac a),choose_base (max W R₀),hg.eventually_ge_atTop (N:ℝ),
    large_eventually,eventually_ge_atTop (400^4)] with t h₁ h₂ h₃ h₄ h₅
  change (N:ℝ) ≤ log t at h₃
  obtain ⟨b,l,hwide,hb⟩ := h₁
  obtain ⟨n,hn,hn',hs,ht⟩ := h₂
  obtain ⟨⟨v,j,hv⟩,hl,hslow,hbig⟩ := hW n ((le_max_left _ _).trans hn)
  have h := hv n le_rfl (by omega)
  change 6000 ≤ log n at hl
  have hl' := hb.2.1
  have hlog : 1 ≤ log t := by linarith only [hl']
  have hp : 1 ≤ log n := by linarith only [hl]
  have hn₁ : n^1498 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 1498≤2998)).trans hs
  have hn₂ : n ≤ n^1498 := Nat.le_self_pow (by decide) _
  have hn₃ : log n ≤ log t :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn₂.trans hn₁)
  have hx : log t ≤ (log n)^2 := log_cross hn' ht (by omega) (by norm_num;linarith only [hl])
  have hv₁ := h.1
  have hv₂ : ((v^142:ℕ):ℝ) ≤ (log t)^(Jc a) := by
    rw [Jc,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (h.2.2.2.1.trans (pow_le_pow_left₀ (by linarith only [hp]) hn₃ _)) _
  have hv₃ : v^142 ≤ b := by
    have he : Jc a ≤ 2*(Ac a+1+6) := by unfold Ac;omega
    exact_mod_cast hv₂.trans ((pow_le_pow_right₀ hlog he).trans hb.2.2.1)
  have hv₄ : v ≤ n := (Nat.le_self_pow (by omega : j+200 ≠ 0) v).trans h.2.2.2.2.2
  have hv₅ : v^j ≤ n := (Nat.pow_le_pow_right (by omega) (by omega : j ≤ j+200)).trans h.2.2.2.2.2
  have hc : 20*t < n^3000 := cap_aux8 hn' hbig ht
  have hm : v^j*n^1497 ≤ n^1498 :=
    (Nat.mul_le_mul_right _ hv₅).trans_eq (pow_succ' n 1497).symm
  have hlow : (log t)^(B a) ≤ (v:ℝ) := (pow_le_pow_left₀ (by linarith only [hlog]) hx (B a)).trans
      (by rw [← pow_mul];exact (pow_le_pow_right₀ hp (by omega : 2*B a ≤ 2*(B a+6))).trans h.2.2.1)
  have he := pow_le_pow_right₀ hlog (by unfold B;omega : 1 ≤ B a)
  rw [pow_one] at he
  have hbn : b ≤ n := by
    rw [pow_mul] at hslow
    exact_mod_cast hb.2.2.2.1.trans ((pow_le_pow_left₀ (by linarith only [hlog]) hx _).trans hslow)
  refine ⟨n,v,b,j,⟨h₄,h₅,hv₁,(Nat.le_self_pow (by decide : (142:ℕ) ≠ 0) v).trans hv₃,
    hbn.trans (Nat.le_self_pow (by decide) _),Nat.pow_le_pow_right (by omega) (by decide),le_rfl,
    Nat.pow_le_pow_right (by omega) (by decide),hn₁,hlow,hv₂,tail_unit h,le_rfl,
    hbn.trans (hn₂.trans hn₁),base_fits hn' hs hbn hv₃,hm,?_,?_,hwide⟩,
    hR₀ _ (((le_max_right _ _).trans hn).trans hn₂),base_log hb hlow,by exact_mod_cast h₃.trans (he.trans hlow),
    hv₄,hs,hc⟩
  · refine (Nat.mul_le_mul_right ((n^1498)^2) (Nat.pow_le_pow_left hv₄ 2)).trans ?_
    rw [← pow_mul n 1498,← pow_add]
    exact hs.trans (Nat.le_mul_of_pos_left _ (by decide : 0<100))
  · rw [← pow_mul];exact hc

#print axioms select_many
end
end Barycenter.AbundantTwo


-- ManyLocal
namespace Barycenter.AbundantTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

def seats (m y w : ℕ) := (range m).filter fun q =>
  ∃ r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧
    Rough w.primesLE (m-r) ∧ (m-r).primeFactorsList.length ≤ 2

def tickets (t m y : ℕ) := (range m).filter fun q =>
  ∃ r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Strict2 t (m-r)

lemma turn (ht : t < (w+1)^12) : seats m y w ⊆ tickets t m y := by
  intro q h
  obtain ⟨hm,r,hq,hr,hr',hd,hc,he,hp,hs⟩ := mem_filter.mp h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  exact mem_filter.mpr ⟨hm,r,hq,hr,hr',hd,hc,he,hp.1,hs,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩

def allowance (t : ℕ) : ℝ := (t:ℝ)/(10^12*(log t)^4)

def rich (t m y : ℕ) : Prop := allowance t < ((tickets t m y).card:ℝ)+1

lemma not_rich {t m y w : ℕ} (ht : t < (w+1)^12) (h : ¬rich t m y) :
    ((seats m y w).card:ℝ)+1 ≤ allowance t :=
  (add_le_add_left (Nat.cast_le.mpr (card_le_card (turn ht))) 1).trans (le_of_not_gt h)




lemma seat_defect (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (ht : 20*t < w^3) (hn : i∉seats m y z)
    (he : i≠y/2) (hf : trueW A m y i ≠ 0) (hh : validHit y (m+i) z.primesLE ∅) :
    (2:ℝ) ≤ (∑ p∈band z w,test (validHit y (m+i) z.primesLE {p})) +
      2*(∑ p∈band z w,test (validHit y (m+i) ∅ {p*p})) + test (tripleProduct z w (m-(y-i))) := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  have hd (p : ℕ) (hp : p ∣ m-(y-i)) : m+i ≡ y [MOD p] :=
    ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
      (by rwa [show m+i-y=m-(y-i) by omega])).symm
  have hv (p : ℕ) (hp : p ∣ m-(y-i)) : validHit y (m+i) z.primesLE {p} := ⟨hh.1,by simp [hd p hp]⟩
  have hu : Rough z.primesLE (m-(y-i)) := ⟨hl,fun p hp hv => hh.1 p hp (hd p hv)⟩
  have hlo : 2 < (m-(y-i)).primeFactorsList.length := by
    by_contra! hs
    apply hn
    unfold trueW at hf
    obtain ⟨ha,h₃⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr hm,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
      prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
        by omega,hc,by omega,hu,hs⟩
  have ht' := ((Nat.sub_le m (y-i)).trans h.2.2.1).trans_lt ht
  have hs := mul_nonneg (by norm_num : (0:ℝ)≤2)
    (sum_nonneg (s:=band z w) (fun p _ => test_pos (validHit y (m+i) ∅ {p*p})))
  rcases detect hu ht' hlo with ⟨p,hp,hd'⟩|⟨p,hp,q,hq,hne,dp,dq⟩|⟨⟨p,hp,dp⟩,htt⟩
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => test_pos _) ?_)
      (test_pos _)
    have h₀ : validHit y (m+i) ∅ {p*p} := by simp [validHit,hd _ hd']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun l => test (validHit y (m+i) ∅ {l*l})) (fun _ _ => test_pos _) hp) (by norm_num : (0:ℝ)≤2))
    rw [test,ite_eq_left h₀,mul_one]
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (two_test _ p q hp hq hne (hv p dp) (hv q dq)) hs) (test_pos _)
  have hw := single_le_sum (f:=fun l => test (validHit y (m+i) z.primesLE {l}))
    (fun _ _ => test_pos _) hp
  rw [test,ite_eq_left (hv p dp)] at hw
  rw [show test (tripleProduct z w (m-(y-i)))=1 from ite_eq_left htt]
  linarith only [hw,hs]

def cost (t A : ℕ) := (localDensity A.primesLE*(4*log t))^3

lemma sharp_weight (ht : 16 ≤ t) (A : ℕ) :
    small (whole t) (pwgt A) (localDensity A.primesLE*(4*log t)) := by
  intro i hi
  have hh := psmall ht 0 i hi
  have he : Nat.primesLE 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
    have := hp.two_le
    omega
  simp only [pwgt,he,localDensity,prod_empty,Complex.ofReal_one,one_mul] at hh
  rw [pwgt,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_unit A).1]
  exact mul_le_mul_of_nonneg_left hh (density_unit A).1

theorem seat_row (h : Triple.box t u m y) (ht : 20*t < w^3) (hn : ((seats m y z).card:ℝ)+1 ≤ allowance t)
    (A : ℕ) : signed (trueMass u t m y A) z.primesLE (band z w) ≤
      2*cost t A*allowance t + 2*repeats (trueMass u t m y A) z w + defectSum u t m y A z w := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by have := h.1;omega) : (1:ℝ) ≤ t)
  have hunit := (density_unit A).1
  have hn' : 0 ≤ cost t A := by unfold cost;positivity
  let D := insert (y/2) (seats m y z)
  have hD : (D.card:ℝ) ≤ allowance t := by
    refine le_trans ?_ hn
    exact_mod_cast (card_insert_le (y/2) (seats m y z))
  have hd : (∑ i∈Triple.segment t u,if i∈D then 2*cost t A else 0) ≤
      2*cost t A*allowance t := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ hD
    exact Nat.cast_le.mpr (card_le_card (fun i hi => (mem_filter.mp hi).2))
  refine le_trans ?_ (add_le_add_left (add_le_add_left hd _) _)
  simp only [signed,repeats,trueMass,measured,empty_union,defectSum]
  conv_lhs =>
    rhs
    rw [sum_comm]
  conv_rhs =>
    lhs
    rhs
    rhs
    rw [sum_comm]
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum,← mul_sum]
  have hh' : 0 ≤ trueW A m y i := by unfold trueW;positivity
  have hpos (S : SetN) (f : ℕ → ℕ) : 0 ≤ trueW A m y i *
      ∑ l∈band z w,test (validHit y (m+i) S {f l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => test_pos _)
  have ha := hpos z.primesLE id
  have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hpos ∅ (fun l => l*l))
  have hc := mul_nonneg hh' (test_pos (tripleProduct z w (m-(y-i))))
  by_cases hh : validHit y (m+i) z.primesLE ∅
  · rw [show test (validHit y (m+i) z.primesLE ∅)=1 from ite_eq_left hh,mul_one]
    split
    next =>
      refine (sub_le_self _ ha).trans (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hb) hc)
      obtain ⟨h₁,_,_,_,h₂,h₃,_⟩ := inside h hi
      have hs := sharp_weight h.1 A
      unfold trueW cost
      rw [pow_succ,pow_two]
      exact mul_le_mul (mul_le_mul (hs _ h₁) (hs _ h₂) (norm_nonneg _) (by positivity))
        (hs _ h₃) (norm_nonneg _) (by positivity)
    next he =>
      by_cases hf : trueW A m y i=0
      · simp [hf]
      have hn' := not_or.mp (mt mem_insert.mpr he)
      have hδ := mul_le_mul_of_nonneg_left (seat_defect h hi ht hn'.2 hn'.1 hf hh) hh'
      linarith only [hδ]
  rw [show test (validHit y (m+i) z.primesLE ∅)=0 from ite_eq_right hh,mul_zero,mul_zero]
  exact (sub_nonpos.mpr ha).trans (add_nonneg (add_nonneg (by split <;> positivity) hb) hc)

#print axioms seat_row
end
end Barycenter.AbundantTwo


-- ManySwitch
namespace Barycenter.AbundantTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

lemma seat_board (h : Board t u F) (ht : 20*t < w^3)
    (hn : ∀ x∈F,((seats x.1 x.2 z).card:ℝ)+1 ≤ allowance t) (A : ℕ) (hb : b ≤ z) :
    signed ((boardPlane h A).thin b.primesLE) (z.primesLE \ b.primesLE) (band z w) ≤
      (F.card:ℝ)*(2*cost t A*allowance t)+2*repeats (boardPlane h A).raw z w+
        ∑ x∈F,defectSum u t x.1 x.2 A z w := by
  have hh := sum_le_sum (s:=F) fun x hx => seat_row (h x hx).1 ht (hn x hx) A
  simp only [signed,repeats,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  conv_lhs at hh =>
    rhs
    rw [sum_comm]
  conv_rhs at hh =>
    lhs
    rhs
    rhs
    rw [sum_comm]
  simp only [signed,repeats,split_any,union_sdiff_of_subset (Nat.primesLE_mono hb),full_any]
  linarith only [hh]


theorem seat_switch (h : Board t u F) (ht : 16 ≤ t) (hu : u ≤ 12*t)
    (hx : 20*t < w^3) (hn : ∀ x∈F,((seats x.1 x.2 z).card:ℝ)+1 ≤ allowance t)
    (A : ℕ) (hz : 16 ≤ z) (hb : b ≤ z) (hv : b ≤ V) (hv' : V ≤ t)
    (hκ : 0 < κ) (hD : 0 < D)
    (hc : capacity κ (band b z)) (hr : room κ σ D (band b z) ∅)
    (f : ℕ → ℝ) (hf : ∀ p∈band z w,1 ≤ f p ∧ room κ (f p) D (band b z) {p})
    (hc' : capacity κ (band b V)) (hr' : room κ ρ D (band b V) ∅) (hρ : 1 ≤ ρ) :
    let X := (boardPlane h A).thin b.primesLE
    let Y := (switched h A z w).thin b.primesLE
    Chen.main X (band b z)*score z w σ f ≤
      (F.card:ℝ)*(2*cost t A*allowance t) + 2*sq_loss t z +
      Chen.price A t * (errTotal Y (band b V) D + Chen.main Y (band b V)*(1+up ρ)) +
      3*errTotal X (band b z ∪ band z w) D := by
  let X := (boardPlane h A).thin b.primesLE
  let Y := (switched h A z w).thin b.primesLE
  have hh := main_bound X hκ hD (band_pure _ _) hc hr (band_pure _ _) (consecutive b z w) f hf
  have hh' := upper_empty Y hκ hD (band_pure _ _) hc' hr' hρ
  have hs := sw_total h (Nat.primesLE_mono hv') A z w
  rw [sw_thin h A z w hv] at hs
  have h₁ := hs.trans (mul_le_mul_of_nonneg_left hh' (price_pos ht _))
  have h₂ := square_bound (w:=w) (Combine.bounded h ht hu A) hz
  exact hh.trans (add_le_add_left ((seat_board h hx hn A hb).trans
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) _) h₁)) _)

lemma seat_shrink (h : Sizes t a z w v b R D E j V) (hr : Five.Range3 R)
    (l : Board t u F) (hu : t ≤ u) (hu' : u ≤ 12*t) (hg : Gap t z w v E V)
    (hn : ∀ x∈F,((seats x.1 x.2 z).card:ℝ)+1 ≤ allowance t) :
    (((boardPlane l b).thin v.primesLE).val ∅ ∅ + toler t a) *
      (localDensity (band v z)/100) ≤ (F.card:ℝ)*(2*cost t b*allowance t)+25*log t*toler t a := by
  have hvz := h.hvb.trans h.hbz
  have hw := h.hwV.trans h.hV
  have ht : 16 ≤ t := by have := h.ht;omega
  have hl : 1 ≤ log t := by linarith [h.big.h₁]
  have hp : 0 < log t := by linarith
  have he : 0 ≤ toler t a := by unfold toler;positivity
  have hx := (show 0 ≤ (F.card:ℝ)*(t/(9600*(log b)^4)) by positivity).trans (normal h l hu hu')
  have hm : Weigh.medium (band v z ∪ band z w) v R := by
    have h₁ := med (v:=v) (h.hzw.trans hw)
    have h₂ := med (v:=z) hw
    constructor
    · intro x h
      exact (mem_union.mp h).elim (h₁.1 x) (h₂.1 x)
    intro p hh
    rcases mem_union.mp hh with h|h
    · exact h₁.2 p h
    exact ⟨hvz.trans_lt (h₂.2 p h).1,(h₂.2 p h).2⟩
  obtain ⟨κ,σ,ρ,f,hκ,hE,hc,hr₁,hf,hc',hr',hρ,hgap⟩ := hg.cert
  have hh := seat_switch l ht hu' h.hx hn b (h.hv.trans hvz) hvz
    (hvz.trans (h.hzw.trans h.hwV)) (h.hV.trans h.rt) hκ hE hc hr₁ f hf hc' hr' hρ
  dsimp only [Chen.main] at hh
  rw [mul_assoc _ (localDensity (band v z)),mul_assoc _ (localDensity (band v V))] at hh
  have hu₀ := add_nonneg zero_le_one (up_range hρ).1
  exact absorb hl he hx (mul_nonneg (real_density _) hu₀)
    ((mul_le_of_le_one_left hu₀ (ld_le ..)).trans (up_range hρ).2)
    (price_pos ht b) (price_top h.ht b) (score_top fun p hh => (hf p hh).1)
    hh (sw_standard_top h l hu hu' hg) hgap (squares_small h h.big)
    (costs h hr hm (Combine.bounded l ht hu' b)) (costs h hr (med h.hV) (sw_standard h l hu'))

#print axioms seat_switch
#print axioms seat_shrink
end
end Barycenter.AbundantTwo


-- ManyEconomy
namespace Barycenter.AbundantTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}


lemma economic {L T F V B P D : ℝ} (hl : 10^14 ≤ L) (ht : 0 ≤ T) (hf : 0 ≤ F) (hv : 0 ≤ V)
    (hb : 0 < B) (hb' : B ≤ L) (hp : 0 ≤ P) (hpp : B*P ≤ 1) (hd : B ≤ 2400*L*D)
    (he : F*(T/(9600*B^4))*(D/100) ≤ F*(2*(P*(4*L))^3*(T/(10^12*L^4))) + 25*L*V) :
    F*T ≤ L^12*V := by
  let K : ℝ := 2304000000*B^3*L
  have hl' : 0 < L := by linarith
  have hk : 0 < K := by unfold K;positivity
  have h₀ : F*T ≤ (F*(2*(P*(4*L))^3*(T/(10^12*L^4)))+25*L*V)*K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hk.le)
    have h₀ : B/(2400*L) ≤ D := by rw [div_le_iff₀ (by positivity),mul_comm];exact hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₀ (by norm_num : (0:ℝ) ≤ 100))
        (show 0 ≤ F*(T/(9600*B^4)) by positivity)) hk.le)
    unfold K
    apply le_of_eq
    field_simp
    ring
  have h₁ : 2*(F*(2*(P*(4*L))^3*(T/(10^12*L^4)))*K) ≤ F*T := by
    have h₁ : 589824000000/10^12*(B*P)^3 ≤ (1:ℝ) := by
      have h₁ := pow_le_pow_left₀ (mul_nonneg hb.le hp) hpp 3
      linarith
    refine le_trans ?_ (show 589824000000/10^12*(B*P)^3*(F*T) ≤ F*T from
      (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hf ht)).trans_eq (one_mul _))
    unfold K
    apply le_of_eq
    field_simp
    ring
  have h₂ : 2*(25*L*V*K) ≤ L^12*V := by
    have hs : 115200000000*B^3*L^2 ≤ L^12 := by
      refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : (6:ℕ) ≤ 12))
      have hu : (115200000000:ℝ) ≤ L := by linarith
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hu
        (pow_le_pow_left₀ hb.le hb' 3) (by positivity) hl'.le) (sq_nonneg _)) ?_
      exact le_of_eq (by ring)
    unfold K
    linarith only [mul_le_mul_of_nonneg_right hs hv]
  linarith only [h₀,h₁,h₂]

#print axioms economic
end
end Barycenter.AbundantTwo


-- ManyCount
namespace Barycenter.AbundantTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

theorem seat_count (h : Sizes t a z w v b R D E j V) (hr : Five.Range3 R)
    (l : Board t u F) (hu : t ≤ u) (hu' : u ≤ 12*t) (hg : Gap t z w v E V)
    (hl : log b ≤ 1200*log v) (huv : scale v ≤ (3/2)*mu)
    (hlz : (3/4)*mu ≤ scale z) (hub : scale b ≤ 1)
    (hn : ∀ x∈F,((seats x.1 x.2 z).card:ℝ)+1 ≤ allowance t) :
    (F.card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have hb := h.hv.trans h.hvb
  have hz := hb.trans h.hbz
  have ht := h.ht
  have hp : 0 < log t := by linarith [h.big.h₁]
  have hb₁ : 0 < log b := log_pos (by exact_mod_cast (show 1 < b by omega))
  have hb₂ := log_le_log (by positivity : 0 < (b:ℝ)) (by exact_mod_cast h.hb : (b:ℝ) ≤ t)
  have hv : 0 ≤ toler t a := by unfold toler; positivity
  have h₁ := compare_density h.hv (h.hvb.trans h.hbz)
    (h.hzw.trans (h.hwV.trans (h.hV.trans h.rt))) huv hlz
  have h₂ : log b ≤ 2400 * log t * localDensity (band v z) := by linarith
  have hr' := (real_density (band v z))
  have hh := (mul_le_mul_of_nonneg_right (normal h l hu hu')
    (div_nonneg hr' (by norm_num : (0:ℝ) ≤ 100))).trans (seat_shrink h hr l hu hu' hg hn)
  have hh' := economic h.big.h₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hv hb₁ hb₂
    (density_unit b).1 hub h₂ hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']


#print axioms seat_count
end
end Barycenter.AbundantTwo


-- ManyTransfer
namespace Barycenter.AbundantTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

open Eight Ladder
def weakRows (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬rich t x.1 x.2

lemma weakRows_board (t u : ℕ) : Board t u (weakRows t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weakRows_bound (hI : Five.Input3) (hs : Signal) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weakRows t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  obtain ⟨N,hN⟩ := hs
  obtain ⟨M,hM⟩ := eventually_atTop.mp scale_bounds
  filter_upwards [select_many hI a (max N M)] with t hh u hu hu'
  obtain ⟨n,v,b,j,h,hR,hlog,hv',hvn,ht,hc⟩ := hh
  have hv := (le_max_left _ _).trans hv'
  have hvM := (le_max_right _ _).trans hv'
  have hb := hvM.trans h.hvb
  have hz := hb.trans h.hbz
  refine seat_count h hR (weakRows_board t u) hu hu' (hN n v t hv hvn ht hc) hlog
    (hM _ hvM).2.1 (hM _ hz).1 (hM _ hb).2.2 ?_
  intro x hx
  obtain ⟨_,_,_,hn⟩ := mem_filter.mp hx
  have hp : 0 < n := lt_of_lt_of_le (by have := h.hv;omega : 0 < v) hvn
  have hh : t < (n^270+1)^12 := by
    refine ((Nat.le_mul_of_pos_left _ (by decide : 0<20)).trans_lt hc).trans_le
      ((Nat.pow_le_pow_right hp (by decide : 3000 ≤ 270*12)).trans ?_)
    rw [pow_mul];exact Nat.pow_le_pow_left (Nat.le_succ _) _
  exact not_rich hh hn



def deficientRich (t : ℕ) := weakRows t (6*t) ∪ weakRows t (11*t)

theorem few_deficientRich (hI : Five.Input3) (hs : Signal) (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficientRich t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weakRows_bound hI hs (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficientRich t).card:ℝ) ≤ (weakRows t (6*t)).card + ((weakRows t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem rich_grid :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficientRich t → rich t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def excluded (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficientRich t

lemma excluded_count {t : ℕ} (ht : 16 ≤ t) : (excluded t).card ≤ 14*(deficientRich t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficientRich t).card ≤ (deficientRich t).card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => offset x.1 x.2 a.1 a.2) (fun _ h => (mem_filter.mp h).2)
    intro x hx y hy he
    obtain ⟨hx,h₁⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hy,h₂⟩ := mem_filter.mp (mem_filter.mp hy).1
    have h₃ := mem_Ico.mp (mem_product.mp hx).1
    have h₄ := mem_Ico.mp (mem_product.mp hy).1
    unfold Mid at h₁ h₂
    simp only [offset,Prod.mk.injEq] at he
    apply Prod.ext <;> omega
  have hh := (card_biUnion_le (s:=cases14) (t:=fun a =>
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficientRich t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_excluded (hI : Five.Input3) (hs : Signal) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficientRich hI hs (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((excluded t).card:ℝ) ≤ 14*(deficientRich t).card := by exact_mod_cast excluded_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficientRich t).card:ℝ)*(log t)^A by positivity)])


theorem rich_shifts :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → rich t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [rich_grid,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem rich_distance :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ rich t (2*n+2*e) y := by
  filter_upwards [rich_shifts,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem rich_relative (hI : Five.Input3) (hs : Signal) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((excluded t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_excluded hI hs (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((excluded t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


lemma many_card (ht : Large t) (h : rich t m y) :
    (t:ℝ) < 2000000000000*((tickets t m y).card:ℝ)*(log t)^4 := by
  have hl := ht.h₁
  have hp : 0 < log t := by linarith
  have h₁ : 2 ≤ allowance t := by
    unfold allowance
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ ht.h₄
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ log t) (by decide : (5:ℕ) ≤ 12))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (show (2000000000000:ℝ) ≤ log t by linarith)
      (show 0 ≤ (log t)^4 by positivity)]
  have h₂ : allowance t < 2*((tickets t m y).card:ℝ) := by
    unfold rich at h
    linarith
  unfold allowance at h₂
  rw [div_lt_iff₀ (by positivity)] at h₂
  linarith only [h₂]

theorem abundance (hI : Five.Input3) (hs : Signal) (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
          (t:ℝ) < 2000000000000*((tickets t (2*n+2*e) (4*p+2*e+2*j-6)).card:ℝ)*(log t)^4 := by
  filter_upwards [large_eventually,rich_relative hI hs A,few_excluded hI hs A,rich_shifts]
    with t ht hr hf hh
  exact ⟨hr,hf,fun n p hn hn' hm he e j h₁ h₂ h₃ =>
    many_card ht (hh n p hn hn' hm he e j h₁ h₂ h₃)⟩

#print axioms many_card
#print axioms abundance
#print axioms few_excluded
#print axioms rich_shifts
#print axioms rich_distance
#print axioms rich_relative

end
end Barycenter.AbundantTwo


-- ManyEnd
namespace Barycenter.AbundantTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

open Barycenter.Frequencies.Grid

theorem many_two (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
          (t:ℝ) < 2000000000000*((tickets t (2*n+2*e) (4*p+2*e+2*j-6)).card:ℝ)*(log t)^4 :=
  abundance input3 signal A

theorem many_near (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧
        (t:ℝ) < 2000000000000*((tickets t (2*n+2*e) y).card:ℝ)*(log t)^4 := by
  filter_upwards [large_eventually,many_two A,rich_distance] with t ht hh hd
  refine ⟨hh.1,hh.2.1,fun n p hn hn' hm he e h₁ => ?_⟩
  obtain ⟨y,hy,hg,h⟩ := hd n p hn hn' hm he e h₁
  exact ⟨y,hy,hg,many_card ht h⟩

#print axioms input3
#print axioms signal
#print axioms many_two
#print axioms many_near
end
end Barycenter.AbundantTwo

