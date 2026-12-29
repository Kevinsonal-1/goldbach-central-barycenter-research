-- Fourier comparison for the switched term with two fixed prime factors.
-- Partial result. Compile ChenSwitch first.
import ChenSwitch

-- ChenWide
namespace Barycenter.Chen
open Real Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}

lemma wide_exists (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z k : ℕ, ∀ N : ℕ, t ≤ N^4 → N ≤ 100*t → Level N z k A := by
  let B := 2*(A+6)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop 16,hg.eventually_ge_atTop (2^B),
    eventually_ge_atTop (100:ℕ),hg.eventually_ge_atTop (2*4^(B+2)),log_bound (884*((B+2:ℕ):ℝ)^2)]
    with t h₁ h₂ ht h4 hb
  let L := log t
  change 16 ≤ L at h₁
  change 2^B ≤ L at h₂
  have hL : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
  change 2*4^(B+2) ≤ L at h4
  let z := ⌈L^(B+1)⌉₊
  have hz : L^(B+1) ≤ (z:ℝ) := Nat.le_ceil _
  have hv : L ≤ (z:ℝ) :=
    (le_trans (le_of_eq (pow_one L).symm) (pow_le_pow_right₀ hL (by omega : 1≤B+1))).trans hz
  have hz₀ : 16 ≤ z := by exact_mod_cast (h₁.trans hv)
  have hz₁ : 0 < (z:ℝ) := by linarith
  have hu : (z:ℝ) ≤ L^(B+2) := by
    have h₀ : (z:ℝ) < L^(B+1)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [show B+2=B+1+1 by omega,pow_succ L (B+1)]
    nlinarith [one_le_pow₀ (n:=B+1) hL]
  have h₃ : 1 ≤ log z := by
    exact (Real.le_log_iff_exp_le hz₁).mpr (by linarith [Real.exp_one_lt_three])
  let k := ⌈20*log z⌉₊
  have hk : 20*log z ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < 20*log z+1 := Nat.ceil_lt_add_one (by linarith)
  have h₄ : (z:ℝ)^10 ≤ 2^k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]
  have h₅ : (z^(k+200))^4 ≤ t := by
    have h₀ := Real.log_le_log hz₁ hu
    rw [Real.log_pow] at h₀
    have h₆ := pow_le_pow_left₀ (show 0 ≤ log z by linarith) h₀ 2
    rw [mul_pow] at h₆
    suffices ((z:ℝ)^(k+200))^4 ≤ (t:ℝ) by exact_mod_cast this
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat]
    have hn : ((k:ℝ)+200)*log z ≤ 221*(log z)^2 := by nlinarith
    change 884*((B+2:ℕ):ℝ)^2*(log L)^2 ≤ log t at hb
    linarith
  refine ⟨z,k,?_⟩
  intro N hN hmax
  have hN₀ : 0 < N := by by_contra! h;rw [show N=0 by omega] at hN;norm_num at hN;omega
  have hv' := Real.log_le_log (by positivity : 0<(t:ℝ)) (by exact_mod_cast hN : (t:ℝ)≤N^4)
  have hw : log N ≤ 2*L := by
    have he := Real.log_le_log (by positivity : 0<(N:ℝ)) (by exact_mod_cast
      (show N≤t^2 by nlinarith) : (N:ℝ) ≤ (t:ℝ)^2)
    rw [Real.log_pow,Nat.cast_ofNat] at he
    exact he
  rw [Real.log_pow,Nat.cast_ofNat] at hv'
  change L ≤ 4*log N at hv'
  have hu' : (z:ℝ) ≤ (log N)^(B+2) := by
    have hz' : (z:ℝ) ≤ 2*L^(B+1) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L^(B+1) by positivity)
      unfold z
      linarith [one_le_pow₀ (n:=B+1) hL]
    have hh := pow_le_pow_left₀ hL'.le hv' (B+2)
    rw [mul_pow,pow_succ L (B+1)] at hh
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^(B+2))
    linarith only [hh,mul_le_mul_of_nonneg_right h4 (pow_nonneg hL'.le (B+1)),
      mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (4:ℝ)^(B+2))]
  refine ⟨hz₀,by linarith,?_,hu',h₄,le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Nat.zero_le N) (h₅.trans hN)⟩
  refine le_trans (pow_le_pow_left₀ (by linarith : 0 ≤ log N) hw B) (le_trans ?_ hz)
  rw [mul_pow,pow_succ' L B]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end
end Barycenter.Chen

-- ChenStretch
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

def dilate (d : ℕ) (f : ℕ → ℂ) (n : ℕ) := if d ∣ n then f (n/d) else 0

lemma stretch (N d : ℕ) (hd : 0 < d) (f : ℕ → ℂ) (α : ℝ) :
    expSum (dilate d f) (Icc 1 N) α = expSum f (Icc 1 (N/d)) (α*d) := by
  unfold expSum dilate
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter]
  symm
  apply sum_bij' (fun i _ => d*i) (fun j _ => j/d)
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h₁,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h₂⟩,
      dvd_mul_right _ _⟩
  · intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ h) hd,Nat.div_le_div_right h₂⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hd
  · exact fun _ hj => Nat.mul_div_cancel' (mem_filter.mp hj).2
  intro i _
  rw [Nat.mul_div_cancel_left _ hd,Nat.cast_mul,mul_assoc]

def factor (x : PairNat) := x.1*x.2
def liftSum (Q : Finset PairNat) (c : PairNat → ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ x∈Q,(c x:ℂ)*dilate (factor x) f n
def fuel (Q : Finset PairNat) (c : PairNat → ℝ) := ∑ x∈Q,c x/(factor x:ℝ)

lemma lift_exact (h : ∀ x∈Q, 0 < factor x) (f : ℕ → ℂ) (N : ℕ) (c : PairNat → ℝ) (α : ℝ) :
    expSum (liftSum Q c f) (Icc 1 N) α =
      ∑ x∈Q,(c x:ℂ)*expSum f (Icc 1 (N/factor x)) (α*factor x) := by
  conv_lhs => unfold expSum liftSum
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← stretch N _ (h x hx),expSum,mul_sum]
  simp only [mul_assoc]

lemma lift_close {f g : ℕ → ℂ} {D : ℝ} (h : ∀ x∈Q,0 < factor x)
    (hc : ∀ x∈Q,0 ≤ c x)
    (he : ∀ x∈Q, close (Icc 1 (N/factor x)) f g (D/factor x)) :
    close (Icc 1 N) (liftSum Q c f) (liftSum Q c g) (D*fuel Q c) := by
  intro α
  rw [lift_exact h,lift_exact h,← sum_sub_distrib,fuel,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc x hx)]
  exact (mul_le_mul_of_nonneg_left (he x hx _) (hc x hx)).trans_eq (by ring)
end
end Barycenter.Chen



-- ChenUniform
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


def Wide (t A z : ℕ) := 16 ≤ t ∧ 2 ≤ log t ∧ 16 ≤ z ∧
  ∀ N : ℕ, t ≤ N^4 → N ≤ 32*t → close (Icc 1 N) (rwgt z.primesLE) (pwgt z)
    ((N:ℝ)/(log t)^A)

lemma get_wide (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z l : ℕ, Wide t A z ∧ Level t z l (A+1) := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (primes_fourier (A+1))
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [wide_exists (A+1),eventually_ge_atTop (n₀^4),
    hg.eventually_ge_atTop (32000*4^(A+1)),eventually_ge_atTop 16] with t ht hn hl h16
  obtain ⟨z,l,h⟩ := ht
  have hu := h t (Nat.le_self_pow (by decide) t) (by omega)
  refine ⟨z,l,⟨h16,hu.2.1,hu.1,?_⟩,hu⟩
  intro N hN hN' α
  have hn' : n₀ ≤ N := le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Nat.zero_le N) (hn.trans hN)
  have hx := h N hN (by omega)
  refine (h₀ N hn' z l hx α).trans ?_
  change 32000*4^(A+1) ≤ log t at hl
  have hv := log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast hN : (t:ℝ) ≤ N^4)
  rw [Real.log_pow,Nat.cast_ofNat] at hv
  have ht' : 0 < log t := by linarith [hu.2.1]
  have hv' : 0 < log N := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_left₀ ht'.le hv (A+1)
  rw [mul_pow,pow_succ (log t)] at hh
  have hk : 32000*(log t)^A ≤ (log N)^(A+1) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^(A+1))
    linarith only [hh,mul_le_mul_of_nonneg_left hl (pow_nonneg ht'.le A)]
  linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) N)]
end
end Barycenter.Chen

-- ChenMirror
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


def reflect (N : ℕ) (f : ℕ → ℂ) (n : ℕ) := f (N+1-n)

lemma reflect_exact (N : ℕ) (f : ℕ → ℂ) (α : ℝ) :
    expSum (reflect N f) (Icc 1 N) α = e (α*((N:ℝ)+1))*expSum f (Icc 1 N) (-α) := by
  unfold expSum
  rw [mul_sum]
  apply sum_bij' (fun i _ => N+1-i) (fun i _ => N+1-i)
  · intro i hi;rw [mem_Icc] at hi ⊢;omega
  · intro i hi;rw [mem_Icc] at hi ⊢;omega
  · intro i hi;rw [mem_Icc] at hi;omega
  · intro i hi;rw [mem_Icc] at hi;omega
  intro i hi
  have hi' := (mem_Icc.mp hi).2
  rw [reflect,mul_left_comm,← e_add,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  rw [show α*((N:ℝ)+1) + -α*(N+1-i)=α*i by ring]

lemma reflect_close {f g : ℕ → ℂ} {D : ℝ} (h : close (Icc 1 N) f g D) :
    close (Icc 1 N) (reflect N f) (reflect N g) D := by
  intro α
  rw [reflect_exact,reflect_exact,← mul_sub,norm_mul,norm_e,one_mul]
  exact h _

lemma wide_lift (h : Wide t A z) (hn : N ≤ 32*t)
    (hp : ∀ x∈Q,0 < factor x) (hc : ∀ x∈Q,0 ≤ c x)
    (hr : ∀ x∈Q,t ≤ (N/factor x)^4) :
    close (Icc 1 N) (reflect N (liftSum Q c (rwgt z.primesLE)))
      (reflect N (liftSum Q c (pwgt z))) ((N:ℝ)/(log t)^A*fuel Q c) := by
  refine reflect_close (lift_close hp hc ?_)
  intro x hx α
  have ht := h.2.1
  have hd := hp x hx
  refine (h.2.2.2 _ (hr x hx) ((Nat.div_le_self ..).trans hn) α).trans ?_
  rw [div_right_comm (N:ℝ)]
  have hl : 0 ≤ log t := by linarith
  exact div_le_div_of_nonneg_right (Nat.cast_div_le ..) (pow_nonneg hl _)
end
end Barycenter.Chen

-- ChenRegion
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


def region (t z w : ℕ) := (band z w ×ˢ band w (20*t)).filter fun x => x.1*x.2^2 ≤ 20*t
def ratio (t : ℕ) (x : PairNat) := log (20*(t:ℝ))/log ((t:ℝ)/factor x)

lemma region_facts {x : PairNat} (h : x∈region t z w) :
    x.1.Prime ∧ x.2.Prime ∧ z < x.1 ∧ x.1 ≤ w ∧ w < x.2 ∧ 0 < factor x ∧
      (factor x)^3 ≤ (20*t)^2 := by
  obtain ⟨hs,hr⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_product.mp hs
  have hp := band_pure _ _ _ h₁
  have hq := band_pure _ _ _ h₂
  have hz : z < x.1 := lt_of_not_ge fun he =>
    (mem_sdiff.mp h₁).2 (Nat.mem_primesLE.mpr ⟨he,hp⟩)
  have hw := (Nat.mem_primesLE.mp (mem_sdiff.mp h₁).1).1
  have hw' : w < x.2 := lt_of_not_ge fun he =>
    (mem_sdiff.mp h₂).2 (Nat.mem_primesLE.mpr ⟨he,hq⟩)
  refine ⟨hp,hq,hz,hw,hw',Nat.mul_pos hp.pos hq.pos,?_⟩
  calc
    _ = x.1*(x.1^2*x.2^3) := by unfold factor;ring
    _ ≤ x.2*(x.1^2*x.2^3) := Nat.mul_le_mul_right _ (hw.trans hw'.le)
    _ = (x.1*x.2^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hr 2

lemma long_quotient {j : ℕ} (hj : 0 < j) (he : j^3 ≤ (20*t)^2) :
    t ≤ (32*t/j)^4 := by
  let q := 32*t/j
  have h₁ : 32*t < (q+1)*j := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _)
  by_contra! h
  have h₂ : (q+1)^3 ≤ 8*t := by
    by_cases hq : q=0
    · rw [hq];norm_num;omega
    refine (Nat.pow_le_pow_left (show q+1 ≤ 2*q by omega) 3).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Nat.pos_of_ne_zero hq) (by decide : 3 ≤ 4)).trans h.le)
  have h₃ := Nat.pow_lt_pow_left h₁ (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow (q+1)] at h₃
  have he' := h₃.trans_le (Nat.mul_le_mul h₂ he)
  nlinarith only [he',Nat.zero_le (t^3)]

lemma log_share {j : ℕ} (ht : 400^4 ≤ t) (hj : 0 < j) (he : j^3 ≤ (20*t)^2) :
    log t ≤ 4*log ((t:ℝ)/j) := by
  have hh := log_le_log (by positivity) (by exact_mod_cast he : (j:ℝ)^3 ≤ (20*t)^2)
  have hu := log_le_log (by positivity) (by exact_mod_cast ht : (400:ℝ)^4 ≤ t)
  rw [show (400:ℝ)=20^2 by norm_num,log_pow,log_pow] at hu
  rw [log_pow,log_pow,log_mul (by norm_num) (by positivity)] at hh
  rw [log_div (by positivity) (by positivity)]
  norm_num at hu hh
  linarith
end
end Barycenter.Chen

-- ChenRaised
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


lemma ratio_range {x : PairNat} (ht : 400^4 ≤ t) (h : x∈region t z w) :
    0 ≤ ratio t x ∧ ratio t x ≤ 8 := by
  obtain ⟨_,_,_,_,_,hj,he⟩ := region_facts h
  have hv := log_share ht hj he
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  have hx : 0 < log ((t:ℝ)/factor x) := by linarith
  have h₁ : 20*(t:ℝ) ≤ (t:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20 ≤ t by omega)) (by positivity)
  have hl := log_le_log (by positivity) h₁
  rw [log_pow,Nat.cast_ofNat] at hl
  unfold ratio
  exact ⟨div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ 20*t by omega))) hx.le,
    (div_le_iff₀ hx).mpr (by linarith)⟩

def raised (t z w : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ x∈region t z w,ratio t x * ‖dilate (factor x) f n‖

lemma raised_cast (f : ℕ → ℂ) (hf : ∀ n : ℕ,(‖f n‖:ℂ)=f n) (n : ℕ) :
    (raised t z w f n:ℂ) = liftSum (region t z w) (ratio t) f n := by
  rw [raised,liftSum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_mul,dilate]
  split <;> simp [hf]

lemma mem_region {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h₁ : z < p) (h₂ : p ≤ w) (h₃ : w < q) (h₄ : q ≤ r)
    (he : p*q*r ≤ 20*t) : (p,q)∈region t z w := by
  have hh : p*q^2 ≤ 20*t :=
    (Nat.mul_le_mul_left p (show q^2 ≤ q*r by rw [sq];gcongr)).trans (by rwa [← mul_assoc])
  have hq' : q ≤ 20*t := (Nat.le_self_pow (by decide : (2:ℕ)≠0) q).trans
    ((Nat.le_mul_of_pos_left _ hp.pos).trans hh)
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h₂,hp⟩,fun h => h₁.not_ge (Nat.mem_primesLE.mp h).1⟩,
      mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hq',hq⟩,fun h => h₃.not_ge (Nat.mem_primesLE.mp h).1⟩⟩,hh⟩

lemma dominates (ht : 400^4 ≤ t) (hl : t ≤ n) (hu : n ≤ 20*t) (A z w : ℕ) :
    price A t * test (tripleProduct z w n) ≤ raised t z w (pwgt A) n := by
  have hnn (x : PairNat) (hx : x∈region t z w) :=
    mul_nonneg (ratio_range ht hx).1 (norm_nonneg (dilate (factor x) (pwgt A) n))
  unfold test
  split
  next h =>
    obtain ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,h₄,rfl⟩ := h
    have hx := mem_region hp hq h₁ h₂ h₃ h₄ hu
    refine le_trans ?_ (single_le_sum hnn hx)
    have hj := Nat.mul_pos hp.pos hq.pos
    have he : log ((t:ℝ)/(p*q:ℕ)) ≤ log r := by
      have hle : (t:ℝ) ≤ (r:ℝ)*(p*q:ℕ) := by exact_mod_cast (hl.trans_eq (mul_comm ..))
      exact log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr hle)
    have hv := log_share ht hj (region_facts hx).2.2.2.2.2.2
    have hs : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
    have hg : 0 < log ((t:ℝ)/(p*q:ℕ)) := by linarith
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (real_density A.primesLE)) (ratio_range ht hx).1
    rw [mul_one,dilate,show factor (p,q)=p*q by rfl,ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ hj,pwgt,primeOnly,ite_eq_left hr,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (real_density _),abs_of_nonneg (hg.le.trans he)]
    refine le_trans ?_ hm
    change _ ≤ log (20*(t:ℝ))/log ((t:ℝ)/(p*q:ℕ)) * _
    unfold price
    field_simp
    exact le_rfl
  rw [mul_zero]
  exact sum_nonneg hnn
end
end Barycenter.Chen

-- ChenSmall
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


lemma factors_card (ht : 400^4 ≤ t) (hn : n∈whole t) :
    (n.primeFactors.card:ℝ) ≤ 4*log t := by
  obtain ⟨hn,h₁⟩ := mem_Icc.mp hn
  have hh : 2^n.primeFactors.card ≤ n := by
    have h : ∏ _∈n.primeFactors,(2:ℕ) ≤ ∏ i∈n.primeFactors,i :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi => (Nat.mem_primeFactors.mp hi).1.two_le)
    rw [prod_const] at h
    exact h.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hg : n ≤ t^2 := h₁.trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega))
  have he := log_le_log (by positivity) (by exact_mod_cast hh.trans hg :
    (2:ℝ)^n.primeFactors.card ≤ (t:ℝ)^2)
  rw [log_pow,log_pow,Nat.cast_ofNat] at he
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n.primeFactors.card)]

lemma lift_small (ht : 400^4 ≤ t) (z w : ℕ) {f : ℕ → ℂ} {M : ℝ}
    (hm : 0 ≤ M) (hf : small (whole t) f M) :
    small (whole t) (liftSum (region t z w) (ratio t) f) ((4*log t)^2*(8*M)) := by
  intro n hn
  have hn' := factors_card ht hn
  obtain ⟨hn,h₁⟩ := mem_Icc.mp hn
  let S := (region t z w).filter fun x => factor x ∣ n
  have hs : S ⊆ n.primeFactors ×ˢ n.primeFactors := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    obtain ⟨hp,hq,_⟩ := region_facts h
    exact mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd_trans (dvd_mul_right ..) h',by omega⟩,
       Nat.mem_primeFactors.mpr ⟨hq,dvd_trans (dvd_mul_left ..) h',by omega⟩⟩
  have hh : (S.card:ℝ) ≤ (4*log t)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hn' 2)
    exact_mod_cast (card_le_card hs).trans_eq (by rw [card_product,sq])
  unfold liftSum
  rw [← sum_subset (show S ⊆ region t z w from filter_subset _ _) (by
    intro x hx hn
    have he : ¬factor x∣n := fun hd => hn (mem_filter.mpr ⟨hx,hd⟩)
    simp [dilate,he])]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity)))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨hr,hd⟩ := mem_filter.mp hx
  have hp := (region_facts hr).2.2.2.2.2.1
  obtain ⟨h0,h8⟩ := ratio_range ht hr
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,dilate,ite_eq_left hd]
  exact mul_le_mul h8 (hf _ (mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp,
    (Nat.div_le_self ..).trans h₁⟩)) (norm_nonneg _) (by norm_num)

lemma mirror_small (N : ℕ) {f : ℕ → ℂ} {M : ℝ} (hf : small (Icc 1 N) f M) :
    small (Icc 1 N) (reflect N f) M := by
  intro i hi
  rw [mem_Icc] at hi
  exact hf _ (mem_Icc.mpr ⟨by omega,by omega⟩)
end
end Barycenter.Chen

-- ChenMixed
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


theorem mixed_energy {M : ℕ} {S U : Finset ℕ} (hm : 0 < M)
    (hS : S ⊆ Icc 1 M) (hU : U ⊆ Icc 1 M) (hc : ∀ i∈S, ∀ j∈U, i+j ∈ Icc 1 M)
    {w v w' v' : ℕ → ℂ} {L D : ℝ} (hw : small U w L) (hv : small U v L)
    (hs : small S v L) (hnew : small U w' L) (hg : close U w' v' D) (h₁ : close S w v D) (h₂ : close U w v D) :
    ∑ m∈Icc 1 M, ∑ y∈Icc 1 M,
      ‖count3 S U w w w' m y - count3 S U v v v' m y‖^2 ≤ 9*D^2*(M:ℝ)^2*L^4 := by
  let T := fun m y => count3 S U w w w' m y - count3 S U v v v' m y
  have eq (α β : ℝ) : hat2 M T α β =
      expSum w S (α+β)*expSum w U α*expSum w' U β -
      expSum v S (α+β)*expSum v U α*expSum v' U β := by
    rw [← count_transform hc,← count_transform hc]
    simp only [T,hat2,expSum,sub_mul,sum_sub_distrib]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (M:ℝ)^2 by positivity)
  change (M:ℝ)^2 * (∑ m∈Icc 1 M, ∑ y∈Icc 1 M, ‖T m y‖^2) ≤ _
  rw [← energy2]
  simp_rw [eq]
  refine (sum_le_sum (s:=Icc 1 M) fun b _ => sum_le_sum (s:=Icc 1 M) fun a _ =>
    prod_error (h₁ ((a:ℝ)/M+(b:ℝ)/M)) (h₂ ((a:ℝ)/M)) (hg ((b:ℝ)/M))).trans ?_
  simp_rw [← mul_sum,sum_add_distrib]
  have h₃ := mean_pair hU hU hw hnew (fun _ => 0)
  simp only [add_zero] at h₃
  have h₄ := mean_pair hS hU hs hnew (fun b => (b:ℝ)/M)
  have h₅ := mean_pair hS hU hs hv (fun b => (b:ℝ)/M)
  rw [sum_comm] at h₅
  conv at h₅ =>
    lhs; arg 2; ext x; arg 2; ext y
    rw [add_comm]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₃ h₄) h₅)
    (by positivity : 0 ≤ 3*D^2)).trans (by right; ring)


lemma raised_close (ht : 400^4 ≤ t) (h : Wide t A b) (z w : ℕ) :
    close (whole t)
      (reflect (32*t) (liftSum (region t z w) (ratio t) (rwgt b.primesLE)))
      (reflect (32*t) (liftSum (region t z w) (ratio t) (pwgt b)))
      (((32*t:ℕ):ℝ)/(log t)^A*fuel (region t z w) (ratio t)) := by
  refine wide_lift h le_rfl (fun _ hx => (region_facts hx).2.2.2.2.2.1)
    (fun _ hx => (ratio_range ht hx).1) ?_
  intro x hx
  obtain ⟨_,_,_,_,_,hp,he⟩ := region_facts hx
  exact long_quotient hp he
end
end Barycenter.Chen

-- ChenEnergy
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


def composite (t z w : ℕ) (f : ℕ → ℂ) :=
  reflect (32*t) (liftSum (region t z w) (ratio t) f)
def wideNorm (t : ℕ) := (4*log t)^2*(8*(4*log t))

lemma to_ready (h : Wide t A b) (hb : b^88 ≤ t) : ready t A b := by
  refine ⟨h.1,h.2.1,h.2.2.1,hb,?_⟩
  intro N hn hv α
  refine (h.2.2.2 N (hn.trans (Nat.le_self_pow (by decide) _)) hv α).trans ?_
  have hp : 0 < log t := by linarith [h.2.1]
  unfold scaleD
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (hv.trans (by omega : 32*t ≤ 1024000*t))

def partP (t u z w b d r m y : ℕ) : ℝ :=
  ‖count3 (sectionSet t u d r) (whole t) (rwgt b.primesLE) (rwgt b.primesLE) (composite t z w (rwgt b.primesLE)) m y -
     count3 (sectionSet t u d r) (whole t) (pwgt b) (pwgt b) (composite t z w (pwgt b)) m y‖

lemma energyP {d r : ℕ} (ht' : 400^4 ≤ t) (hw' : Wide t A b) (hb : b^88 ≤ t)
    (hf : fuel (region t z w) (ratio t) ≤ 1) (hu : t ≤ u) (hv : u ≤ 12*t) (hd : 0 < d) (hr' : r ≤ u) :
    ∑ m∈Icc 1 (100*t), ∑ y∈Icc 1 (100*t), partP t u z w b d r m y ^ 2 ≤
       9*(2*scaleD t A)^2*((100*t:ℕ):ℝ)^2*(wideNorm t)^4 := by
  have h := to_ready hw' hb
  have ht := h.1
  have hl := h.2.1
  have hs : sectionSet t u d r ⊆ whole t := by
    intro i hi
    have := mem_Ioc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hw : whole t ⊆ Icc 1 (100*t) := Icc_subset_Icc le_rfl (by omega)
  have hc (i : ℕ) (hi : i∈sectionSet t u d r) (j : ℕ) (hj : j∈whole t) :
      i+j ∈ Icc 1 (100*t) := by
    have := mem_Icc.mp (hs hi)
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hr : small (whole t) (rwgt b.primesLE) (4*log t) := by
    intro i _
    unfold rwgt
    split <;> simp only [norm_one,norm_zero] <;> linarith
  have hm : 4*log t ≤ wideNorm t := by
    unfold wideNorm
    have h1 : 1 ≤ (4*log t)^2 := one_le_pow₀ (by linarith)
    exact le_trans (by linarith : 4*log t ≤ 8*(4*log t)) (le_mul_of_one_le_left (by linarith) h1)
  have he : small (whole t) (pwgt b) (wideNorm t) := fun i hi => (psmall ht b i hi).trans hm
  have hnew : small (whole t) (composite t z w (rwgt b.primesLE)) (wideNorm t) :=
    mirror_small _ (lift_small ht' z w (by linarith) hr)
  refine mixed_energy (by omega) (hs.trans hw) hw hc (fun i hi => (hr i hi).trans hm) he
    (fun _ hi => he _ (hs hi)) hnew ?_ (section_close hd hr' (segment_close h hu hv)) ?_
  · intro α
    refine (raised_close ht' hw' z w α).trans ?_
    have hp : 0 < log t := by linarith
    refine le_trans (mul_le_of_le_one_right (by positivity) hf) ?_
    unfold scaleD
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) t]
  intro α
  have hx := h.2.2.2.2 (32*t) (by omega) le_rfl α
  exact hx.trans (by linarith [(norm_nonneg _).trans hx])
def widePrice (t A : ℕ) := 6*scaleD t A*((100*t:ℕ):ℝ)^2 * (wideNorm t)^2

lemma totalP {d r : ℕ} (ht' : 400^4 ≤ t) (hw' : Wide t A b) (hb : b^88 ≤ t)
    (hf : fuel (region t z w) (ratio t) ≤ 1) (hu : t ≤ u) (hv : u ≤ 12*t)
    (hd : 0 < d) (hr : r ≤ u) (M : Finset (ℕ × ℕ)) (hm : M ⊆ grid t) :
    ∑ x∈M,partP t u z w b d r x.1 x.2 ≤ widePrice t A := by
  have hp := hw'.2.1
  have he := energyP ht' hw' hb hf hu hv hd hr
  let F := fun x : ℕ × ℕ => partP t u z w b d r x.1 x.2
  have h₁ := sum_mul_sq_le_sq_mul_sq (grid t) (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₂ : ∑ x∈grid t,F x^2 ≤ 9*(2*scaleD t A)^2*((100*t:ℕ):ℝ)^2*(wideNorm t)^4 := by
    rw [grid,sum_product]
    exact he
  refine (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => norm_nonneg _)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by unfold widePrice scaleD; positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans_eq ?_)
  rw [grid,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,widePrice]
  ring

end
end Barycenter.Chen

-- ChenShape
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


def shape (t : ℕ) (x : PairNat) : PairNat := (x.2,32*t+1+x.2-x.1)
def reflectedRow (t u m y z w : ℕ) (f : ℕ → ℂ) (d r : ℕ) :=
    ∑ i∈sectionSet t u d r, f i*f (y-i)*liftSum (region t z w) (ratio t) f (m-(y-i))

lemma switched_space (h : Triple.box t u m y) (hi : i∈Triple.segment t u) :
    t ≤ 2*(m-(y-i)) ∧ m-(y-i) ≤ 20*t ∧
    32*t+1+y-m-i ∈ whole t ∧ i ≤ 32*t+1+y-m ∧ 32*t+1-(32*t+1+y-m-i)=m-(y-i) := by
  have := mem_Ioc.mp hi
  have hi' := (inside h hi).2.2.1
  unfold Triple.box at h
  rw [whole,mem_Icc]
  omega

lemma shape_inj (h : Board t u F) : Set.InjOn (shape t) F := by
  intro x hx y hy he
  have h₁ := (h x hx).1
  have h₂ := (h y hy).1
  unfold Triple.box at h₁ h₂
  simp only [shape,Prod.mk.injEq] at he
  apply Prod.ext <;> omega

lemma shape_grid (h : Board t u F) : F.image (shape t) ⊆ grid t := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have hh := (h v hv).1
  unfold Triple.box at hh
  simp only [shape,grid,mem_product,mem_Icc]
  omega

lemma reflected_count (h : Triple.box t u m y) (z w d r : ℕ) (f : ℕ → ℂ) :
    count3 (sectionSet t u d r) (whole t) f f
      (reflect (32*t) (liftSum (region t z w) (ratio t) f)) y (32*t+1+y-m) =
      reflectedRow t u m y z w f d r := by
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨_,_,h₂,_,_,h₄,_⟩ := inside h (mem_filter.mp hq).1
  obtain ⟨_,_,h₅,h₆,h₇⟩ := switched_space h (mem_filter.mp hq).1
  rw [sum_eq_single_of_mem (y-q) h₄, sum_eq_single_of_mem (32*t+1+y-m-q) h₅,
    ite_eq_left (show y=q+(y-q) by omega),ite_eq_left (show 32*t+1+y-m=q+(32*t+1+y-m-q) by omega),
    reflect,h₇]
  · intro r _ hne
    simp [show 32*t+1+y-m≠q+r by omega]
  intro j _ hne
  simp [show y≠q+j by omega]
end
end Barycenter.Chen

-- ChenEdge
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


lemma dominates_edge (hlog : 10000 ≤ log t) (ht : 400^4 ≤ t) (hl : t ≤ 2*n) (hu : n ≤ 20*t) (A z w : ℕ) :
    price A t * test (tripleProduct z w n) ≤ (1001/1000)*raised t z w (pwgt A) n := by
  have hnn (x : PairNat) (hx : x∈region t z w) :=
    mul_nonneg (ratio_range ht hx).1 (norm_nonneg (dilate (factor x) (pwgt A) n))
  have hg' := mul_nonneg (by norm_num : (0:ℝ) ≤ 1001/1000) (sum_nonneg hnn)
  unfold test
  split
  next h =>
    obtain ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,h₄,rfl⟩ := h
    have hx := mem_region hp hq h₁ h₂ h₃ h₄ hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum hnn hx) (by norm_num))
    have hj := Nat.mul_pos hp.pos hq.pos
    have he : log ((t:ℝ)/(p*q:ℕ)) ≤ log (2*r:ℝ) := by
      have hle : (t:ℝ) ≤ 2*(r:ℝ)*(p*q:ℕ) := by
        exact_mod_cast (hl.trans_eq (by ring : 2*(p*q*r)=2*r*(p*q)))
      exact log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr hle)
    have hv := log_share ht hj (region_facts hx).2.2.2.2.2.2
    have hs : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
    have hg : 0 < log ((t:ℝ)/(p*q:ℕ)) := by linarith
    rw [log_mul (by norm_num) (by exact_mod_cast hr.ne_zero : (r:ℝ)≠0)] at he
    have hr' : 0 < log r := log_pos (by exact_mod_cast hr.one_lt)
    have hh : log ((t:ℝ)/(p*q:ℕ)) ≤ (1001/1000)*log r := by
      linarith only [hv,hlog,he,Real.log_two_lt_d9]
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (real_density A.primesLE)) (ratio_range ht hx).1
    rw [mul_one,dilate,show factor (p,q)=p*q by rfl,ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ hj,pwgt,primeOnly,ite_eq_left hr,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (real_density _),abs_of_nonneg hr'.le]
    refine le_trans ?_ (hm.trans_eq (by ring))
    change _ ≤ log (20*(t:ℝ))/log ((t:ℝ)/(p*q:ℕ)) * _
    unfold price
    field_simp
    exact le_rfl
  rw [mul_zero]
  exact hg'

end
end Barycenter.Chen

-- ChenMass
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


variable {P U : SetN} {f : ℕ → ℂ}

def node (m y z w t : ℕ) (f : ℕ → ℂ) (i : ℕ) :=
  ‖f i‖*‖f (y-i)‖*raised t z w f (m-(y-i))

lemma raised_pos (ht : 400^4 ≤ t) (z w : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    0 ≤ raised t z w f n :=
  sum_nonneg fun _ h => mul_nonneg (ratio_range ht h).1 (norm_nonneg _)

def highMass (ht : 400^4 ≤ t) (u m y z w : ℕ) (f : ℕ → ℂ) :=
  measured (Triple.segment t u) (node m y z w t f)
    (by intro i _; exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (raised_pos ht z w f _))
    (fun i => m-i) 0 ∅

lemma clean_cast (b n : ℕ) :
    (‖rwgt b.primesLE n‖:ℂ)=rwgt b.primesLE n := by
  unfold rwgt
  split <;> simp

lemma high_eq (h : Triple.box t u m y) (ht : 400^4 ≤ t) (hu : Triple.pure U)
    (hf : ∀ n : ℕ,(‖f n‖:ℂ)=f n) :
    ((highMass ht u m y z w f).val ∅ U:ℂ) =
      count3 (sectionSet t u (modP U) (m%modP U)) (whole t) f f
        (composite t z w f) y (32*t+1+y-m) := by
  rw [composite,reflected_count h]
  simp only [highMass,measured,empty_union,Complex.ofReal_sum,reflectedRow,sectionSet,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hm := (inside h hi).2.1
  have hh : i ≡ m%modP U [MOD modP U] ↔ validHit 0 (m-i) ∅ U := by
    rw [force_iff hu,Nat.modEq_zero_iff_dvd,← Nat.modEq_iff_dvd' hm.le]
    simp [Nat.ModEq]
  by_cases he : validHit 0 (m-i) ∅ U
  · rw [ite_eq_left (hh.mpr he),test,ite_eq_left he,mul_one,node,
      Complex.ofReal_mul,Complex.ofReal_mul,hf,hf,raised_cast _ hf]
  rw [ite_eq_right (fun h' => he (hh.mp h')),test,ite_eq_right he,mul_zero,Complex.ofReal_zero]

lemma high_err (h : Triple.box t u m y) (ht : 400^4 ≤ t) (hu : Triple.pure U) :
    Weigh.err (highMass ht u m y z w (pwgt b)) (highMass ht u m y z w (rwgt b.primesLE)) ∅ U =
      partP t u z w b (modP U) (m%modP U) y (32*t+1+y-m) := by
  rw [partP,← high_eq h ht hu (clean_cast b),← high_eq h ht hu (cast_norm_pwgt b),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  rfl
end
end Barycenter.Chen

-- ChenCharge
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


variable {P U : SetN} {D : ℕ}

def highBudget (t u z w b D m y : ℕ) :=
  ∑ d∈Icc 1 D, ∑ r∈range D,partP t u z w b d r m y

lemma total_high (ht' : 400^4 ≤ t) (hw' : Wide t A b) (hb : b^88 ≤ t)
    (hf : fuel (region t z w) (ratio t) ≤ 1) (hu : t ≤ u) (hv : u ≤ 12*t)
    (hd : D ≤ t) (M : Finset (ℕ × ℕ)) (hm : M ⊆ grid t) :
    ∑ x∈M,highBudget t u z w b D x.1 x.2 ≤ (D:ℝ)^2*widePrice t A := by
  unfold highBudget
  simp_rw [sum_comm (s:=M) (t:=Icc 1 D),sum_comm (s:=M) (t:=range D)]
  have he (d : ℕ) (h₁ : d∈Icc 1 D) (r : ℕ) (h₂ : r∈range D) :=
    totalP ht' hw' hb hf hu hv (mem_Icc.mp h₁).1 (le_trans (mem_range.mp h₂).le (hd.trans hu)) M hm
  refine (sum_le_sum fun d h₁ => sum_le_sum (he d h₁)).trans_eq ?_
  rw [sum_const,sum_const,Nat.card_Icc,Nat.add_sub_cancel,card_range,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]


lemma rem_high (h : box t u m y) (ht : 400^4 ≤ t) (hp : Triple.pure P) :
    remain (highMass ht u m y z w (pwgt b)) (highMass ht u m y z w (rwgt b.primesLE)) D P ∅ ≤ highBudget t u z w b D y (32*t+1+y-m) := by
  have he (U : SetN) (hu : U∈trials D P) : pure U :=
    fun p hh => hp p (mem_powerset.mp (mem_filter.mp hu).1 hh)
  have hs : (trials D P).image modP ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨mod_pos (he U hu),(mem_filter.mp hu).2⟩
  have hi : Set.InjOn modP (trials D P) := by
    intro U hu V hv eq
    exact (factors (he U hu)).symm.trans ((congrArg Nat.primeFactors eq).trans (factors (he V hv)))
  rw [remain_empty,highBudget]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _))
  rw [sum_image hi]
  apply sum_le_sum
  intro U hu
  rw [high_err h ht (he U hu)]
  have hn : m%modP U < D :=
    (Nat.mod_lt _ (mod_pos (he U hu))).trans_le (mem_filter.mp hu).2
  exact single_le_sum (f:=fun r => partP t u z w b (modP U) r y (32*t+1+y-m))
    (fun _ _ => norm_nonneg _) (mem_range.mpr hn)


theorem remain_sum (h : Board t u F) (ht : 400^4 ≤ t) (hw' : Wide t A b) (hb : b^88 ≤ t)
    (hf : fuel (region t z w) (ratio t) ≤ 1) (hu : t ≤ u) (hv : u ≤ 12*t)
    (hd : D ≤ t) (hp : Triple.pure P) :
    ∑ x∈F,remain (highMass ht u x.1 x.2 z w (pwgt b))
      (highMass ht u x.1 x.2 z w (rwgt b.primesLE)) D P ∅ ≤ (D:ℝ)^2*widePrice t A := by
  have he := total_high ht hw' hb hf hu hv hd _ (shape_grid h)
  rw [sum_image (shape_inj h)] at he
  exact le_trans (sum_le_sum fun x hx => rem_high (h x hx).1 ht hp) he
end
end Barycenter.Chen

-- ChenCover
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}


variable {P : SetN}

lemma price_line (h : Triple.box t u m y) (ht : 400^4 ≤ t) (hl : 10000 ≤ log t)
    (b z w : ℕ) (P : SetN) :
    price b t * swRow t u m y b z w P ≤
      (1001/1000)*(highMass ht u m y z w (pwgt b)).val P ∅ := by
  simp only [swRow,highMass,measured,empty_union,node,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h₁,h₂,_⟩ := switched_space h hi
  have he := dominates_edge hl ht h₁ h₂ b z w
  have hp := test_pos (validHit 0 (m-i) P ∅)
  have hh := mul_le_mul_of_nonneg_left he
    (show 0 ≤ ‖pwgt b i‖*‖pwgt b (y-i)‖* test (validHit 0 (m-i) P ∅) by positivity)
  linarith only [hh]

theorem price_board (h : Board t u F) (ht : 400^4 ≤ t) (hl : 10000 ≤ log t)
    (b z w : ℕ) (P : SetN) :
    price b t * (switched h b z w).raw.val P ∅ ≤
      (1001/1000)*∑ x∈F,(highMass ht u x.1 x.2 z w (pwgt b)).val P ∅ := by
  rw [sw_full,mul_sum,mul_sum]
  exact sum_le_sum fun x hx => price_line (h x hx).1 ht hl b z w P
end
end Barycenter.Chen
#print axioms Barycenter.Chen.wide_exists
#print axioms Barycenter.Chen.get_wide
#print axioms Barycenter.Chen.stretch
#print axioms Barycenter.Chen.wide_lift
#print axioms Barycenter.Chen.long_quotient
#print axioms Barycenter.Chen.lift_small
#print axioms Barycenter.Chen.mixed_energy
#print axioms Barycenter.Chen.raised_close
#print axioms Barycenter.Chen.totalP
#print axioms Barycenter.Chen.reflected_count
#print axioms Barycenter.Chen.dominates_edge
#print axioms Barycenter.Chen.high_err
#print axioms Barycenter.Chen.remain_sum
#print axioms Barycenter.Chen.price_board
