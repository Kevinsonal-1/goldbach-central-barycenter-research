-- Transfer from unweighted prime-pair exponential sums on the minor arcs.
import PrimeCorrelation

-- WConv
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

variable {a r n : ℕ} {G : ℕ → ℝ}


lemma cross_energy (F : ZMod N → ℂ) (hf : ∀ x, ‖F x‖ ≤ 1) (U : Finset (ZMod N)) :
    ∑ k, ‖cFreq F k‖ * ‖chirp U k‖ ≤ (N:ℝ)^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖cFreq F k‖) (fun k => ‖chirp U k‖)).trans ?_
  rw [complex_energy,chirp_energy]
  have hh : ∑ x, ‖F x‖^2 ≤ (N:ℝ) := by
    refine (sum_le_sum (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2)).trans_eq ?_
    rw [one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  have hc : (U.card:ℝ) ≤ N := by
    exact_mod_cast (card_le_univ U).trans_eq (ZMod.card N)
  rw [sq (N:ℝ),sq]
  gcongr

lemma chirp_square (U V : Finset (ZMod N)) :
    ∑ k, ‖chirp U k‖ * ‖chirp V k‖ ≤ (N:ℝ)^2 := by
  have hc (S : Finset (ZMod N)) : (S.card:ℝ) ≤ N := by
    exact_mod_cast (card_le_univ S).trans_eq (ZMod.card N)
  refine (chirp_cost U V).trans ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by rw [sq]; exact mul_le_mul (hc U) (hc V) (by positivity) (by positivity)⟩

theorem conv_either (F : ZMod N → ℂ) (U V : Finset (ZMod N)) (hK : 0 ≤ K)
    (hf : ∀ x, ‖F x‖ ≤ 1) (h : ∀ k : ZMod N, ‖cFreq F k‖ ≤ K ∨ ‖chirp V k‖ ≤ K) :
    ‖∑ x∈U,∑ y∈V,F (x+y)‖ ≤ 2*K*N := by
  have hv := norm_sum_le (univ : Finset (ZMod N)) (fun k => cFreq F k*(chirp U k*chirp V k))
  rw [← expand_conv,norm_mul,Complex.norm_natCast] at hv
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by exact_mod_cast NeZero.pos N)
  refine hv.trans ?_
  simp only [norm_mul]
  have hc (k : ZMod N) (_ : k ∈ univ) :
      ‖cFreq F k‖*(‖chirp U k‖*‖chirp V k‖) ≤
      K*(‖chirp U k‖*‖chirp V k‖) + K*(‖cFreq F k‖*‖chirp U k‖) := by
    rcases h k with ht|ht
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
    rw [← mul_assoc,mul_comm _ ‖chirp V k‖]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ht (by positivity))
  refine (sum_le_sum hc).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (chirp_square U V) hK)
    (mul_le_mul_of_nonneg_left (cross_energy F hf U) hK)).trans_eq (by ring)

lemma interval_either (hm : m+r ≤ N) (hk : 0 ≤ K)
    (hc : ∀ x<N, |G x| ≤ 1)
    (hg : ∀ k : ZMod N, ‖cFreq (cyclic G u) k‖ ≤ K ∨ ‖chirp (sliceIndex N 0 r) k‖ ≤ K)
    (hu : ‖u‖=1) :
    (r:ℝ)*‖linearSum G 0 m u‖ ≤ 2*K*N + 2*(r:ℝ)^2 := by
  have hv (x : ℕ) (hx : x<N) : ‖(G x:ℂ)*u^x‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,hu,one_pow,mul_one]
    exact hc x hx
  have hh := slide (G:=fun i => (G i:ℂ)*u^i) (by omega : 0+m+r ≤ N) hv zero_le_one
  rw [mul_one,← cyclic_total (fun i => (G i:ℂ)*u^i) (by omega : 0+m+r ≤ N)] at hh
  exact hh.trans (add_le_add_left (conv_either (cyclic G u) _ _ hk (fun x => hv _ (ZMod.val_lt x)) hg) _)

#print axioms conv_either
#print axioms interval_either
end
end Barycenter.Correlation


-- WPhase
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

variable {a r n : ℕ} {G : ℕ → ℝ}


lemma wave_distance (hu : ‖u‖=1) : ∃ α : ℝ, u = e α ∧ 4*|α| ≤ ‖1-u‖ := by
  obtain ⟨β,rfl⟩ := wave_form hu
  have he : e β = e (β-round β) := by
    calc
      _ = e (β-round β + round β) := by rw [sub_add_cancel]
      _ = _ := by rw [e_add,e_intCast,mul_one]
  refine ⟨_,he,?_⟩
  have hs := AnalyticNumberTheory.ExponentialSums.four_mul_distToInt_le_norm_one_sub_e β
  simpa only [AnalyticNumberTheory.ExponentialSums.distToInt,AnalyticNumberTheory.ExponentialSums.e,
    e,Complex.ofReal_mul] using hs

lemma chirp_geometric (hr : r ≤ N) (k : ZMod N) :
    ‖chirp (sliceIndex N 0 r) k‖ * ‖1 - ZMod.stdAddChar k‖ ≤ 2 := by
  have he : chirp (sliceIndex N 0 r) k = ∑ i∈range r,(ZMod.stdAddChar k)^i := by
    rw [chirp,sliceIndex,sum_image (slice_inj (by omega : 0+r≤N))]
    simp only [zero_add,phase_pow]
  rw [he,norm_sub_rev,←norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,phase_norm,one_pow,norm_one,one_add_one_eq_two])

def boosted (a b : ℕ) := a+b+2

lemma major_move (hx : 0<X) (hl : 2 ≤ log X)
    (hv : ‖v‖=1) (hd : ‖1-v‖ ≤ 2/(X/(log X)^b))
    (hu : Major X a u) : Major X (boosted a b) (u*v) := by
  obtain ⟨α,he,hs⟩ := wave_distance hv
  obtain ⟨j,q,hq,hj,hq',β,hβ,rfl⟩ := hu
  have hp : 1 ≤ log X := by linarith
  have hh : |α| ≤ (log X)^b/X := by
    rw [div_div_eq_mul_div,mul_div_assoc] at hd
    linarith only [hs,hd,show 0 ≤ (log X)^b/X by positivity]
  have h₁ := pow_le_pow_right₀ hp (show a ≤ a+b+1 by omega)
  have h₂ := pow_le_pow_right₀ hp (show b ≤ a+b+1 by omega)
  have ht : (log X)^a + (log X)^b ≤ (log X)^(boosted a b) := by
    unfold boosted
    rw [pow_succ _ (a+b+1)]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl (show 0 ≤ (log X)^(a+b+1) by positivity)]
  refine ⟨j,q,hq,hj,hq'.trans (by linarith [show 0 ≤ (log X)^b by positivity]),β+α,?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add hβ hh).trans
      (by rw [←add_div];exact div_le_div_of_nonneg_right ht (by positivity)))
  rw [he,←e_add,add_assoc]

def FourierMinor (X N a : ℕ) (G : ℕ → ℝ) (K : ℝ) :=
  ∀ v : ℂ, ‖v‖=1 → ¬Major X a v → ‖linearSum G 0 N v‖ ≤ K

lemma minor_either (hx : 0<X) (hl : 2 ≤ log X)
    (hr : r ≤ N) (hu : ‖u‖=1) (hs : ¬Major X (boosted a b) u)
    (h : FourierMinor X N a G (X/(log X)^b)) (k : ZMod N) :
    ‖cFreq (cyclic G u) k‖ ≤ X/(log X)^b ∨
    ‖chirp (sliceIndex N 0 r) k‖ ≤ X/(log X)^b := by
  have hp : 0 < (X:ℝ)/(log X)^b := by positivity
  by_cases hd : ‖1 - ZMod.stdAddChar k‖ ≤ 2/(X/(log X)^b)
  · left
    rw [cyclic_freq]
    apply h _ (by rw [norm_mul,phase_norm,hu,one_mul])
    intro hm
    have hi := major_move hx hl (phase_norm k) hd hm
    rw [mul_assoc,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,mul_one] at hi
    exact hs hi
  right
  have he := lt_of_not_ge hd
  have hk : 0 < ‖1-ZMod.stdAddChar k‖ := lt_trans (by positivity) he
  apply (mul_le_mul_iff_left₀ hk).mp
  rw [mul_comm ((X:ℝ)/(log X)^b)]
  exact (chirp_geometric hr k).trans ((div_lt_iff₀ hp).mp he).le

#print axioms minor_either
end
end Barycenter.Correlation


-- WPartial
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

variable {a r n : ℕ} {G : ℕ → ℝ}


omit [NeZero N] in
lemma final_slice (hg : ∀ x<N, |G x| ≤ 1) (hu : ‖u‖=1)
    (hm : m ≤ N) (hr : N ≤ m+r) :
    ‖linearSum G 0 m u‖ ≤ ‖linearSum G 0 N u‖ + r := by
  let F := fun n : ℕ => (G n:ℂ) * u^n
  have he : linearSum G 0 N u = linearSum G 0 m u +
      ∑ i∈range (N-m),F (m+i) := by
    simpa only [linearSum,F,zero_add,Nat.add_sub_of_le hm] using sum_range_add F m (N-m)
  have hh (i : ℕ) (hi : i∈range (N-m)) : ‖F (m+i)‖ ≤ 1 := by
    have := mem_range.mp hi
    rw [show F (m+i)=(G (m+i):ℂ)*u^(m+i) by rfl,norm_mul,norm_pow,hu,one_pow,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact hg _ (by omega)
  have hs : ‖∑ i∈range (N-m),F (m+i)‖ ≤ (r:ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_range,mul_one]
    exact_mod_cast (show N-m ≤ r by omega)
  conv_lhs => rw [show linearSum G 0 m u = linearSum G 0 N u -
    ∑ i∈range (N-m),F (m+i) by rw [he,add_sub_cancel_right]]
  exact (norm_sub_le _ _).trans (add_le_add_right hs _)

lemma interval_scale {W r T Y : ℝ} (hw : 0 < W) (hr : 0 < r) (ht : 1 ≤ T)
    (h₁ : r*T ≤ W) (h₂ : W ≤ 2*r*T)
    (hs : r*Y ≤ 2*(W/T^2)*(10*W)+2*r^2) : Y ≤ 42*W/T := by
  have hp : 0 < T := by linarith
  apply (mul_le_mul_iff_right₀ hr).mp
  refine hs.trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₂ hw.le,
    mul_le_mul_of_nonneg_right h₁ (show 0≤r*T by positivity)]

lemma final_scale {W r T : ℝ} (hw : 0 < W) (_hr : 0 < r) (ht : 1 ≤ T)
    (h₁ : r*T ≤ W) : W/T^2 + r ≤ 42*W/T := by
  have hp : 0 < T := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,mul_le_mul_of_nonneg_right ht hw.le,hw]

def stepLog (b : ℕ) := 2*(b+4)

lemma partial_minor (hx : 0<X) (hl : 2 ≤ log X) (hv : (log X)^(b+4) ≤ X)
    (hg : ∀ x<10*X, |G x| ≤ 1) (hu : ‖u‖=1)
    (hs : ¬Major X (boosted a (stepLog b)) u)
    (h : FourierMinor X (10*X) a G (X/(log X)^(stepLog b))) (hm : m ≤ 10*X) :
    ‖linearSum G 0 m u‖ ≤ 42*X/(log X)^(b+4) := by
  let _ : NeZero (10*X) := ⟨by omega⟩
  have ht : 1 ≤ (log X)^(b+4) := one_le_pow₀ (by linarith)
  obtain ⟨r,hr,hr',h₁,h₂⟩ := select_r ht hv
  by_cases hw : m+r ≤ 10*X
  · have hh := interval_either hw (by positivity : 0 ≤ (X:ℝ)/(log X)^(stepLog b)) hg
      (minor_either hx hl (by omega) hu hs h) hu
    rw [stepLog,mul_comm (2:ℕ),pow_mul,Nat.cast_mul,Nat.cast_ofNat] at hh
    exact interval_scale (by positivity) (by positivity) ht h₁ h₂ hh
  have hm' : ¬Major X a u := fun h' => hs (major_mono (by linarith)
    (by unfold boosted;omega) h')
  have hh := h u hu hm'
  rw [stepLog,mul_comm (2:ℕ),pow_mul] at hh
  exact (final_slice hg hu hm (by omega : 10*X ≤ m+r)).trans
    ((add_le_add_left hh _).trans (final_scale (by positivity) (by positivity) ht h₁))

#print axioms partial_minor
end
end Barycenter.Correlation


-- WAbel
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

variable {a r n : ℕ} {G : ℕ → ℝ}

open AnalyticNumberTheory.AnalyticTools.Summation

def indicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

def logWeight (h n : ℕ) := log n * log (n+h:ℕ)

lemma ind_cap (h n : ℕ) : |delta indicator h n| ≤ 1 := by
  unfold delta indicator
  split_ifs <;> norm_num

lemma ind_zero (h : ℕ) : delta indicator h 0 = 0 := by simp [delta,indicator,Nat.not_prime_zero]

lemma factor_theta (h n : ℕ) :
    delta theta h n = delta indicator h n * logWeight h n := by
  unfold delta indicator theta logWeight
  split_ifs <;> ring

lemma log_natural_mono (n : ℕ) : log n ≤ log (n+1:ℕ) := by
  by_cases h : n = 0
  · simp [h]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)

lemma log_increment (h n : ℕ) : logWeight h n ≤ logWeight h (n+1) := by
  unfold logWeight
  rw [add_right_comm n 1 h]
  exact mul_le_mul (log_natural_mono n) (log_natural_mono _) (log_natCast_nonneg _)
    (log_natCast_nonneg _)

lemma log_weight_cap (hx : 11 ≤ X) (hh : h ≤ X) (hn : n < 10*X) :
    logWeight h n ≤ (2*log X)^2 := by
  have hs (r : ℕ) (hr : r < 11*X) : log r ≤ 2*log X := by
    by_cases ht : r=0
    · rw [ht,Nat.cast_zero,Real.log_zero]
      exact mul_nonneg (by norm_num) (log_natCast_nonneg X)
    rw [two_mul,← Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show r ≤ X*X by nlinarith))
  rw [logWeight,sq]
  exact mul_le_mul (hs n (by omega)) (hs (n+h) (by omega))
    (log_natCast_nonneg _) (mul_nonneg (by norm_num) (log_natCast_nonneg X))

lemma abel_bound (F : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ n, w n ≤ w (n+1))
    (hw' : ∀ n, 0 ≤ w n) (hm : 1 ≤ m) (hk : 0 ≤ K)
    (hf : ∀ n ≤ m, ‖∑ i∈Icc 1 n, F i‖ ≤ K) :
    ‖∑ i∈Icc 1 m,F i * (w i:ℂ)‖ ≤ 2*K*w m := by
  rw [abel_discrete_Icc_one]
  refine (norm_sub_le _ _).trans ?_
  have hh (i : ℕ) (hi : i∈Ico 1 m) :
      ‖(∑ j∈Icc 1 i, F j)*((w (i+1):ℂ)-(w i:ℂ))‖ ≤ K*(w (i+1)-w i) := by
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hw i))]
    exact mul_le_mul_of_nonneg_right (hf i (mem_Ico.mp hi).2.le) (sub_nonneg.mpr (hw i))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw' m)]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hf m le_rfl) (hw' m))
    ((norm_sum_le _ _).trans (sum_le_sum hh))).trans ?_
  rw [←mul_sum,sum_Ico_sub w hm]
  linarith only [mul_nonneg hk (hw' 1)]

lemma interval_zero (F : ℕ → ℝ) (hf : F 0=0) (u : ℂ) (n : ℕ) :
    linearSum F 0 (n+1) u = ∑ i∈Icc 1 n,(F i:ℂ)*u^i := by
  rw [linearSum,show range (n+1)=insert 0 (Icc 1 n) by
    ext i; simp only [mem_range,mem_insert,mem_Icc];omega,
    sum_insert (by simp)]
  simp only [zero_add,hf,Complex.ofReal_zero,zero_mul]

lemma weighted_transfer (hx : 11 ≤ X) (hh : h ≤ X) (hk : 0 ≤ K)
    (hs : ∀ m≤10*X, ‖linearSum (delta indicator h) 0 m u‖ ≤ K) :
    ‖linearSum (delta theta h) 0 (10*X) u‖ ≤ 2*K*(2*log X)^2 := by
  let F := fun i : ℕ => (delta indicator h i:ℂ)*u^i
  let m := 10*X-1
  have hi : m+1=10*X := by unfold m;omega
  have hf (i : ℕ) (hu : i ≤ m) : ‖∑ j∈Icc 1 i,F j‖ ≤ K := by
    have hv := hs (i+1) (by omega)
    rw [interval_zero _ (ind_zero h)] at hv
    exact hv
  have hw : ∀ i, 0 ≤ logWeight h i :=
    fun i => mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  have he : linearSum (delta theta h) 0 (10*X) u = ∑ i∈Icc 1 m, F i * (logWeight h i:ℂ) := by
    rw [←hi,interval_zero _ (by rw [factor_theta,ind_zero,zero_mul])]
    refine sum_congr rfl fun i _ => ?_
    rw [factor_theta,Complex.ofReal_mul]
    unfold F
    ring
  rw [he]
  exact (abel_bound F _ (log_increment h) hw (by omega) hk hf).trans
    (mul_le_mul_of_nonneg_left (log_weight_cap hx hh (by omega)) (by positivity))

#print axioms weighted_transfer
end
end Barycenter.Correlation


-- WFinal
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

variable {a r n : ℕ} {G : ℕ → ℝ}


def PlainTest (X b a : ℕ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)/(log X)^b ∧
    ∀ h<4*(X/64), 0<h → 2 ∣ h → h∉E →
      FourierMinor X (10*X) a (delta indicator h) (X/(log X)^b)

def PlainCancellation : Prop :=
  ∀ b : ℕ, ∃ a : ℕ, ∀ᶠ X : ℕ in atTop, PlainTest X b a

lemma weighted_scale (hl : 1000000 ≤ log X) (b : ℕ) :
    2*(42*X/(log X)^(b+4))*(2*log X)^2 ≤ X/(log X)^b := by
  have hX : 0 < X := Nat.pos_of_ne_zero (by
    intro h
    rw [h,Nat.cast_zero,Real.log_zero] at hl
    linarith)
  have hp : 0 < log X := by linarith
  rw [pow_add _ b 4]
  field_simp
  nlinarith

lemma weighted_plain (hx : 11 ≤ X) (hl : 1000000 ≤ log X) (hv : (log X)^(b+4) ≤ X)
    (hs : PlainTest X (stepLog b) a) : PairMinor X b (boosted a (stepLog b)) := by
  obtain ⟨E,hE,he⟩ := hs
  refine ⟨E,hE.trans ?_,?_⟩
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith) (by unfold stepLog;omega))
  intro h hh hn hd hi u hu hc
  have ht (m : ℕ) (hm : m≤10*X) :=
    partial_minor (by omega) (by linarith) hv (fun i _ => ind_cap h i) hu hc (he h hh hn hd hi) hm
  exact (weighted_transfer hx (by omega) (by positivity) ht).trans (weighted_scale hl b)

lemma log_room (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, (log X)^(b+4) ≤ X := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [log_event b,hg.eventually_ge_atTop 2] with X hs hl
  change 2 ≤ log X at hl
  exact (pow_le_pow_right₀ (by linarith : 1 ≤ log X) (by omega : b+4 ≤ 8*b+13)).trans
    (hs.trans (by exact_mod_cast (show X/64 ≤ X by omega)))

theorem prime_of_plain (hs : PlainCancellation) : PrimeCancellation := by
  intro b
  obtain ⟨a,ha⟩ := hs (stepLog b)
  refine ⟨boosted a (stepLog b),?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,log_room b,eventually_ge_atTop (11:ℕ),hg.eventually_ge_atTop 1000000]
    with X h hv hx hl
  exact weighted_plain hx hl hv h

theorem dyadic_of_plain (hs : PlainCancellation) : DyadicUniformity :=
  dyadic_of_prime (prime_of_plain hs)

#print axioms prime_of_plain
#print axioms dyadic_of_plain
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

theorem plain_rows (h : PlainCancellation) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) :=
  quantitative_rows (dyadic_of_plain h) a b

theorem plain_third (h : PlainCancellation) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) :=
  one_third (dyadic_of_plain h)

#print axioms plain_rows
#print axioms plain_third
end
end Barycenter.Correlation
