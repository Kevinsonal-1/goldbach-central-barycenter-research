-- Conditional route to genuine fourth primes via twisted two-point correlations.
-- Uses Quantitative from ../barycenter-gowers and its documented prerequisites.
import Quantitative

-- FBase
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


def freq (f : ZMod N → ℝ) (k : ZMod N) :=
  ∑ x : ZMod N, (f x:ℂ) * ZMod.stdAddChar (x*k)

def auto (f : ZMod N → ℝ) (h : ZMod N) := ∑ x : ZMod N, diff f h x

lemma phase_neg (x : ZMod N) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply]
  exact (Circle.coe_inv_eq_conj _).symm

lemma auto_freq (f : ZMod N → ℝ) (k : ZMod N) :
    ((‖freq f k‖^2:ℝ):ℂ) = freq (auto f) k := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
  unfold freq
  rw [map_sum,sum_mul]
  unfold auto
  simp only [Complex.ofReal_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul,Complex.conj_ofReal,phase_neg,mul_sum]
  let g := fun y : ZMod N => (f x:ℂ)*ZMod.stdAddChar (-(x*k)) * ((f y:ℂ)*ZMod.stdAddChar (y*k))
  have hs : ∑ y,g y = ∑ h,g (x+h) := (Equiv.sum_comp (Equiv.addLeft x) g).symm
  refine hs.trans ?_
  refine sum_congr rfl fun h _ => ?_
  unfold g diff
  rw [Complex.ofReal_mul,add_mul,AddChar.map_add_eq_mul]
  have hc : ZMod.stdAddChar (-(x*k))*ZMod.stdAddChar (x*k) = 1 := by
    rw [← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
  calc
    _ = ((f x:ℂ)*f (x+h)*ZMod.stdAddChar (h*k))*(ZMod.stdAddChar (-(x*k))*ZMod.stdAddChar (x*k)) := by ring
    _ = _ := by rw [hc,mul_one]

lemma freq_sum (f : ZMod N → ℝ) :
    ∑ k : ZMod N, freq f k = (N:ℂ)*f 0 := by
  have h (x : ZMod N) : ∑ k, ZMod.stdAddChar (x*k) = if x=0 then (N:ℂ) else 0 := by
    split
    next e => simp only [e,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    next ne => exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ne)
  unfold freq
  rw [sum_comm]
  simp only [← mul_sum,h,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mul_comm]

lemma energy (f : ZMod N → ℝ) :
    ∑ k : ZMod N, ‖freq f k‖^2 = (N:ℝ)*(∑ x : ZMod N,(f x)^2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [auto_freq]
  rw [freq_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp only [auto,diff,add_zero,sq]

#print axioms auto_freq
#print axioms energy
end
end Barycenter.Correlation


-- FCube
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


lemma fourth (f : ZMod N → ℝ) :
    ∑ k : ZMod N, ‖freq f k‖^4 = (N:ℝ)*(∑ x : ZMod N,(auto f x)^2) := by
  rw [← energy (auto f)]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← auto_freq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  ring

lemma cube_auto (f : ZMod N → ℝ) :
    Uniform.cube f = ∑ h : ZMod N,∑ v : ZMod N, (auto (diff f h) v)^2 := by
  unfold Uniform.cube
  refine sum_congr rfl fun h _ => sum_congr rfl fun v _ => ?_
  rw [auto,expand,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rfl

def derivativeMoment (f : ZMod N → ℝ) (h : ZMod N) :=
   ∑ k : ZMod N, ‖freq (diff f h) k‖^4

theorem cube_fourier (f : ZMod N → ℝ) :
    (N:ℝ) * Uniform.cube f = ∑ h : ZMod N, derivativeMoment f h := by
  rw [cube_auto,mul_sum]
  exact sum_congr rfl fun h _ => (fourth (diff f h)).symm

theorem small_iff_fourier (f : ZMod N → ℝ) (δ : ℝ) :
    Uniform.small f δ ↔ ∑ h : ZMod N, derivativeMoment f h ≤ δ^8*(N:ℝ)^5 := by
  rw [Uniform.small,← cube_fourier,ZMod.card,show δ^8*(N:ℝ)^5=N*(δ^8*(N:ℝ)^4) by ring]
  exact (mul_le_mul_iff_right₀ (show 0 < (N:ℝ) by exact_mod_cast NeZero.pos N)).symm

#print axioms cube_fourier
#print axioms small_iff_fourier
end
end Barycenter.Correlation


-- FBounds
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


lemma freq_le (hf : cap f L) (k : ZMod N) : ‖freq f k‖ ≤ (N:ℝ)*L := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one,Complex.norm_real,
    Real.norm_eq_abs]
  exact (sum_le_sum (s:=univ) (fun i _ => hf i)).trans_eq
    (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul])

lemma energy_le (hf : cap f L) :
    ∑ k : ZMod N, ‖freq f k‖^2 ≤ (N:ℝ)^2*L^2 := by
  rw [energy,sq (N:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh (x : ZMod N) (_ : x∈univ) : (f x)^2 ≤ L^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul])

lemma fourth_le (hf : cap f L) (hs : ∀ k : ZMod N, ‖freq f k‖ ≤ (N:ℝ)*η) :
    ∑ k : ZMod N, ‖freq f k‖^4 ≤ (N:ℝ)^4*η^2*L^2 := by
  have hh (k : ZMod N) (_ : k∈univ) :
      ‖freq f k‖^4 ≤ ((N:ℝ)*η)^2*‖freq f k‖^2 := by
    rw [show 4=2+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hs k) _) (sq_nonneg _)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (energy_le hf) (sq_nonneg _)).trans_eq (by ring)

def Exceptional (f : ZMod N → ℝ) (η : ℝ) (E : Finset (ZMod N)) :=
  ∀ h : ZMod N, h∉E → ∀ k : ZMod N, ‖freq (diff f h) k‖ ≤ (N:ℝ)*η

lemma derivative_bound (hf : cap f L) {E : Finset (ZMod N)} (he : Exceptional f η E) :
    ∑ h : ZMod N, derivativeMoment f h ≤
      (N:ℝ)^5*η^2*L^4 + E.card*(N:ℝ)^4*L^8 := by
  have hh (h : ZMod N) (_ : h∈univ) :
      derivativeMoment f h ≤ (N:ℝ)^4*η^2*L^4 +
        (if h∈E then (N:ℝ)^4*L^8 else 0) := by
    split
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      exact (fourth_le (hf.diffsq h) (freq_le (hf.diffsq h))).trans_eq (by ring)
    next ht =>
      rw [add_zero]
      exact (fourth_le (hf.diffsq h) (he h ht)).trans_eq (by ring)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← sum_filter,show (univ.filter fun h => h∈E) = E by ext;simp,
    sum_const,sum_const,card_univ,ZMod.card,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem small_of_few (hf : cap f L) {E : Finset (ZMod N)}
    (he : Exceptional f η E) (hE : (E.card:ℝ) ≤ K*N) (h : η^2*L^4 + K*L^8 ≤ δ^8) :
    Uniform.small f δ := by
  rw [small_iff_fourier]
  refine (derivative_bound hf he).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hE (show 0 ≤ (N:ℝ)^4*L^8 by positivity),
    mul_le_mul_of_nonneg_right h (show 0 ≤ (N:ℝ)^5 by positivity)]

#print axioms fourth_le
#print axioms small_of_few
end
end Barycenter.Correlation


-- FInterval

-- FConvolution
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


def cFreq (F : ZMod N → ℂ) (k : ZMod N) :=
  ∑ x : ZMod N, F x * ZMod.stdAddChar (-(x*k))

lemma invert (F : ZMod N → ℂ) (a : ZMod N) :
    (N:ℂ)*F a = ∑ k : ZMod N,cFreq F k * ZMod.stdAddChar (a*k) := by
  have hh := congrFun (ZMod.dft_dft F) (-a)
  rw [neg_neg] at hh
  rw [← smul_eq_mul,← hh,ZMod.dft_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_neg,neg_neg,mul_comm k a,smul_eq_mul,mul_comm,ZMod.dft_apply]
  unfold cFreq
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul,mul_comm]

def chirp (S : Finset (ZMod N)) (k : ZMod N) :=
  ∑ x∈S,ZMod.stdAddChar (x*k)

lemma chirp_energy (S : Finset (ZMod N)) :
    ∑ k : ZMod N, ‖chirp S k‖^2 = (N:ℝ)*S.card := by
  let f : ZMod N → ℝ := fun x => if x∈S then 1 else 0
  have hh : freq f = chirp S := by
    funext k
    have hm (x : ZMod N) : (f x:ℂ)=if x∈S then 1 else 0 := by
      unfold f
      split <;> simp
    simp [freq,hm,chirp,ite_mul]
  rw [← hh,energy]
  simp [f,ite_pow]

lemma chirp_cost (U V : Finset (ZMod N)) :
    ∑ k : ZMod N, ‖chirp U k‖*‖chirp V k‖ ≤
      (N:ℝ)*Real.sqrt ((U.card:ℝ)*V.card) := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖chirp U k‖) (fun k => ‖chirp V k‖)).trans ?_
  rw [chirp_energy,chirp_energy,mul_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

lemma expand_conv (F : ZMod N → ℂ) (U V : Finset (ZMod N)) :
    (N:ℂ)*(∑ x∈U,∑ y∈V,F (x+y)) =
      ∑ k : ZMod N,cFreq F k * (chirp U k*chirp V k) := by
  simp_rw [mul_sum,invert]
  conv_rhs =>
    simp only [chirp,sum_mul,mul_sum]
  rw [sum_comm (s:=univ) (t:=V),sum_comm (s:=U) (t:=V)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  rw [add_mul,AddChar.map_add_eq_mul]

theorem conv_le (F : ZMod N → ℂ) (U V : Finset (ZMod N)) (hK : 0 ≤ K)
    (h : ∀ k : ZMod N, ‖cFreq F k‖ ≤ K) :
    ‖∑ x∈U,∑ y∈V,F (x+y)‖ ≤ K * Real.sqrt ((U.card:ℝ)*V.card) := by
  have hv := norm_sum_le (univ : Finset (ZMod N)) (fun k => cFreq F k*(chirp U k*chirp V k))
  rw [← expand_conv,norm_mul,Complex.norm_natCast] at hv
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by exact_mod_cast NeZero.pos N)
  refine hv.trans ?_
  simp only [norm_mul]
  have hc (k : ZMod N) (_ : k ∈ univ) :
      ‖cFreq F k‖*(‖chirp U k‖*‖chirp V k‖) ≤ K*(‖chirp U k‖*‖chirp V k‖) :=
    mul_le_mul_of_nonneg_right (h k) (by positivity)
  refine (sum_le_sum hc).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (chirp_cost U V) hK).trans_eq (by ring)

#print axioms conv_le
end
end Barycenter.Correlation


-- FPhase
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


lemma phase_pow (k : ZMod N) (j : ℕ) :
    ZMod.stdAddChar ((j:ZMod N)*k) = (ZMod.stdAddChar k)^j := by
  induction j with
  | zero => simp [AddChar.map_zero_eq_one]
  | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,AddChar.map_add_eq_mul,ih,pow_succ]

lemma phase_norm (k : ZMod N) : ‖ZMod.stdAddChar k‖ = 1 := Circle.norm_coe _

lemma phase_shift (k : ZMod N) (a b : ℕ) :
    ZMod.stdAddChar (((a:ZMod N)-(b:ZMod N))*k) =
      (ZMod.stdAddChar k)^a * ZMod.stdAddChar (-((b:ZMod N)*k)) := by
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,phase_pow]

lemma minus_abs (f : ZMod N → ℝ) (k : ZMod N) :
    ‖freq f (-k)‖ = ‖freq f k‖ := by
  have hs : freq f (-k) = conj (freq f k) := by
    simp only [freq,map_sum,map_mul,Complex.conj_ofReal,phase_neg,mul_neg]
  rw [hs,Complex.norm_conj]

lemma backward_abs (f : ZMod N → ℝ) (h k : ZMod N) :
    ‖freq (diff f (-h)) k‖ = ‖freq (diff f h) k‖ := by
  have hs : freq (diff f (-h)) k = freq (diff f h) k * ZMod.stdAddChar (h*k) := by
    unfold freq
    rw [sum_mul]
    let g := fun x : ZMod N => ((diff f (-h) x:ℝ):ℂ)*ZMod.stdAddChar (x*k)
    have hv : ∑ x,g x = ∑ x,g (x+h) := (Equiv.sum_comp (Equiv.addRight h) g).symm
    refine hv.trans (sum_congr rfl fun x _ => ?_)
    unfold g diff
    rw [add_neg_cancel_right,add_mul,AddChar.map_add_eq_mul,mul_comm (f (x+h)),mul_assoc]
  rw [hs,norm_mul,phase_norm,mul_one]

omit [NeZero N] in
lemma val_range {U : Finset ℕ} (hU : ∀ x∈U, x<N) (F : ZMod N → ℂ) :
    ∑ x ∈ U.image (fun x : ℕ => (x:ZMod N)), F x = ∑ x∈U, F x := by
  refine sum_image ?_
  intro a ha b hb h
  have hh := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (hU a ha),ZMod.val_natCast_of_lt (hU b hb)] at hh

omit [NeZero N] in
lemma val_card {U : Finset ℕ} (hU : ∀ x∈U, x<N) :
    (U.image (fun x : ℕ => (x:ZMod N))).card = U.card := by
  apply card_image_of_injOn
  intro a ha b hb h
  have hh := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (hU a ha),ZMod.val_natCast_of_lt (hU b hb)] at hh

lemma univ_nat (F : ZMod N → ℂ) :
    ∑ x : ZMod N,F x = ∑ x∈range N, F x := by
  have hh : (range N).image (fun x : ℕ => (x:ZMod N)) = univ := by
    ext x
    exact iff_of_true (mem_image.mpr ⟨x.val,mem_range.mpr (ZMod.val_lt x),ZMod.natCast_zmod_val x⟩)
      (mem_univ _)
  rw [← hh]
  exact val_range (fun _ h => mem_range.mp h) F

#print axioms backward_abs
#print axioms univ_nat
end
end Barycenter.Correlation


-- FSlide
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


variable {W a m r : ℕ} {G : ℕ → ℂ}

lemma drift_eq (G : ℕ → ℂ) (a m r : ℕ) :
    (∑ i∈range m,G (a+i)) - (∑ i∈range m,G (a+i+r)) =
     (∑ i∈range r,G (a+i)) - (∑ i∈range r,G (a+m+i)) := by
  let F : ℕ → ℂ := fun i => G (a+i)
  have hh := sum_range_add F m r
  rw [add_comm m r, sum_range_add] at hh
  rw [sub_eq_sub_iff_add_eq_add]
  unfold F at hh
  simp only [← add_assoc] at hh
  exact hh.symm.trans (by
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [add_right_comm a r i])

lemma drift (h : a+m+r ≤ W) (hg : ∀ x<W, ‖G x‖ ≤ L) :
    ‖(∑ i∈range m,G (a+i)) - (∑ i∈range m,G (a+i+r))‖ ≤ 2*r*L := by
  rw [drift_eq]
  have hs (b : ℕ) (hb : b+r ≤ W) :
      ‖∑ i∈range r,G (b+i)‖ ≤ r*L := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun i hi => hg (b+i) (by have := mem_range.mp hi;omega)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (hs a (by omega)) (hs (a+m) h)).trans_eq ?_)
  ring

lemma slide (h : a+m+r ≤ W) (hg : ∀ x<W, ‖G x‖ ≤ L) (hl : 0 ≤ L) :
    (r:ℝ)*‖∑ i∈range m,G (a+i)‖ ≤
      ‖∑ i∈range m,∑ s∈range r,G (a+i+s)‖ + 2*(r:ℝ)^2*L := by
  let Y := ∑ i∈range m,G (a+i)
  let Z (s : ℕ) := ∑ i∈range m,G (a+i+s)
  have hs (s : ℕ) (hs : s ∈ range r) : ‖Y - Z s‖ ≤ 2*r*L := by
    have he := mem_range.mp hs
    exact (drift (r:=s) (by omega) hg).trans (by gcongr)
  have hh := (norm_sum_le (range r) (fun s => Y-Z s)).trans (sum_le_sum hs)
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
  have hu := (norm_le_norm_sub_add ((r:ℂ)*Y) (∑ s∈range r,Z s)).trans (add_le_add_left hh _)
  rw [norm_mul,Complex.norm_natCast] at hu
  rw [sum_comm]
  refine hu.trans ?_
  unfold Z
  exact le_of_eq (by ring)

#print axioms slide
end
end Barycenter.Correlation


-- FNatConv
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


variable {a m r : ℕ} {G : ℕ → ℝ} {u : ℂ}

def linearSum (G : ℕ → ℝ) (a m : ℕ) (u : ℂ) :=
  ∑ x∈range m, (G (a+x):ℂ) * u^(a+x)

def cyclic (G : ℕ → ℝ) (u : ℂ) (x : ZMod N) :=
  (G x.val : ℂ) * u^x.val

lemma cyclic_freq (G : ℕ → ℝ) (u : ℂ) (k : ZMod N) :
    cFreq (cyclic G u) k = linearSum G 0 N (u * ZMod.stdAddChar (-k)) := by
  rw [cFreq,univ_nat,linearSum]
  refine sum_congr rfl fun i hi => ?_
  unfold cyclic
  rw [ZMod.val_natCast_of_lt (mem_range.mp hi),zero_add,mul_pow,← phase_pow,mul_neg,mul_assoc]

def sliceIndex (N a m : ℕ) := (range m).image (fun i : ℕ => ((a+i:ℕ):ZMod N))

omit [NeZero N] in
lemma slice_inj (h : a+m ≤ N) :
    Set.InjOn (fun i : ℕ => ((a+i:ℕ):ZMod N)) (↑(range m):Set ℕ) := by
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega : a+i<N),ZMod.val_natCast_of_lt (by omega : a+j<N)] at hh
  omega

omit [NeZero N] in
lemma cyclic_total (F : ℕ → ℂ) (h : a+m+r ≤ N) :
    (∑ x ∈ sliceIndex N a m, ∑ y ∈ sliceIndex N 0 r,F (x+y).val) =
    ∑ i∈range m, ∑ j∈range r,F (a+i+j) := by
  unfold sliceIndex
  rw [sum_image (slice_inj (by omega : a+m≤N))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_image (slice_inj (by omega : 0+r≤N))]
  refine sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rw [zero_add,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega : a+i+j<N)]

lemma smooth_le (h : a+m+r ≤ N) (hk : 0 ≤ K)
    (hg : ∀ v : ℂ, ‖v‖=1 → ‖linearSum G 0 N v‖ ≤ K) (hu : ‖u‖=1) :
    ‖∑ i∈range m, ∑ j∈range r,(G (a+i+j):ℂ)*u^(a+i+j)‖ ≤
      K*Real.sqrt ((m:ℝ)*r) := by
  have hh : ∀ k : ZMod N, ‖cFreq (cyclic G u) k‖ ≤ K := by
    intro k
    rw [cyclic_freq]
    exact hg _ (by rw [norm_mul,phase_norm,hu,one_mul])
  have hc := conv_le (cyclic G u) (sliceIndex N a m) (sliceIndex N 0 r) hk hh
  rw [← cyclic_total (fun i => (G i:ℂ)*u^i) h]
  have hs {b c : ℕ} (hb : b+c ≤ N) : (sliceIndex N b c).card = c := by
    rw [sliceIndex,card_image_of_injOn (slice_inj hb),card_range]
  rw [hs (by omega : a+m ≤ N),hs (by omega : 0+r≤N)] at hc
  exact hc

theorem interval_le (h : a+m+r ≤ N) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hc : ∀ x<N, |G x| ≤ L)
    (hg : ∀ v : ℂ, ‖v‖=1 → ‖linearSum G 0 N v‖ ≤ K) (hu : ‖u‖=1) :
    (r:ℝ)*‖linearSum G a m u‖ ≤ K*Real.sqrt ((m:ℝ)*r)+2*(r:ℝ)^2*L := by
  have hv (x : ℕ) (hx : x<N) : ‖(G x:ℂ)*u^x‖ ≤ L := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,hu,one_pow,mul_one]
    exact hc x hx
  exact (slide h hv hl).trans (add_le_add_left (smooth_le h hk hg hu) _)

#print axioms smooth_le
#print axioms interval_le
end
end Barycenter.Correlation


-- FLocal

-- FPlace
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


variable {H a J h : ℕ} {w : ℕ → ℝ}

def place (w : ℕ → ℝ) (a H : ℕ) (x : Cycle H) :=
  if x.val < 4*H then w (a+x.val) else 0

def delta (w : ℕ → ℝ) (h i : ℕ) := w i * w (i+h)

lemma place_shift (w v : ℕ → ℝ) (J H : ℕ) :
    liftAt w J H - liftAt v J H =
    fun x : Cycle H => place (w-v) (J-H) H (x+H) := by
  funext x
  simp only [Pi.sub_apply,liftAt,place]
  split <;> simp

lemma translate (f : ZMod N → ℝ) (s : ZMod N) :
    Uniform.cube (fun x => f (x+s)) = Uniform.cube f := by
  rw [cube_auto,cube_auto]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  unfold auto
  rw [← Uniform.sum_translate' s (diff (diff f i) j)]
  refine sum_congr rfl fun x _ => ?_
  simp only [diff,add_comm,add_left_comm]

lemma place_cap (hc : ∀ n<a+4*H, |w n| ≤ L) (hl : 0 ≤ L) :
    cap (place w a H) L := by
  intro x
  unfold place
  split
  next h => exact hc _ (by omega)
  next => rwa [abs_zero]

lemma place_diff (w : ℕ → ℝ) (a H : ℕ) {h : ℕ} (hh : h < 4*H) (x : Cycle H) :
    diff (place w a H) (h:Cycle H) x =
      if x.val < 4*H-h then delta w h (a+x.val) else 0 := by
  unfold diff place
  by_cases hx : x.val < 4*H
  · have hv : (x+h).val=x.val+h := by
      have he : x+(h:Cycle H) = ((x.val+h:ℕ):Cycle H) := by rw [Nat.cast_add,ZMod.natCast_zmod_val]
      rw [he,ZMod.val_natCast_of_lt (by omega)]
    simp only [ite_eq_left hx,hv,show x.val+h<4*H ↔ x.val<4*H-h by omega]
    split <;> simp [delta,add_assoc]
  rw [ite_eq_right hx,zero_mul,ite_eq_right (show ¬x.val<4*H-h by omega)]

lemma place_gap (w : ℕ → ℝ) (a H : ℕ) (h : Cycle H) (hh : 4*H ≤ h.val)
    (hu : h.val + 4*H ≤ 16*H+1) (k : Cycle H) :
    freq (diff (place w a H) h) k = 0 := by
  refine sum_eq_zero fun x _ => ?_
  have he : diff (place w a H) h x = 0 := by
    unfold diff place
    by_cases hx : x.val < 4*H
    · have hv : (x+h).val=x.val+h.val := by
        have he : x+h = ((x.val+h.val:ℕ):Cycle H) := by rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
        rw [he,ZMod.val_natCast_of_lt (by omega)]
      rw [hv,ite_eq_right (show ¬x.val+h.val<4*H by omega),mul_zero]
    rw [ite_eq_right hx,zero_mul]
  rw [he,Complex.ofReal_zero,zero_mul]

lemma place_sum (w : ℕ → ℝ) (a H : ℕ) {h : ℕ} (hh : h < 4*H) (k : Cycle H) :
    ‖freq (diff (place w a H) (h:Cycle H)) k‖ =
      ‖linearSum (delta w h) a (4*H-h) (ZMod.stdAddChar k)‖ := by
  have eq : freq (diff (place w a H) (h:Cycle H)) k * (ZMod.stdAddChar k)^a =
      linearSum (delta w h) a (4*H-h) (ZMod.stdAddChar k) := by
    rw [freq,univ_nat,sum_mul]
    let F := fun i : ℕ =>
      ((diff (place w a H) (h:Cycle H) (i:Cycle H):ℝ):ℂ) *
        ZMod.stdAddChar ((i:Cycle H)*k) * (ZMod.stdAddChar k)^a
    have hs : ∑ i∈range (16*H+1), F i = ∑ i∈range (4*H-h), F i := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i hi ho
      have hv := mem_range.mp hi
      have hw := mt mem_range.mpr ho
      unfold F
      rw [place_diff _ _ _ hh,ZMod.val_natCast_of_lt hv,ite_eq_right hw,Complex.ofReal_zero,zero_mul,zero_mul]
    refine hs.trans (sum_congr rfl fun i hi => ?_)
    have hv := mem_range.mp hi
    unfold F
    rw [place_diff _ _ _ hh,ZMod.val_natCast_of_lt (by omega : i < 16*H+1),ite_eq_left hv,
      phase_pow,pow_add]
    ring
  simpa only [norm_mul,norm_pow,phase_norm,one_pow,mul_one] using congrArg norm eq

#print axioms translate
#print axioms place_gap
#print axioms place_sum
end
end Barycenter.Correlation


-- FExceptional
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


variable {H a : ℕ} {w : ℕ → ℝ} {E : Finset ℕ}

def liftedErrors (H : ℕ) (E : Finset ℕ) : Finset (Cycle H) :=
  E.image (fun i : ℕ => (i:Cycle H)) ∪ E.image (fun i : ℕ => -(i:Cycle H))

lemma lifted_count (H : ℕ) (E : Finset ℕ) :
    (liftedErrors H E).card ≤ 2*E.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma lifted_few (hη : 0 ≤ η) (he : (E.card:ℝ) ≤ η*H) :
    ((liftedErrors H E).card:ℝ) ≤ η*((16*H+1:ℕ):ℝ) := by
  refine (Nat.cast_le.mpr (lifted_count H E)).trans ?_
  push_cast
  linarith [show 0 ≤ η*H by positivity]

def Local (w : ℕ → ℝ) (a H : ℕ) (η : ℝ) (E : Finset ℕ) :=
  ∀ h<4*H, h∉E → ∀ u : ℂ, ‖u‖=1 →
    ‖linearSum (delta w h) a (4*H-h) u‖ ≤ η*H

lemma place_exc (hη : 0 ≤ η) (h : Local w a H η E) :
    Exceptional (place w a H) η (liftedErrors H E) := by
  intro x hx k
  have hh (i : ℕ) (hi : i<4*H) (he : i∉E) :
      ‖freq (diff (place w a H) (i:Cycle H)) k‖ ≤ ((16*H+1:ℕ):ℝ)*η := by
    rw [place_sum _ _ _ hi]
    refine (h i hi he _ (phase_norm k)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show H≤16*H+1 by omega)) hη
  by_cases hs : x.val < 4*H
  · have he : x.val∉E := fun he => hx (mem_union_left _
      (mem_image.mpr ⟨x.val,he,ZMod.natCast_zmod_val x⟩))
    simpa only [ZMod.natCast_zmod_val] using hh x.val hs he
  by_cases hg : x.val+4*H ≤ 16*H+1
  · rw [place_gap w a H x (by omega) hg k,norm_zero]
    positivity
  let i := 16*H+1-x.val
  have hi : i<4*H := by have := ZMod.val_lt x;unfold i;omega
  have hv : (i:Cycle H) = -x := by
    have hu := ZMod.val_lt x
    unfold i
    rw [Nat.cast_sub hu.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
  have he : i∉E := fun he => hx (mem_union_right _
    (mem_image.mpr ⟨i,he,by rw [hv,neg_neg]⟩))
  have hd := hh i hi he
  rwa [hv,backward_abs] at hd

theorem small_of_local (hη : 0 ≤ η) (hl : 0 ≤ L)
    (hc : ∀ n<a+4*H, |w n| ≤ L)
    (he : (E.card:ℝ) ≤ η*H) (h : Local w a H η E)
    (hd : η^2*L^4 + η*L^8 ≤ δ^8) :
    Uniform.small (place w a H) δ :=
  small_of_few (place_cap hc hl) (place_exc hη h) (lifted_few hη he) hd

#print axioms small_of_local
end
end Barycenter.Correlation


-- FSmoothing
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


variable {a m r H : ℕ} {G : ℕ → ℝ} {u : ℂ}

lemma smooth_algebra {H m r T : ℝ} (hH : 0 ≤ H) (_hm : 0 ≤ m) (hu : m ≤ 4*H)
    (hr : 0 < r) (hv : 1 ≤ K) (hb : r*K ≤ H) (hc : H ≤ 2*r*K)
    (hL : 1 ≤ L) (h : r*T ≤ H/K^2 * Real.sqrt (m*r)+2*r^2*L^2) :
    T ≤ 6*L^2/K*H := by
  have hp : 0 < K := by linarith
  have hs : r ≤ H := (le_mul_of_one_le_right hr.le hv).trans hb
  have hh : Real.sqrt (m*r) ≤ 2*H := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(mul_le_mul hu hs hr.le (by positivity)).trans_eq (by ring)⟩
  have ht := h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ H/K^2)) _)
  have he : H/K^2*(2*H)*K ≤ 4*r*H := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ H*K by positivity)]
  have h₁ : 1 ≤ L^2 := one_le_pow₀ hL
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_right ht hp.le,he,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*r*L^2 by positivity),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r*H by positivity)]

lemma select_r (hv : 1 ≤ K) (hh : K ≤ (H:ℝ)) :
    ∃ r : ℕ, 0 < r ∧ r ≤ H ∧ r*K ≤ (H:ℝ) ∧ (H:ℝ) ≤ 2*r*K := by
  have hp : 0 < K := by linarith
  let r := ⌊(H:ℝ)/K⌋₊
  have hr : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ hp,one_mul];exact hh)
  have hs : (r:ℝ)*K ≤ H := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hu : (r:ℝ) ≤ H := (le_mul_of_one_le_right (by positivity) hv).trans hs
  refine ⟨r,hr,by exact_mod_cast hu,hs,?_⟩
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hu' : (H:ℝ)/K < r+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hp] at hu'
  linarith only [hu',mul_le_mul_of_nonneg_right hr' hp.le]

theorem subinterval (hu : m ≤ 4*H) (h : a+m+H ≤ N)
    (hv : 1 ≤ K) (hh : K ≤ (H:ℝ)) (hl : 1 ≤ L)
    (hc : ∀ x<N, |G x| ≤ L^2)
    (hg : ∀ v : ℂ, ‖v‖=1 → ‖linearSum G 0 N v‖ ≤ H/K^2)
    (hw : ‖u‖=1) :
    ‖linearSum G a m u‖ ≤ 6*L^2/K*H := by
  obtain ⟨r,hr,h₀,h₁,h₂⟩ := select_r hv hh
  have ht := interval_le (by omega : a+m+r ≤ N) (by positivity) (sq_nonneg _) hc hg hw
  exact smooth_algebra (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hu)
    (by positivity) hv h₁ h₂ hl ht

#print axioms subinterval
end
end Barycenter.Correlation


-- FReduction

-- FPower
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


variable {r H X : ℕ}

def slack (r : ℕ) (L : ℝ) := L^(8*r+13)
def spare (r : ℕ) (L : ℝ) := 1/L^(8*r+10)
def aim (r : ℕ) (L : ℝ) := 1/L^r

lemma log_event (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, slack r (log X) ≤ ((X/64:ℕ):ℝ) := by
  let j := 8*r+13
  have h := (isLittleO_log_rpow_rpow_atTop (j:ℝ) zero_lt_one).tendsto_div_nhds_zero
  have h₁ := (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/128))
  filter_upwards [h₁,eventually_ge_atTop (128:ℕ)] with X hh hx
  change (log (X:ℝ))^(j:ℝ)/(X:ℝ)^(1:ℝ)<1/128 at hh
  rw [Real.rpow_one,Real.rpow_natCast,div_lt_iff₀ (by positivity)] at hh
  have h₂ : (X:ℝ) ≤ 128*((X/64:ℕ):ℝ) := by exact_mod_cast (show X≤128*(X/64) by omega)
  change (log X)^j ≤ _
  linarith only [hh,h₂]

lemma power_fit (r : ℕ) (h : 24 ≤ L) :
    1 ≤ slack r L ∧ 0 ≤ spare r L ∧
    1/(slack r L)^2 ≤ spare r L ∧ 6*(2*L)^2/slack r L ≤ spare r L ∧
    spare r L^2*(2*L)^4 + spare r L*(2*L)^8 ≤ (aim r L)^8 := by
  have hp : 0 < L := by linarith
  have h₁ : 1 ≤ L := by linarith
  unfold slack spare aim
  refine ⟨one_le_pow₀ h₁,by positivity,?_,?_,?_⟩
  · rw [← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by omega))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ L^(8*r+10)*L^2 by positivity)
    rw [show 8*r+13=8*r+10+3 by omega,pow_add L (8*r+10)]
    linarith only [hh]
  have h₂ : 1/L^(8*r+10) ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h₁) |>.trans_eq one_div_one
  have h₃ := mul_le_mul (show (1/L^(8*r+10))^2 ≤ 1/L^(8*r+10) from
    by rw [sq];exact mul_le_of_le_one_right (by positivity) h₂)
    (pow_le_pow_right₀ (by linarith : 1 ≤ 2*L) (by decide : 4 ≤ 8)) (by positivity) (by positivity)
  refine (add_le_add_left h₃ _).trans ?_
  rw [← two_mul,div_pow,one_pow,← pow_mul,mul_comm r 8]
  have hl : (512:ℝ) ≤ L^2 := by nlinarith
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    pow_add L (8*r) 10]
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ L^(8*r)*L^8 by positivity)]

lemma balanced_cap {z : ℕ} (hx : 11 ≤ X) (hg : gain z ≤ 2*log X) :
    ∀ n<11*X, |(theta-rough z) n| ≤ 2*log X := by
  have hp := log_natCast_nonneg X
  intro n hn
  have hh : theta n ≤ 2*log X := by
    apply theta_le (by positivity)
    rw [two_mul,exp_add,exp_log (by positivity)]
    exact_mod_cast (show n ≤ X*X by nlinarith)
  have hre := rough_bounds z n
  rw [Pi.sub_apply,abs_le]
  constructor <;> linarith [theta_nonneg n]

#print axioms log_event
#print axioms power_fit
#print axioms balanced_cap
end
end Barycenter.Correlation


-- FGlobal
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


variable {X H a : ℕ} {E : Finset ℕ} {w : ℕ → ℝ}

/-- Uniform in a phase, and with a common shift exception set for all windows. -/
def Long (w : ℕ → ℝ) (X H : ℕ) (K : ℝ) (E : Finset ℕ) :=
  (E.card:ℝ) ≤ H/K^2 ∧ ∀ h<4*H, h∉E → ∀ u : ℂ, ‖u‖=1 →
      ‖linearSum (delta w h) 0 (10*X) u‖ ≤ H/K^2

lemma local_of_long (hx : 0<X) (hw : 5*H ≤ X) (ha : a ≤ 8*X)
    (hv : 1 ≤ K) (hh : K ≤ (H:ℝ)) (hl : 1 ≤ L)
    (hc : ∀ x<11*X, |w x| ≤ L) (hg : Long w X H K E)
    (hη : 6*L^2/K ≤ η) : Local w a H η E := by
  let _ : NeZero (10*X) := ⟨by omega⟩
  intro h hb he u hu
  have h₁ (x : ℕ) (h₂ : x<10*X) : |delta w h x| ≤ L^2 := by
    rw [delta,abs_mul,sq]
    exact mul_le_mul (hc x (by omega)) (hc _ (by omega)) (abs_nonneg _) (by linarith)
  exact (subinterval (by omega : 4*H-h ≤ 4*H) (by omega : a+(4*H-h)+H ≤ 10*X)
    hv hh hl h₁ (hg.2 h hb he) hu).trans (mul_le_mul_of_nonneg_right hη (by positivity))

theorem lift_of_long {r J z : ℕ}
    (hx : 11 ≤ X) (hl : 24 ≤ log X) (hw : 5*H ≤ X) (hj : J ≤ 8*X)
    (hz : gain z ≤ 2*log X) (hh : slack r (log X) ≤ (H:ℝ))
    (hg : Long (theta-rough z) X H (slack r (log X)) E) :
    Uniform.small (liftAt theta J H-liftAt (rough z) J H) (aim r (log X)) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := power_fit r hl
  have hu := balanced_cap hx hz
  have hv := local_of_long (by omega : 0<X) hw (by omega : J-H ≤ 8*X) h₀ hh
    (by linarith : 1 ≤ 2*log X) hu hg h₃
  have he : (E.card:ℝ) ≤ spare r (log X)*H := by
    refine hg.1.trans ?_
    rw [show (H:ℝ)/slack r (log X)^2 = 1/slack r (log X)^2*H by ring]
    exact mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)
  have hcap : ∀ n<J-H+4*H, |(theta-rough z) n| ≤ 2*log X := fun n hn => hu _ (by omega)
  rw [place_shift,Uniform.small,translate]
  exact small_of_local h₁ (by linarith : 0 ≤ 2*log X) hcap he hv h₄

/-- One long initial segment of nonnegative shifts suffices for all subwindows.
The remaining prime correlation estimate is an analytic premise. -/
def ShiftedLinear : Prop :=
  ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, ∃ E : Finset ℕ,
    2 ≤ z ∧ z^82 ≤ X/64 ∧ gain z ≤ 2*log X ∧
    Long (theta-rough z) X (X/64) ((log X)^b) E

theorem dyadic_of_shifted (hs : ShiftedLinear) : DyadicUniformity := by
  intro r
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hs (8*r+13),log_event r,hg.eventually_ge_atTop 24,
    eventually_ge_atTop (11:ℕ)] with X hh hv hl hx
  change 24 ≤ log X at hl
  obtain ⟨z,E,hz,hb,hw,hc⟩ := hh
  have hp : 0 < log X := by linarith
  refine ⟨z,aim r (log X),hz,hb,hw,by unfold aim;positivity,?_,fun J _ hj => ?_⟩
  · unfold aim
    rw [one_div,inv_mul_cancel₀ (by positivity)]
  exact lift_of_long hx hl (by omega) (by omega) hw hv hc

theorem rare_of_shifted (h : ShiftedLinear) (a b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((largeLoss X a).card:ℝ)*(log X)^b ≤ 8*cPanel*X :=
  rare_loss (dyadic_of_shifted h) a b

#print axioms lift_of_long
#print axioms dyadic_of_shifted
#print axioms rare_of_shifted
end
end Barycenter.Correlation


-- FPrime
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

open scoped ArithmeticFunction.vonMangoldt
variable {b z X h : ℕ} {u : ℂ}

def mob (z n : ℕ) := Λ n - rough z n
def powers (i : ℕ) := if i.Prime then 0 else Λ i

lemma power_pos (n : ℕ) : 0 ≤ powers n := by unfold powers;split <;> positivity

lemma remove_power (z n : ℕ) : mob z n - (theta-rough z) n = powers n := by
  unfold mob powers theta
  rw [Pi.sub_apply]
  split
  next h => rw [ArithmeticFunction.vonMangoldt_apply_prime h];ring
  ring

lemma mob_cap (hx : 11 ≤ X) (hg : gain z ≤ 2*log X) {n : ℕ} (hn : n<11*X) :
    |mob z n| ≤ 2*log X := by
  have hu := rough_bounds z n
  have hh : Λ n ≤ 2*log X := by
    rcases eq_or_ne n 0 with h|h
    · rw [h,ArithmeticFunction.map_zero]
      exact mul_nonneg (by norm_num) (log_natCast_nonneg X)
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rw [two_mul,← Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show n ≤ X*X by nlinarith))
  rw [mob,abs_le]
  constructor <;> linarith [show 0 ≤ Λ n by positivity]

lemma paired_cost (hx : 11 ≤ X) (hg : gain z ≤ 2*log X) {i : ℕ} (hi : i+h < 11*X) :
    |delta (mob z) h i - delta (theta-rough z) h i| ≤
      2*log X*(powers i + powers (i+h)) := by
  let D := theta - rough z
  have hu := balanced_cap hx hg i (by omega)
  have hv := mob_cap hx hg hi
  have he : delta (mob z) h i - delta D h i =
      powers i * mob z (i+h) + D i * powers (i+h) := by
    rw [←remove_power z,←remove_power z (i+h)]
    unfold delta D
    ring
  change |delta (mob z) h i - delta D h i| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (power_pos _),abs_of_nonneg (power_pos _),
    mul_add,mul_comm (powers i)]
  exact add_le_add (mul_le_mul_of_nonneg_right hv (power_pos i))
    (mul_le_mul_of_nonneg_right hu (power_pos _))

lemma powers_sum (hx : 11 ≤ X) (hh : h ≤ X) :
    ∑ i∈range (10*X),powers (i+h) ≤ 2*Real.sqrt (11*(X:ℝ))*log (11*(X:ℝ)) := by
  have hs : (range (10*X)).image (fun i => i+h) ⊆ Icc 0 (11*X) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hin : Function.Injective (fun i : ℕ => i+h) := fun _ _ he => Nat.add_right_cancel he
  rw [← sum_image (f:=powers) hin.injOn]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => power_pos _)).trans ?_
  have ht := PairWindow.Mean.nonprime_weight (by omega : 1 ≤ 11*X)
  push_cast at ht
  exact ht

lemma prime_sum_cost (hx : 11 ≤ X) (hh : h ≤ X) (hg : gain z ≤ 2*log X)
    (hu : ‖u‖=1) :
    ‖linearSum (delta (mob z) h) 0 (10*X) u - linearSum (delta (theta-rough z) h) 0 (10*X) u‖ ≤
      64*Real.sqrt X*(log X)^2 := by
  have hp := log_natCast_nonneg X
  have h₁ := powers_sum hx hh
  have h₂ := powers_sum hx (Nat.zero_le X)
  simp only [add_zero] at h₂
  unfold linearSum
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [zero_add,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_pow,hu,one_pow,mul_one]
  refine (sum_le_sum fun i hi => paired_cost hx hg (by have := mem_range.mp hi;omega : i+h < 11*X)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have hs : Real.sqrt (11*(X:ℝ)) ≤ 4*Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.sqrt_le_iff]
    norm_num
  have hl : log (11*(X:ℝ)) ≤ 2*log X := by
    rw [two_mul,← Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show 11*X ≤ X*X by nlinarith))
  have hd : 0 ≤ log (11*(X:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 11*X by omega))
  have hr := mul_le_mul hs hl hd (by positivity : 0 ≤ 4*Real.sqrt X)
  have he : (∑ i∈range (10*X),powers i) + (∑ i∈range (10*X),powers (i+h)) ≤
      32*Real.sqrt X*log X := by linarith only [h₁,h₂,hr]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*log X)).trans_eq (by ring)

#print axioms paired_cost
#print axioms prime_sum_cost
end
end Barycenter.Correlation


-- FSharp
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}


variable {b X z : ℕ} {E : Finset ℕ}

lemma power_event (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, 128*Real.sqrt X*(log X)^2*((log X)^b)^2 ≤ ((X/64:ℕ):ℝ) := by
  let j := 2+b*2
  have h := (isLittleO_log_rpow_rpow_atTop (j:ℝ) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have h₁ := (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/16384))
  filter_upwards [h₁,eventually_ge_atTop (128:ℕ)] with X hh hx
  change (log (X:ℝ))^(j:ℝ)/(X:ℝ)^(1/2:ℝ)<1/16384 at hh
  rw [← Real.sqrt_eq_rpow,Real.rpow_natCast,div_lt_iff₀ (by positivity)] at hh
  have h₂ : (X:ℝ) ≤ 128*((X/64:ℕ):ℝ) := by exact_mod_cast (show X≤128*(X/64) by omega)
  have hh' := mul_le_mul_of_nonneg_right hh.le (Real.sqrt_nonneg (X:ℝ))
  unfold j at hh'
  rw [pow_add,pow_mul] at hh'
  linarith only [hh',h₂,Real.sq_sqrt (by positivity : 0 ≤ (X:ℝ))]

lemma level_up {X H : ℝ} (h : 2 ≤ X) (hh : 0 ≤ H) (b : ℕ) :
    H/(X^(b+1))^2 ≤ H/(X^b)^2/2 := by
  have hp : 0 < X := by linarith
  rw [le_div_iff₀ (by norm_num),div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),pow_succ X b,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (show 2 ≤ X^2 by nlinarith)
    (show 0 ≤ H*(X^b)^2 by positivity)]

def MangoldtShifted : Prop :=
  ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, ∃ E : Finset ℕ,
    2 ≤ z ∧ z^82 ≤ X/64 ∧ gain z ≤ 2*log X ∧
    Long (mob z) X (X/64) ((log X)^b) E

theorem shifted_of_mangoldt (hs : MangoldtShifted) : ShiftedLinear := by
  intro b
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hs (b+1),power_event b,hg.eventually_ge_atTop 2,
    eventually_ge_atTop (11:ℕ)] with X hh hv hl hx
  change 2 ≤ log X at hl
  obtain ⟨z,E,hz,hb,hw,hc⟩ := hh
  have hp : 0 < log X := by linarith
  have hL := level_up hl (Nat.cast_nonneg (α:=ℝ) (X/64)) b
  refine ⟨z,E,hz,hb,hw,?_,fun h he hE u hu => ?_⟩
  · exact hc.1.trans (hL.trans (half_le_self (by positivity)))
  have h₁ := prime_sum_cost hx (by omega : h≤X) hw hu
  rw [norm_sub_rev] at h₁
  have h₂ := (hc.2 h he hE u hu).trans hL
  have h₃ : 64*Real.sqrt X*(log X)^2 ≤ ((X/64:ℕ):ℝ)/((log X)^b)^2/2 := by
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith only [hv]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_halves _))

theorem dyadic_of_mangoldt (hs : MangoldtShifted) : DyadicUniformity :=
  dyadic_of_shifted (shifted_of_mangoldt hs)

#print axioms power_event
#print axioms shifted_of_mangoldt
#print axioms dyadic_of_mangoldt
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

theorem shifted_rows (h : MangoldtShifted) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) :=
  quantitative_rows (dyadic_of_mangoldt h) a b

theorem shifted_third (h : MangoldtShifted) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) :=
  one_third (dyadic_of_mangoldt h)

#print axioms shifted_rows
#print axioms shifted_third
end
end Barycenter.Correlation
