-- Fourier approximation by rough numbers, a partial step toward central barycenters.
-- Imports use the adapted Apache-2.0 ANT sources in antsrc.
import AnalyticNumberTheory.AdditiveNumberTheory.GoldbachAsymptotic
import AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev

-- TripleIE
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

def modP (T : Finset ℕ) := ∏ l∈T,l
def pure (S : Finset ℕ) := ∀ l∈S, Nat.Prime l
def avoid (S : Finset ℕ) (n : ℕ) := ∀ l∈S, ¬l ∣ n
def rwgt (S : Finset ℕ) (n : ℕ) : ℂ := if avoid S n then 1 else 0
def waves (N d : ℕ) (α : ℝ) := ∑ i∈Icc 1 (N/d), e (α*(d*i:ℕ))
def R (S : Finset ℕ) (N : ℕ) (α : ℝ) := expSum (rwgt S) (Icc 1 N) α

lemma mod_pos {T : Finset ℕ} (ht : pure T) : 0 < modP T :=
  prod_pos fun _ h => (ht _ h).pos

lemma factors {T : Finset ℕ} (ht : pure T) : (modP T).primeFactors = T :=
  Nat.primeFactors_prod ht

lemma dividing {T : Finset ℕ} (ht : pure T) {n : ℕ} :
    modP T ∣ n ↔ ∀ l∈T,l ∣ n := by
  constructor
  · intro h l hl
    exact dvd_trans (dvd_prod_of_mem (fun x : ℕ => x) hl) h
  intro h
  by_cases hn : n=0
  · rw [hn]; exact dvd_zero _
  have sub : T ⊆ n.primeFactors := fun i hi => Nat.mem_primeFactors.mpr ⟨ht i hi,h i hi,hn⟩
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd n)

lemma ie {S : Finset ℕ} (hs : pure S) (n : ℕ) :
    rwgt S n = ∑ T∈S.powerset, if modP T ∣ n then (-1:ℂ)^T.card else 0 := by
  let f := fun l : ℕ => if l ∣ n then (-1:ℂ) else 0
  have eq : rwgt S n = ∏ l∈S, (1+f l) := by
    unfold rwgt
    split
    next h =>
      symm
      exact prod_eq_one (fun i hi => by simp [f,h i hi])
    next h =>
      unfold avoid at h
      push Not at h
      obtain ⟨l,hl,hd⟩ := h
      exact (prod_eq_zero hl (by simp [f,hd])).symm
  rw [eq,prod_one_add]
  refine sum_congr rfl fun T hT => ?_
  simp only [dividing (show pure T from fun i hi => hs i (mem_powerset.mp hT hi))]
  split
  next h =>
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => by simp [f,h i hi])
  next h =>
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero hi (by simp [f,he])

lemma wave_eq (N d : ℕ) (hd : 0 < d) (α : ℝ) :
    waves N d α = ∑ n∈Icc 1 N with d ∣ n, e (α*n) := by
  unfold waves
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
  exact fun _ _ => rfl

lemma exact_sum {S : Finset ℕ} (hs : pure S) (N : ℕ) (α : ℝ) :
    R S N α = ∑ T∈S.powerset, (-1:ℂ)^T.card * waves N (modP T) α := by
  unfold R expSum
  simp_rw [ie hs,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [wave_eq N _ (mod_pos (fun i hi => hs i (mem_powerset.mp hT hi))),sum_filter,mul_sum]
  exact sum_congr rfl (fun i _ => by split <;> simp)

lemma trivial_wave {d : ℕ} (hd : 0 < d) (N : ℕ) (α : ℝ) :
    ‖waves N d α‖ ≤ (N:ℝ)/d := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self N d

end
end Barycenter.Triple

-- TripleRankin
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

def heavy (z k : ℕ) := z.primesLE.powerset.filter fun T => z^k < modP T
def light (z k : ℕ) := z.primesLE.powerset.filter fun T => modP T ≤ z^k
def tail (z k : ℕ) := ((z:ℝ)+1)^2 / 2^k

lemma all_pure {z : ℕ} {T : Finset ℕ} (hT : T∈z.primesLE.powerset) : pure T :=
  fun _ h => (Nat.mem_primesLE.mp (mem_powerset.mp hT h)).2

lemma partition (z k : ℕ) (f : Finset ℕ → ℂ) :
    ∑ T∈z.primesLE.powerset, f T = (∑ T∈light z k, f T) + ∑ T∈heavy z k, f T := by
  simpa only [light,heavy,not_le] using
    (sum_filter_add_sum_filter_not z.primesLE.powerset (fun T => modP T ≤ z^k) f).symm

lemma bound_prod {z : ℕ} (_hz : 16 ≤ z) :
    ∑ T∈z.primesLE.powerset, (2:ℝ)^T.card / modP T ≤ ((z:ℝ)+1)^2 := by
  have he : (∑ T∈z.primesLE.powerset, (2:ℝ)^T.card / modP T) =
      ∏ l∈z.primesLE, (1+2*(1/(l:ℝ))) := by
    rw [prod_one_add]
    refine sum_congr rfl fun T _ => ?_
    simp only [modP,prod_mul_distrib,prod_const,prod_div_distrib,Nat.cast_prod]
    ring
  rw [he]
  have aux (n : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 n) :
      ∏ i∈S,(1+2*(1/(i:ℝ))) ≤ ((n:ℝ)+1)^2 := by
    induction n generalizing S with
    | zero =>
      have : S = ∅ := by simpa using hs
      simp [this]
    | succ n ih =>
      have h₁ : S.erase (n+1) ⊆ Icc 1 n := by
        intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        have := mem_Icc.mp (hs hi)
        exact mem_Icc.mpr ⟨this.1,by omega⟩
      by_cases h : n+1 ∈ S
      · rw [← prod_erase_mul _ _ h,Nat.cast_add,Nat.cast_one]
        refine (mul_le_mul_of_nonneg_right (ih _ h₁) (by positivity)).trans ?_
        field_simp
        nlinarith
      rw [erase_eq_of_notMem h] at h₁
      refine (ih _ h₁).trans ?_
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact aux z z.primesLE (fun i hi => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hi).2.pos,
    (Nat.mem_primesLE.mp hi).1⟩)

lemma rankin {z k : ℕ} (hz : 16 ≤ z) :
    ∑ T∈heavy z k, 1/(modP T:ℝ) ≤ tail z k := by
  unfold tail
  rw [le_div_iff₀ (by positivity),sum_mul]
  have hs : heavy z k ⊆ z.primesLE.powerset := filter_subset _ _
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => by positivity)).trans (bound_prod hz))
  refine sum_le_sum fun T hT => ?_
  have he : k < T.card := by
    by_contra! h
    have hu : modP T ≤ z^T.card := by
      unfold modP
      refine le_trans (prod_le_prod₀ (fun i _ => Nat.zero_le i)
        (fun _ h => (Nat.mem_primesLE.mp (mem_powerset.mp (hs hT) h)).1)) ?_
      rw [prod_const]
    exact (mem_filter.mp hT).2.not_ge (hu.trans (Nat.pow_le_pow_right (by omega) h))
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he.le) (by positivity)

lemma light_sub (z k : ℕ) : (light z k).image modP ⊆ Icc 1 (z^k) := by
  intro i hi
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
  exact mem_Icc.mpr ⟨mod_pos (all_pure (mem_filter.mp hT).1),(mem_filter.mp hT).2⟩

lemma inj (z k : ℕ) : Set.InjOn modP (light z k) := by
  intro T hT U hU e
  exact (factors (all_pure (mem_filter.mp hT).1)).symm.trans
    ((congrArg Nat.primeFactors e).trans (factors (all_pure (mem_filter.mp hU).1)))

lemma light_cost {z k : ℕ} {f : ℕ → ℂ} :
    ‖∑ T∈light z k, (-1:ℂ)^T.card * f (modP T)‖ ≤ ∑ d∈Icc 1 (z^k), ‖f d‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  rw [← sum_image (inj z k) (f:=fun i => ‖f i‖)]
  exact sum_le_sum_of_subset_of_nonneg (light_sub z k) (fun _ _ _ => norm_nonneg _)

lemma heavy_cost {z k : ℕ} (hz : 16 ≤ z) {f : ℕ → ℂ} {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ d : ℕ, 0 < d → ‖f d‖ ≤ A/d) :
    ‖∑ T∈heavy z k, (-1:ℂ)^T.card * f (modP T)‖ ≤ A*tail z k := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rankin hz) ha)
  rw [mul_sum]
  refine sum_le_sum fun T hT => ?_
  rw [← mul_div_assoc,mul_one]
  exact hf _ (mod_pos (all_pure (mem_filter.mp hT).1))

end
end Barycenter.Triple

-- TripleMinor
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 240000
set_option exponentiation.threshold 1024

open AnalyticNumberTheory.ExponentialSums
lemma bilinear {z k N q : ℕ} {α : ℝ} {a : ℤ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2) :
    ‖∑ T∈light z k, (-1:ℂ)^T.card * waves N (modP T) α‖ ≤
      36 * (1 + Real.log (max (z^k) 1 : ℕ)) *
      ((((z^k:ℕ):ℝ) + q) * Real.log (2 * (q : ℝ)) + N / q) := by
  have ht := typeI_bilinear_exp_sum_bound hq hcop hα (z^k) (Nat.cast_nonneg (α:=ℝ) N)
  rw [Nat.floor_natCast] at ht
  refine (light_cost (z:=z) (k:=k) (f:=fun d => waves N d α)).trans ?_
  simpa only [waves,AnalyticNumberTheory.AdditiveNumberTheory.e,Complex.ofReal_mul] using ht

lemma away {z k N : ℕ} {α : ℝ} (hz : 16 ≤ z) (hN : 1 ≤ log N)
    (hL : ((z^k:ℕ):ℝ) ≤ (N:ℝ)/z)
    (hQ : 2*(z:ℝ) ≤ (N:ℝ)/z)
    (ha : α ∈ minorArcs z ((N:ℝ)/z)) :
    ‖R z.primesLE N α‖ ≤ 360*(N:ℝ)/z*(log N)^2+N*tail z k := by
  have hp : (1:ℝ) ≤ z := by exact_mod_cast (show 1≤z by omega)
  have h₀ : 0 < (z:ℝ) := by linarith
  obtain ⟨a,q,hzq,hqQ,hcop,happ⟩ := mem_minorArcs_approx hp hQ ha
  have hq : 1 ≤ q := by exact_mod_cast (hp.trans hzq.le)
  have hq' : 0 < (q:ℝ) := by linarith
  have happ' : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 :=
    happ.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq') (by rw [sq]; gcongr))
  rw [exact_sum (S:=z.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2),partition z k]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (heavy_cost (k:=k) (f:=fun d => waves N d α) hz (Nat.cast_nonneg N) (fun _ hd => trivial_wave hd N α)))
  refine (bilinear (z:=z) (k:=k) (N:=N) hq hcop happ').trans ?_
  have hu : (N:ℝ)/z ≤ N := div_le_self (by positivity) hp
  have hn : (2:ℝ) ≤ N := by linarith
  have hm : (1:ℝ) ≤ ((max (z^k) 1:ℕ):ℝ) := by exact_mod_cast le_max_right _ _
  have hb : ((max (z^k) 1:ℕ):ℝ) ≤ N := by
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (hL.trans hu) (by linarith)
  have hl := Real.log_le_log (by linarith : 0 < ((max (z^k) 1:ℕ):ℝ)) hb
  have hm' := Real.log_nonneg hm
  have h₁ : 1+log (max (z^k) 1:ℕ) ≤ 2*log N := by linarith
  have h₂ : log (2*(q:ℝ)) ≤ 2*log N := by
    rw [Real.log_mul (by norm_num) hq'.ne']
    linarith [Real.log_le_log hq' (hqQ.trans hu),Real.log_two_lt_d9]
  have h₃ : ((z^k:ℕ):ℝ)+q ≤ 2*((N:ℝ)/z) := by linarith
  have h₄ := mul_le_mul h₃ h₂ (Real.log_nonneg (by linarith)) (by positivity)
  have h₅ : (N:ℝ)/q ≤ N/z := div_le_div_of_nonneg_left (by positivity) h₀ hzq.le
  have h₆ : (((z^k:ℕ):ℝ)+q)*log (2*(q:ℝ))+N/q ≤ 5*((N:ℝ)/z)*log N := by
    linarith [mul_le_mul_of_nonneg_left hN (by positivity : 0≤(N:ℝ)/z)]
  have h₇ : 0 ≤ log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
  have hlog : 0 ≤ log N := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤36)) h₆
    (by positivity) (by positivity)).trans_eq ?_
  ring

end
end Barycenter.Triple

-- TripleMain
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

def localDensity (S : Finset ℕ) : ℝ := ∏ l∈S, (1 - (l:ℝ)⁻¹)
def coefficient (S : Finset ℕ) : ℂ := (-1:ℂ)^S.card / modP S
def main (q : ℕ) (S : Finset ℕ) : ℂ :=
  ∑ T∈S.powerset, if q ∣ modP T then coefficient T else 0

lemma sum_coeff (S : Finset ℕ) :
    ∑ T∈S.powerset, coefficient T = (localDensity S:ℂ) := by
  have h := prod_one_add (f:=fun i : ℕ => (-1:ℂ)/(i:ℂ)) S
  unfold localDensity
  push_cast
  rw [show (∏ i∈S, (1-(i:ℂ)⁻¹)) = ∏ i∈S, (1+(-1:ℂ)/i) by
    exact prod_congr rfl (fun i _ => by ring),h]
  exact sum_congr rfl (fun T _ => by simp only [coefficient,modP,prod_div_distrib,prod_const,Nat.cast_prod])

lemma prod_sqfree {S : Finset ℕ} (hs : pure S) : Squarefree (modP S) := by
  have h := Nat.squarefree_prod_primeFactors (modP S)
  rw [factors hs] at h
  exact h

lemma mu_prime {S : Finset ℕ} (hs : pure S) : (μ (modP S) : ℂ) = (-1:ℂ)^S.card := by
  unfold modP
  rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_prime S hs]
  have hh : ∏ i∈S, μ i = (-1:ℤ)^S.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => ArithmeticFunction.moebius_apply_prime (hs i hi))
  rw [hh]
  push_cast
  rfl

lemma density_totient (q : ℕ) :
    (q.totient:ℂ) = (q:ℂ) * (localDensity q.primeFactors:ℂ) := by
  have h := congrArg (fun r : ℚ => (r:ℂ)) (Nat.totient_eq_mul_prod_factors q)
  unfold localDensity
  push_cast at h ⊢
  exact h

lemma mult {S T : Finset ℕ} (hd : Disjoint S T) :
    coefficient (S∪T) = coefficient S * coefficient T := by
  unfold coefficient modP
  rw [card_union_of_disjoint hd,prod_union hd,pow_add,Nat.cast_mul,div_mul_div_comm]

lemma sum_rest {P S : Finset ℕ} (hs : P ⊆ S) :
    ∑ T∈S.powerset with P⊆T, coefficient T = coefficient P * (localDensity (S\P):ℂ) := by
  rw [← sum_coeff,mul_sum]
  refine (sum_bij' (fun T _ => T\P) (fun U _ => P∪U) ?_ ?_ ?_ ?_ ?_)
  · intro T hT
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hT).1) (Subset.refl _))
  · intro U hU
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hs ((mem_powerset.mp hU).trans sdiff_subset)),
      subset_union_left⟩
  · intro T hT
    exact union_sdiff_of_subset (mem_filter.mp hT).2
  · intro U hU
    have h : U ⊆ S\P := mem_powerset.mp hU
    change (P∪U)\P=U
    apply Subset.antisymm
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_sdiff.mp hi
      exact (mem_union.mp hi).resolve_left hp
    intro i hi
    exact mem_sdiff.mpr ⟨mem_union_right _ hi,(mem_sdiff.mp (h hi)).2⟩
  intro T hT
  rw [← mult disjoint_sdiff,union_sdiff_of_subset (mem_filter.mp hT).2]

lemma main_value {z q : ℕ} (hq : 0<q) (hz : q≤z) :
    main q z.primesLE = (μ q : ℂ)/q.totient * localDensity z.primesLE := by
  unfold main
  rw [← sum_filter]
  by_cases h : Squarefree q
  · let P := q.primeFactors
    have he : modP P = q := Nat.prod_primeFactors_of_squarefree h
    have hp : pure P := fun _ hi => Nat.prime_of_mem_primeFactors hi
    have sub : P ⊆ z.primesLE := fun i hi => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hi)).trans hz,hp i hi⟩
    have hf : z.primesLE.powerset.filter (fun T => q ∣ modP T) =
        z.primesLE.powerset.filter (fun T => P⊆T) := by
      apply filter_congr
      intro T hT
      constructor
      · intro hd
        have ht := all_pure hT
        simpa only [factors ht] using Nat.primeFactors_mono hd (mod_pos ht).ne'
      intro hh
      rw [← he]
      exact prod_dvd_prod_of_subset _ _ _ hh
    rw [hf,sum_rest sub]
    have hμ := mu_prime hp
    rw [he] at hμ
    have hv : (localDensity z.primesLE:ℂ) =
        (localDensity P:ℂ) * localDensity (z.primesLE\P) := by
      unfold localDensity
      rw [← Complex.ofReal_mul,mul_comm,prod_sdiff sub]
    have ht : (q.totient:ℂ) = (q:ℂ) * localDensity P := density_totient q
    have hn : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    have hn' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [hv,hμ,coefficient,he]
    field_simp
    rw [ht]
    ring
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  have hem : z.primesLE.powerset.filter (fun T => q ∣ modP T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨hT,hd⟩ := mem_filter.mp ht
    exact h (fun x hx => prod_sqfree (all_pure hT) x (dvd_trans hx hd))
  simp [hem]

end
end Barycenter.Triple

-- TripleRat
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

lemma rat_char {q d : ℕ} {a : ℤ} (hq : 0 < q) (ha : a.natAbs.Coprime q) :
    e ((a:ℝ)/q*d) = 1 ↔ q ∣ d := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  constructor
  · intro he
    rw [e_def,Complex.exp_eq_one_iff] at he
    obtain ⟨n,hn⟩ := he
    have hh : ((a:ℝ)/q*d:ℝ) = n := by
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ (show (2*Real.pi*Complex.I:ℂ) ≠ 0 from
        mul_ne_zero (by exact_mod_cast (show (2*Real.pi:ℝ) ≠ 0 by positivity)) Complex.I_ne_zero)
      rw [Complex.ofReal_intCast]
      exact (by ring : _ = (2*Real.pi:ℂ)*↑((a:ℝ)/q*d)*Complex.I).trans hn
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne'] at hh
    have h : a*(d:ℤ) = n*q := by exact_mod_cast hh
    have h₁ := congrArg Int.natAbs h
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h₁
    exact ha.symm.dvd_of_dvd_mul_left (by rw [h₁]; exact dvd_mul_left _ _)
  rintro ⟨k,rfl⟩
  rw [show (a:ℝ)/q*(↑(q*k:ℕ):ℝ) = ((a*k:ℤ):ℝ) by push_cast; field_simp]
  exact e_intCast _

lemma cycle_eq (x : ℂ) (n : ℕ) :
    (x-1)*(∑ i∈Icc 1 n,x^i) = x*(x^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp),mul_add,ih,pow_succ]
    ring

lemma cycle_cut {x : ℂ} {q : ℕ} (hp : x^q=1) (hx : x≠1) (n : ℕ) :
    ∑ i∈Icc 1 n,x^i = ∑ i∈Icc 1 (n%q),x^i := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  rw [cycle_eq,cycle_eq]
  have he : x^(n%q)=x^n := by
    conv => rhs; rw [← Nat.mod_add_div n q,pow_add,pow_mul,hp,one_pow,mul_one]
  rw [he]

def rationalTerm (N q d : ℕ) : ℂ := if q∣d then (N:ℂ)/d else 0

lemma rat_error {q : ℕ} {a : ℤ} (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (N d : ℕ) (hd : 0 < d) :
    ‖waves N d ((a:ℝ)/q) - rationalTerm N q d‖ ≤ (q:ℝ) := by
  let x := e ((a:ℝ)/q*d)
  have hh : waves N d ((a:ℝ)/q) = ∑ i∈Icc 1 (N/d),x^i := by
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul,← mul_assoc]
    exact (e_pow _ _).symm
  rw [hh,rationalTerm]
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  split
  next h =>
    have hx : x=1 := (rat_char hq ha).mpr h
    simp only [hx,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast N,← Complex.ofReal_natCast d,
      ← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    have h₁ : ((N/d : ℕ) : ℝ) ≤ (N : ℝ)/d := by
      rw [le_div_iff₀ hd',mul_comm]
      exact_mod_cast Nat.mul_div_le N d
    have h₂ : (N : ℝ)/d < ((N/d : ℕ) : ℝ)+1 := by
      rw [div_lt_iff₀ hd',mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ N hd
    rw [abs_le]
    constructor <;> linarith
  next h =>
    have hx : x ≠ 1 := (rat_char hq ha).not.mpr h
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have he : x^q=1 := by
      unfold x
      rw [e_pow,show (a:ℝ)/q*d*q = ((a*d:ℤ):ℝ) by push_cast; field_simp]
      exact e_intCast _
    rw [sub_zero,cycle_cut he hx]
    refine (norm_sum_le _ _).trans ?_
    have hn : ‖x‖=1 := norm_e _
    simp only [norm_pow,hn,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
    exact_mod_cast (Nat.mod_lt (N/d) hq).le

end
end Barycenter.Triple

-- TripleMajorFast
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 250000
set_option exponentiation.threshold 1024

lemma rat_small (N q d : ℕ) : ‖rationalTerm N q d‖ ≤ (N:ℝ)/d := by
  unfold rationalTerm
  split
  · simp
  simp only [norm_zero]
  positivity

lemma main_expand {N q : ℕ} (S : Finset ℕ) :
    main q S * N = ∑ T∈S.powerset, (-1:ℂ)^T.card * rationalTerm N q (modP T) := by
  rw [main,sum_mul]
  refine sum_congr rfl fun T _ => ?_
  unfold rationalTerm coefficient
  split <;> ring

lemma major_base {N z k q : ℕ} {a : ℤ} (hz : 16 ≤ z) (hq : 0 < q)
    (ha : a.natAbs.Coprime q) :
    ‖R z.primesLE N ((a:ℝ)/q)-main q z.primesLE * N‖ ≤
      (z:ℝ)^k*q+2*N*tail z k := by
  rw [exact_sum (N:=N) (S:=z.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2),
    main_expand,← sum_sub_distrib]
  simp_rw [← mul_sub]
  let f (d : ℕ) := waves N d ((a:ℝ)/q) - rationalTerm N q d
  have hh (d : ℕ) (hd : 0 < d) : ‖f d‖ ≤ 2*N/d := by
    refine (norm_sub_le _ _).trans ((add_le_add (trivial_wave hd N _) (rat_small N q d)).trans_eq ?_)
    ring
  rw [partition z k]
  refine (norm_add_le _ _).trans (add_le_add ?_ (heavy_cost (k:=k) (f:=f) (A:=2*N) hz (by positivity) hh))
  refine (light_cost (f:=f) (z:=z) (k:=k)).trans ?_
  have he (d : ℕ) (hd : d∈Icc 1 (z^k)) : ‖f d‖ ≤ q :=
    rat_error hq ha N d (mem_Icc.mp hd).1
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow]

lemma tail_pos (z k : ℕ) : 0 ≤ tail z k := by unfold tail; positivity

lemma shifted {N z k q : ℕ} {a : ℤ} (hz : 16 ≤ z) (hq : 0 < q)
    (ha : a.natAbs.Coprime q) (β : ℝ) :
    ‖R z.primesLE N ((a:ℝ)/q+β)-main q z.primesLE * mainExpSum N β‖ ≤
      ((z:ℝ)^k*q+2*N*tail z k) * (1+2*Real.pi*N*|β|) := by
  let S := z.primesLE
  let α := (a:ℝ)/q
  let c := main q S
  let b := fun n : ℕ => rwgt S n * e (α*n)-c
  have hb (j : ℕ) : ∑ n∈Icc 1 j,b n = R S j α - c*j := by
    simp [b,R,expSum,sum_sub_distrib,nsmul_eq_mul,mul_comm]
  have heq : R S N (α+β) - c*mainExpSum N β = expSum b (Icc 1 N) β := by
    simp only [R,expSum,mainExpSum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [add_mul,e_add,b]
    ring
  change ‖R S N (α+β) - c*mainExpSum N β‖ ≤ _
  rw [heq]
  have ht := tail_pos z k
  refine norm_expSum_le_of_partial_sums b β (by positivity) ?_
  intro j hj
  rw [hb]
  refine (major_base (N:=j) (k:=k) hz hq ha).trans ?_
  have hj' := (mem_Icc.mp hj).2
  gcongr

lemma major_bound {N z k q : ℕ} {a : ℤ} (hz : 16 ≤ z) (hN : 0<N) (hq : 0 < q)
    (ha : a.natAbs.Coprime q) (hle : q≤z) {α : ℝ} (harc : α ∈ majorArc q a (N/(z:ℝ))) :
    ‖R z.primesLE N α - (μ q : ℂ)/q.totient * localDensity z.primesLE *
      mainExpSum N (α-a/q)‖ ≤ ((z:ℝ)^k*z + 2*N*tail z k)*(8*z) := by
  have h := shifted (N:=N) (k:=k) hz hq ha (α-a/q)
  rw [add_sub_cancel,main_value hq hle] at h
  have hu := mem_majorArc_iff.mp harc
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₂ : (0:ℝ) < N := by exact_mod_cast hN
  have h₃ : (1:ℝ) ≤ z := by exact_mod_cast (show 1≤z by omega)
  have ht := tail_pos z k
  have he : (N:ℝ)*|α-a/q| ≤ z := by
    refine (mul_le_mul_of_nonneg_left hu h₂.le).trans ?_
    field_simp
    linarith
  refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · gcongr
  linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (Nat.cast_nonneg (α:=ℝ) z)]

end
end Barycenter.Triple

-- TripleParams
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open scoped Topology
def Level (N z k A : ℕ) : Prop :=
  16 ≤ z ∧ 2 ≤ log N ∧
  (log N)^(2*(A+6)) ≤ (z:ℝ) ∧ (z:ℝ) ≤ (log N)^(2*(A+6)+2) ∧
  (z:ℝ)^10 ≤ 2^k ∧ z^(k+200) ≤ N

lemma log_bound (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, C*(log (log t))^2 ≤ log t := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) zero_lt_one).tendsto_div_nhds_zero
  have hh := ((tendsto_const_nhds (x:=C)).mul h).eventually (gt_mem_nhds (by simp : C*0<1))
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually hh,ht.eventually_gt_atTop 0] with t h₀ hp
  change C*((log (log t))^(2:ℝ)/(log t)^(1:ℝ))<1 at h₀
  change 0 < log t at hp
  rw [Real.rpow_one,Real.rpow_two,← mul_div_assoc,div_lt_one hp] at h₀
  exact h₀.le

lemma level_exists (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z k : ℕ, ∀ N : ℕ, t ≤ N → N ≤ 100*t → Level N z k A := by
  let B := 2*(A+6)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop 16,hg.eventually_ge_atTop (2^B),
    eventually_ge_atTop (100:ℕ),log_bound (221*((B+2:ℕ):ℝ)^2)]
    with t h₁ h₂ ht hb
  let L := log t
  change 16 ≤ L at h₁
  change 2^B ≤ L at h₂
  have hL : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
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
  have h₅ : z^(k+200) ≤ t := by
    have h₀ := Real.log_le_log hz₁ hu
    rw [Real.log_pow] at h₀
    have h₆ := pow_le_pow_left₀ (show 0 ≤ log z by linarith) h₀ 2
    rw [mul_pow] at h₆
    suffices ((z:ℝ)^(k+200)) ≤ (t:ℝ) by exact_mod_cast this
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
    have hn : ((k:ℝ)+200)*log z ≤ 221*(log z)^2 := by nlinarith
    change 221*((B+2:ℕ):ℝ)^2*(log L)^2 ≤ log t at hb
    linarith
  refine ⟨z,k,?_⟩
  intro N hN hmax
  have hN₀ : 0 < N := by omega
  have hv' := Real.log_le_log (by positivity : 0<(t:ℝ)) (by exact_mod_cast hN : (t:ℝ)≤N)
  have hw : log N ≤ 2*L := by
    have he := Real.log_le_log (by positivity : 0<(N:ℝ)) (by exact_mod_cast
      (show N≤t^2 by nlinarith) : (N:ℝ) ≤ (t:ℝ)^2)
    rw [Real.log_pow,Nat.cast_ofNat] at he
    exact he
  change L ≤ log N at hv'
  refine ⟨hz₀,by linarith,?_,hu.trans (pow_le_pow_left₀ hL'.le hv' _),h₄,h₅.trans hN⟩
  refine le_trans (pow_le_pow_left₀ (by linarith : 0 ≤ log N) hw B) (le_trans ?_ hz)
  rw [mul_pow,pow_succ' L B]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end
end Barycenter.Triple

-- TripleSize
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

lemma sizes {N z k A : ℕ} (h : Level N z k A) :
    (2:ℝ)*z ≤ N/(z:ℝ) ∧ (z:ℝ)^(k+3) ≤ N ∧
    ((z^k:ℕ):ℝ) ≤ N/(z:ℝ) ∧ (z:ℝ)^2 * tail z k ≤ 1 ∧ (z:ℝ)^5 ≤ N := by
  obtain ⟨hz,_,_,_,ht,hs⟩ := h
  have hz' : (16:ℝ) ≤ z := by exact_mod_cast hz
  have bound (j : ℕ) (hj : j ≤ k+200) : (z:ℝ)^j ≤ N :=
    by exact_mod_cast (Nat.pow_le_pow_right (by omega) hj).trans hs
  refine ⟨?_,bound _ (by omega),?_,?_,bound _ (by omega)⟩
  · rw [le_div_iff₀ (by positivity)]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hz' (sq_nonneg (z:ℝ))] :
      (2:ℝ)*z*z ≤ (z:ℝ)^3) (bound _ (by omega))
  · rw [le_div_iff₀ (by positivity),Nat.cast_pow,← pow_succ]
    exact bound _ (by omega)
  unfold tail
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have h₀ : ((z:ℝ)+1)^2 ≤ (z:ℝ)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans (le_trans ?_ ht)
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma tail_unit {N z k A : ℕ} (h : Level N z k A) :
    tail z k ≤ 1/(z:ℝ) := by
  have hz := h.1
  have hz' : (16:ℝ) ≤ z := by exact_mod_cast hz
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (show (z:ℝ) ≤ (z:ℝ)^2 by nlinarith)
    (tail_pos _ _)).trans (sizes h).2.2.2.1

lemma log_sizes {N z k A : ℕ} (h : Level N z k A) :
    (log N)^(A+6) ≤ Real.sqrt z ∧ (log N)^(A+6) ≤ (z:ℝ) ∧
      (log N)^(A+6) ≤ (N:ℝ)^(1/5:ℝ) := by
  have hz := h.1
  have hl := h.2.1
  have hh := h.2.2.1
  rw [mul_comm 2,pow_mul] at hh
  have hs : (log N)^(A+6) ≤ (z:ℝ) := by
    have hu : 1 ≤ (log N)^(A+6) := one_le_pow₀ (by linarith)
    nlinarith
  refine ⟨Real.le_sqrt_of_sq_le hh,hs,hs.trans ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact (sizes h).2.2.2.2

lemma minor_R {N z k A : ℕ} (h : Level N z k A) {α : ℝ}
    (ha : α ∈ minorArcs z ((N:ℝ)/z)) :
    ‖R z.primesLE N α‖ ≤ 361*((N:ℝ)/(log N)^A) := by
  obtain ⟨hu,_,h₀,_,_⟩ := sizes h
  have hz := h.1
  have hl := h.2.1
  have hl' : 1 ≤ log N := by linarith
  have he : (log N)^A*(log N)^2 ≤ (z:ℝ) := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hl' (by omega : A+2 ≤ A+6)).trans (log_sizes h).2.1
  have h₁ : (N:ℝ)/z*(log N)^2 ≤ (N:ℝ)/(log N)^A := by
    have hp : 0 < log N := by linarith
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) N)]
  have h₂ : (N:ℝ)*tail z k ≤ (N:ℝ)/z*(log N)^2 := by
    refine (mul_le_mul_of_nonneg_left (tail_unit h) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_div_assoc,mul_one]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl')
  refine (away hz hl' h₀ hu ha).trans ?_
  rw [mul_div_assoc]
  linarith

lemma major_R {N z k A q : ℕ} (h : Level N z k A) (hn : 0<N) (hq : 0<q)
    {a : ℤ} (ha : a.natAbs.Coprime q) (hle : q ≤ z) {α : ℝ}
    (harc : α ∈ majorArc q a ((N:ℝ)/z)) :
    ‖R z.primesLE N α - (μ q : ℂ)/q.totient * localDensity z.primesLE *
      mainExpSum N (α-a/q)‖ ≤ 24*((N:ℝ)/(log N)^A) := by
  obtain ⟨_,h₁,_,h₂,_⟩ := sizes h
  have hz := h.1
  have hl := h.2.1
  have hp : 0 < log N := by linarith
  have hs : (log N)^A ≤ (z:ℝ) :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ log N) (by omega : A ≤ A+6)).trans (log_sizes h).2.1
  refine (major_bound (k:=k) hz hn hq ha hle harc).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (Nat.cast_nonneg (α:=ℝ) N) (by positivity) hs) (by norm_num : (0:ℝ)≤24))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [pow_add] at h₁
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) N)]

end
end Barycenter.Triple

-- TripleApprox
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open AnalyticNumberTheory.PrimeDistribution

lemma minor_prime {N z k A : ℕ} (h : Level N z k A) (hn : 2 ≤ N) {α : ℝ}
    (ha : α ∈ minorArcs z ((N:ℝ)/z)) :
    ‖primeExpSum N α‖ ≤ 30000*((N:ℝ)/(log N)^A) := by
  have hz := h.1
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by positivity
  have hz0 : (0:ℝ) < z := by positivity
  have hl := h.2.1
  have hp : 0 < log N := by linarith
  have hx := norm_primeExpSum_le_on_minorArcs hn' hz' (sizes h).1 ha
  have hr : (N:ℝ)^(4/5:ℝ) = N*(N:ℝ)^(-(1/5):ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  have hu : (log N)^(A+4) ≤ (log N)^(A+6) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h₁ : 1/Real.sqrt z ≤ 1/(log N)^(A+4) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (hu.trans (log_sizes h).1)
  have h₂ : (N:ℝ)^(-(1/5):ℝ) ≤ 1/(log N)^(A+4) := by
    rw [Real.rpow_neg hn0.le,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hu.trans (log_sizes h).2.2)
  refine hx.trans ?_
  calc
    _ = 10000*N*(2*(1/Real.sqrt z)+(N:ℝ)^(-(1/5):ℝ))*(Real.log N)^4 := by
      rw [Real.rpow_neg hz0.le,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
        Real.sqrt_div hn0.le,hr]
      field_simp
      nlinarith [Real.sq_sqrt hn0.le]
    _ ≤ 10000*N*(2*(1/(log N)^(A+4))+1/(log N)^(A+4))*(log N)^4 := by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring

lemma density_unit (z : ℕ) :
    0 ≤ localDensity z.primesLE ∧ localDensity z.primesLE ≤ 1 := by
  have he (l : ℕ) (hl : l ∈ z.primesLE) : 0 ≤ 1-(l:ℝ)⁻¹ := by
    have hp := (Nat.mem_primesLE.mp hl).2.one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp))
  exact ⟨prod_nonneg he,prod_le_one₀ he fun i _ => sub_le_self _ (by positivity)⟩

lemma weighted_norm (z : ℕ) (u : ℂ) :
    ‖(localDensity z.primesLE:ℂ)*u‖ ≤ ‖u‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_unit z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (density_unit z).2

lemma shift_sum (w : ℕ → ℂ) (S : Finset ℕ) (α : ℝ) (u : ℤ) :
    expSum w S (α+u) = expSum w S α := by
  apply sum_congr rfl
  intro i _
  rw [add_mul,← Int.cast_natCast (R:=ℝ) i,← Int.cast_mul,e_add_intCast]

theorem rough_fourier (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ z k : ℕ, Level N z k A → ∀ α : ℝ,
    ‖R z.primesLE N α - (localDensity z.primesLE:ℂ)*primeExpSum N α‖ ≤
      31000*((N:ℝ)/(log N)^A) := by
  filter_upwards [eventually_ge_atTop 2,
    siegelWalfisz_primeExpSum_log_saving siegelWalfisz (2*(A+6)+2) A] with N hn hw
  intro z k h α
  have hz := h.1
  have hp := h.2.1
  let Q := (N:ℝ)/z
  let u := ⌊α+1/Q⌋
  let β : ℝ := α-u
  have hβ : β ∈ Set.Icc (-(1/Q)) (1-1/Q) := by
    dsimp [β,u]
    constructor <;> linarith [Int.floor_le (α+1/Q),Int.lt_floor_add_one (α+1/Q)]
  rw [show α = β + u by dsimp [β]; ring]
  unfold R primeExpSum
  rw [shift_sum,shift_sum]
  change ‖R z.primesLE N β - (localDensity z.primesLE:ℂ)*primeExpSum N β‖ ≤ _
  have hd : 0 ≤ (N:ℝ)/(log N)^A := by positivity
  by_cases hβ' : β ∈ majorArcs z Q
  · simp only [majorArcs,majorArcDenoms,Nat.floor_natCast,Set.mem_iUnion] at hβ'
    obtain ⟨q,hq,a,ha,hα⟩ := hβ'
    have hq' := mem_Icc.mp hq
    have h₁ := major_R (a:=(a:ℤ)) h (by omega) hq'.1
      (by simpa using (mem_filter.mp ha).2) hq'.2 hα
    rw [Int.cast_natCast,mul_comm _ (localDensity z.primesLE:ℂ),mul_assoc] at h₁
    have h₂ := hw z (by omega) h.2.2.2.1 q hq a ha β hα
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((localDensity z.primesLE:ℂ)*
      ((μ q:ℂ)/q.totient*mainExpSum N (β-a/q))) _).trans ?_
    rw [norm_sub_rev ((localDensity z.primesLE:ℂ)*((μ q:ℂ)/q.totient*mainExpSum N (β-a/q))),← mul_sub]
    exact (add_le_add h₁ ((weighted_norm z _).trans h₂)).trans (by linarith)
  · have he : β ∈ minorArcs z ((N:ℝ)/z) := ⟨hβ,hβ'⟩
    exact (norm_sub_le _ _).trans ((add_le_add (minor_R h he)
      ((weighted_norm z _).trans (minor_prime h hn he))).trans (by linarith))

end
end Barycenter.Triple

-- TripleTrue
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


def primeOnly (n : ℕ) : ℂ := if n.Prime then (log n:ℝ) else 0
def pwgt (z n : ℕ) : ℂ := (localDensity z.primesLE:ℂ) * primeOnly n

lemma remove_powers {N : ℕ} (hn : 1 ≤ N) (α : ℝ) :
    ‖primeExpSum N α - expSum primeOnly (Icc 1 N) α‖ ≤ 2*Real.sqrt N * log N := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have eq : (∑ i ∈ Icc 0 N, if i.Prime then 0 else Λ i) =
      Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hp : i.Prime <;> simp [hp,ArithmeticFunction.vonMangoldt_apply_prime]
  unfold primeExpSum expSum
  rw [Nat.floor_natCast,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (Chebyshev.psi_sub_theta_le h1))
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc
    (by decide : 0 ≤ (1:ℕ)) le_rfl) (fun i _ _ => by split <;> positivity))
  apply sum_le_sum
  intro i _
  rw [← sub_mul,norm_mul,norm_e,mul_one]
  by_cases hp : i.Prime
  · simp [primeOnly,hp,ArithmeticFunction.vonMangoldt_apply_prime]
  · simp [primeOnly,hp,Real.norm_eq_abs,abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]

lemma remove_bound {N z k A : ℕ} (h : Level N z k A) :
    2*Real.sqrt N * log N ≤ 2*((N:ℝ)/(log N)^A) := by
  have hl := h.2.1
  have hp : 0 < log N := by linarith
  have hz := h.1
  have hn : (z:ℝ) ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    exact (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z))
      (by decide : (2:ℕ) ≤ 5)).trans (sizes h).2.2.2.2
  have hs := ((pow_le_pow_right₀ (by linarith : 1 ≤ log N)
    (by omega : A+1 ≤ A+6)).trans (log_sizes h).2.1).trans hn
  rw [pow_succ] at hs
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (N:ℝ)),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]

theorem primes_fourier (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ z k : ℕ, Level N z k A → ∀ α : ℝ,
    ‖R z.primesLE N α - expSum (pwgt z) (Icc 1 N) α‖ ≤
      32000*((N:ℝ)/(log N)^A) := by
  filter_upwards [eventually_ge_atTop 1,rough_fourier A] with N hn ha
  intro z k h α
  have hp := h.2.1
  have eq : expSum (pwgt z) (Icc 1 N) α =
      (localDensity z.primesLE:ℂ)*expSum primeOnly (Icc 1 N) α := by
    simp only [expSum,pwgt,mul_sum,mul_assoc]
  rw [eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((localDensity z.primesLE:ℂ)*primeExpSum N α) _).trans ?_
  rw [← mul_sub]
  exact (add_le_add (ha z k h α) ((weighted_norm z _).trans
    ((remove_powers hn α).trans (remove_bound h)))).trans (by
      linarith [show 0 ≤ (N:ℝ)/(log N)^A by positivity])

end
end Barycenter.Triple

#print axioms Barycenter.Triple.level_exists
#print axioms Barycenter.Triple.rough_fourier
#print axioms Barycenter.Triple.primes_fourier
