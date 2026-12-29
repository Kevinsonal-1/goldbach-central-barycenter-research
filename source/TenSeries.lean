import RowLog
import TwoPrimes
namespace Barycenter.RowEight.Ten
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open AnalyticNumberTheory.AdditiveNumberTheory

def part (n p : ℕ) : ℝ := if p∣n then (p:ℝ)⁻¹ else 0

def binary (n : ℕ) (p : Nat.Primes) := 1 + singularTermBinary p n

lemma binary_nonnegative (n : ℕ) (p : Nat.Primes) : 0 ≤ binary n p := by
  rw [binary,singularTermBinary_prime p.2]
  have hh : (2:ℝ) ≤ p := by exact_mod_cast p.2.two_le
  split
  · have hp : (0:ℝ) < p-1 := by linarith
    positivity
  next h =>
    have hv : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hv
    linarith

lemma part_exp (p : Nat.Primes) : exp (p:ℝ)⁻¹ ≤ 1+1/((p:ℝ)-1) := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast p.2.two_le
  have hp : (0:ℝ) < p-1 := by linarith
  have hy : (0:ℝ) < p := by linarith
  rw [←le_log_iff_exp_le (by positivity)]
  refine le_trans (b:=1-(1+1/((p:ℝ)-1))⁻¹) ?_ (one_sub_inv_le_log_of_pos (by positivity))
  field_simp
  linarith

lemma part_le (he : Even n) (p : Nat.Primes) :
    exp (part n p)*binary 2 p ≤ exp (part 2 p)*binary n p := by
  by_cases h : (p:ℕ) ∣ 2
  · have hd := dvd_trans h (even_iff_two_dvd.mp he)
    simp only [part,binary,singularTermBinary_prime p.2,ite_eq_left h,ite_eq_left hd,le_refl]
  by_cases hd : (p:ℕ) ∣ n
  · have h₂ : binary 2 p ≤ 1 := by
      rw [binary,singularTermBinary_prime p.2,ite_eq_right h]
      exact add_le_of_nonpos_right (neg_nonpos.mpr (by positivity))
    have h₃ : binary n p = 1+1/((p:ℝ)-1) := by
      rw [binary,singularTermBinary_prime p.2,ite_eq_left hd]
    rw [part,part,ite_eq_right h,ite_eq_left hd,exp_zero,one_mul,h₃]
    exact (mul_le_of_le_one_right (exp_pos _).le h₂).trans (part_exp p)
  simp only [part,binary,singularTermBinary_prime p.2,ite_eq_right h,ite_eq_right hd,le_refl]

lemma part_sum {S : Finset Nat.Primes} (hn : 0<n)
    (hs : n.primeFactors ⊆ S.image (fun p : Nat.Primes => p.val)) :
    ∑ p∈S,part n p = loss n := by
  have hh : (S.image (fun p : Nat.Primes => p.val)).filter (fun p => p ∣ n) = n.primeFactors := by
    ext i
    constructor
    · intro hi
      obtain ⟨hx,hd⟩ := mem_filter.mp hi
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact Nat.mem_primeFactors.mpr ⟨p.2,hd,hn.ne'⟩
    · intro hi
      exact mem_filter.mpr ⟨hs hi,(Nat.mem_primeFactors.mp hi).2.1⟩
  have hi : Set.InjOn (fun p : Nat.Primes => p.val) (S : Set Nat.Primes) :=
    fun _ _ _ _ h => Subtype.ext h
  rw [loss,←hh,sum_filter,sum_image hi]
  rfl

lemma has_all (n : ℕ) :
    ∀ᶠ S : Finset Nat.Primes in atTop, n.primeFactors ⊆ S.image (fun p : Nat.Primes => p.val) := by
  let g : {x // x∈n.primeFactors} → Nat.Primes :=
    fun x => ⟨x.val,(Nat.mem_primeFactors.mp x.property).1⟩
  filter_upwards [eventually_ge_atTop (n.primeFactors.attach.image g)] with S hs p hp
  exact mem_image.mpr ⟨g ⟨p,hp⟩,hs (mem_image.mpr ⟨_,mem_attach _ _,rfl⟩),rfl⟩

theorem series_strength (hn : 2 ≤ n) (he : Even n) :
    inflation n ≤ inflation 2 * goldbachBinarySingularSeries n := by
  have h₂ := one_le_goldbachBinarySingularSeries_of_even (N:=2) (by decide) (by decide)
  refine (le_mul_of_one_le_right (inflation_pos n).le h₂).trans ?_
  obtain ⟨hm₂,hb₂⟩ := goldbachBinarySingularSeries_eq_tprod (N:=2) (by decide)
  obtain ⟨hm,hb⟩ := goldbachBinarySingularSeries_eq_tprod (N:=n) (by omega)
  rw [hb₂,hb]
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul hm₂.hasProd) (tendsto_const_nhds.mul hm.hasProd) ?_
  filter_upwards [has_all n,has_all 2] with S hs hs₂
  change inflation n * ∏ p∈S,binary 2 p ≤ inflation 2 * ∏ p∈S,binary n p
  rw [inflation,inflation,←part_sum (by omega : 0<n) hs,←part_sum (by decide : 0<2) hs₂,
    Real.exp_sum,Real.exp_sum,←prod_mul_distrib,←prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun p _ => mul_nonneg (exp_pos _).le
    (binary_nonnegative 2 p)) (fun p _ => part_le he p)

#print axioms part_le
#print axioms series_strength
end
end Barycenter.RowEight.Ten
