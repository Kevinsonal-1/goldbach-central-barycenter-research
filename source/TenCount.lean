import TenSampler
import TenLog
import NineCount
namespace Barycenter.RowEight.Ten
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Nine (samples sample_size cut)
variable {a : ℤ} {y q r l : ℕ} {Y : Finset ℕ}

/-- Both parent labels are genuine large primes. -/
def DualPosition (t m : ℕ) (a : ℤ) (y : ℕ) : Prop :=
  (∃ p : ℕ, t < p ∧ p.Prime ∧ (y:ℤ) = 4*p+a) ∧
  (∃ s : ℕ, t < s ∧ s.Prime ∧ (y:ℤ)+4*s = a+4*(parent m))

lemma cut_survives (hz : z ≤ t) (hy : DualPosition t m a y) (hl : l∈sievers z) :
    (y:ZMod l) ≠ a ∧ (y:ZMod l) ≠ ((a+4*(parent m):ℤ):ZMod l) := by
  refine ⟨Nine.cut_survives hz hy.1 hl,?_⟩
  obtain ⟨s,hs,hpr,he⟩ := hy.2
  obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hl).1
  let _ : Fact l.Prime := ⟨hb⟩
  have hv : (y:ZMod l)+4*s = ((a+4*(parent m):ℤ):ZMod l) := by
    have hh := congrArg (fun b : ℤ => (b:ZMod l)) he
    simpa using hh
  have hs' : (s:ZMod l) ≠ 0 := fun h =>
    ((ha.trans hz).trans_lt hs).ne
      ((Nat.prime_dvd_prime_iff_eq hb hpr).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have h₄ : (4:ZMod l) ≠ 0 := by
    have hl' := (sievers_valid z l hl).2
    have h : ¬ l∣4 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 4 l).mp h
  exact fun h => mul_ne_zero h₄ hs' (add_left_cancel ((hv.trans h.symm).trans (add_zero _).symm))

lemma avoid_meter (hq : q∈work m y) (hr : r∈work m y) (hm : 4*z < m)
    (hz : z ≤ t) (hy : DualPosition t m a y) :
    survives (meter m a) (sievers z) (stack y q r) := by
  intro l hl
  have hh : residue l (stack y q r) 0 ≠ a ∧
      residue l (stack y q r) 0 ≠ ((a+4*(parent m):ℤ):ZMod l) := cut_survives hz hy hl
  have hs := avoid_stack hq hr hm l hl
  unfold sampler at hs
  have hsum := (div_eq_iff (Barycenter.RowEight.cost_bounds m l).1.ne').mp hs
  rw [meter,hsum,pairCut,cut,cut,ite_eq_right hh.1,ite_eq_right hh.2,
    sub_zero,div_eq_iff (cost_bounds m l).1.ne']
  change 1/(l:ℝ)*(4*width m l)+(1/(l:ℝ)+if l∣parent m then 0 else 1/(l:ℝ)) =
    1/(l:ℝ)*(4*width m l+width (parent m) l)
  unfold width
  split_ifs <;> ring

lemma sample_info (hz : z ≤ t) (hm : 4*z < m) (hu : 2*m < 48*t)
    (hy : ∀ y∈Y, DualPosition t m a y) :
    samples m Y ⊆ block (48*t) ∧ ∀ x∈samples m Y,survives (meter m a) (sievers z) x := by
  have h (x : Point) (hx : x∈samples m Y) :
      x∈block (48*t) ∧ survives (meter m a) (sievers z) x := by
    obtain ⟨⟨y,q,r⟩,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,h₁⟩ := mem_sigma.mp hs
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₁
    exact ⟨stack_mem h₂ h₃ hu,avoid_meter h₂ h₃ hm hz (hy _ ha)⟩
  exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩

theorem ten_energy : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, 16*t ≤ m → m ≤ 20*t →
    ∀ (a : ℤ) (Y : Finset ℕ), (∀ y∈Y, DualPosition t m a y) →
      (∑ y∈Y,(count m y)^2)*(log t)^10 ≤ major * (inflation m)^4 * inflation (parent m) * (t:ℝ)^3 := by
  filter_upwards [system_bound] with t ht m hm hu a Y hy
  obtain ⟨z,hb,hz,h⟩ := ht
  obtain ⟨hs,hv⟩ := sample_info hz (by omega : 4*z < m) (by omega) hy
  have hh := h m (by omega) (meter_centered m a) hs hv
  rwa [sample_size] at hh


#print axioms cut_survives
#print axioms ten_energy
end
end Barycenter.RowEight.Ten
