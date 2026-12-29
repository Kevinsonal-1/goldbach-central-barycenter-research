import NineSampler
import NineBound
import RowPairs
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


variable {a : ℤ} {y q r l : ℕ} {Y : Finset ℕ}

def Positioned (t : ℕ) (a : ℤ) (y : ℕ) :=
  ∃ p : ℕ, t < p ∧ p.Prime ∧ (y:ℤ) = 4*p+a

lemma cut_survives (hz : z ≤ t) (hy : Positioned t a y) (hl : l∈sievers z) :
    (y:ZMod l) ≠ a := by
  obtain ⟨p,hp,hpr,he⟩ := hy
  obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hl).1
  let _ : Fact l.Prime := ⟨hb⟩
  have hv : (y:ZMod l) = 4*p+a := by
    have hh := congrArg (fun b : ℤ => (b:ZMod l)) he
    simpa using hh
  have hp' : (p:ZMod l) ≠ 0 := fun h =>
    ((ha.trans hz).trans_lt hp).ne
      ((Nat.prime_dvd_prime_iff_eq hb hpr).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have h₄ : (4:ZMod l) ≠ 0 := by
    have hl' := (sievers_valid z l hl).2
    have h : ¬ l∣4 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 4 l).mp h
  rw [hv]
  exact fun h => mul_ne_zero h₄ hp' (add_right_cancel (h.trans (zero_add _).symm))

lemma avoid_meter (hq : q∈work m y) (hr : r∈work m y) (hm : 4*z < m)
    (hz : z ≤ t) (hy : Positioned t a y) :
    survives (meter m a) (sievers z) (stack y q r) := by
  intro l hl
  have hh : residue l (stack y q r) 0 ≠ a := cut_survives hz hy hl
  have hs := avoid_stack hq hr hm l hl
  unfold sampler at hs
  have hsum := (div_eq_iff (Barycenter.RowEight.cost_bounds m l).1.ne').mp hs
  rw [meter,hsum,cut,ite_eq_right hh,sub_zero,div_eq_iff (cost_bounds m l).1.ne']
  change 1/(l:ℝ)*(4*width m l)+1/(l:ℝ) = 1/(l:ℝ)*(4*width m l+1)
  ring

def samples (m : ℕ) (Y : Finset ℕ) :=
  (Y.sigma fun y => work m y ×ˢ work m y).image encode

lemma sample_size (m : ℕ) (Y : Finset ℕ) :
    ((samples m Y).card:ℝ) = ∑ y∈Y,(count m y)^2 := by
  rw [samples,card_image_of_injective _ code_inj,card_sigma,Nat.cast_sum]
  simp [sq,count]

lemma sample_info (hz : z ≤ t) (hm : 4*z < m) (hu : 2*m < 48*t)
    (hy : ∀ y∈Y, Positioned t a y) :
    samples m Y ⊆ block (48*t) ∧ ∀ x∈samples m Y,survives (meter m a) (sievers z) x := by
  have h (x : Point) (hx : x∈samples m Y) :
      x∈block (48*t) ∧ survives (meter m a) (sievers z) x := by
    obtain ⟨⟨y,q,r⟩,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,h₁⟩ := mem_sigma.mp hs
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₁
    exact ⟨stack_mem h₂ h₃ hu,avoid_meter h₂ h₃ hm hz (hy _ ha)⟩
  exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩

theorem nine_energy : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, 16*t ≤ m → m ≤ 20*t →
    ∀ (a : ℤ) (Y : Finset ℕ), (∀ y∈Y, Positioned t a y) →
      (∑ y∈Y,(count m y)^2)*(log t)^9 ≤ major * (inflation m)^4 * (t:ℝ)^3 := by
  filter_upwards [system_bound] with t ht m hm hu a Y hy
  obtain ⟨z,hb,hz,h⟩ := ht
  obtain ⟨hs,hv⟩ := sample_info hz (by omega : 4*z < m) (by omega) hy
  have hh := h m (by omega) (meter_centered m a) hs hv
  rwa [sample_size] at hh

#print axioms cut_survives
#print axioms nine_energy
end
end Barycenter.RowEight.Nine
