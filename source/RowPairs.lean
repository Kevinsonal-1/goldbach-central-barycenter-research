import RowCount
import RowBound
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}
abbrev Entry := Σ _y : ℕ, ℕ × ℕ
def scope (m : ℕ) := range (2*m+1)
def catalogue (m : ℕ) : Finset Entry :=
  (scope m).sigma fun y => work m y ×ˢ work m y
def encode (x : Entry) := stack x.1 x.2.1 x.2.2
def trials (m : ℕ) := (catalogue m).image encode

lemma code_inj : Function.Injective encode := by
  rintro ⟨a,b,c⟩ ⟨q,r,s⟩ h
  change stack a b c = stack q r s at h
  have ha : a=q := congrFun h 0
  have hb : b=r := congrFun h 1
  have hc : c=s := congrFun h 2
  subst a b c
  rfl

def count (m y : ℕ) : ℝ := (work m y).card
def energy (m : ℕ) := ∑ y∈scope m,(count m y)^2
def sieveLoss := 256*major
lemma sieveLoss_pos : 0 < sieveLoss := mul_pos (by norm_num) major_pos

lemma trials_count (m : ℕ) : ((trials m).card:ℝ) = energy m := by
  rw [trials,card_image_of_injective _ code_inj,catalogue,card_sigma,Nat.cast_sum,energy]
  simp [sq,count]

lemma trials_info (hz : 4*z < m) (hv : 2*m < 48*t) :
    trials m ⊆ block (48*t) ∧ ∀ x∈trials m, survives (sampler m) (sievers z) x := by
  have h (x : Point) (hx : x∈trials m) :
      x∈block (48*t) ∧ survives (sampler m) (sievers z) x := by
    obtain ⟨⟨y,q,r⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨_,h₁⟩ := mem_sigma.mp hy
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₁
    exact ⟨stack_mem h₂ h₃ hv,avoid_stack h₂ h₃ hz⟩
  exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩

theorem energy_bound : ∀ᶠ m : ℕ in atTop,
    energy m * (log m)^8 ≤ sieveLoss * (inflation m)^4 * (m:ℝ)^3 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp system_bound
  filter_upwards [eventually_ge_atTop (5*M+125:ℕ)] with m h
  let t := m/5
  have ht : M ≤ t ∧ 4*t < m ∧ 2*m < 48*t ∧ 25 ≤ t := by unfold t;omega
  obtain ⟨z,_,htz,he⟩ := hM t ht.1
  obtain ⟨hs,hv⟩ := trials_info (by omega : 4*z < m) ht.2.2.1
  have ha := he m (by omega) (sampler_centered m) hs hv
  have hX : t ≤ m := by omega
  have ht' : 0 < t := by omega
  have hm' : 0 < m := by omega
  have hl : log m ≤ 2 * log t := by
    have hu : m ≤ t^2 := by
      have : 25 ≤ t := ht.2.2.2
      nlinarith [ht.2.2.1]
    have hw := log_le_log (by positivity) (show (m:ℝ)≤(t:ℝ)^2 by exact_mod_cast hu)
    rwa [log_pow,show ((2:ℕ):ℝ)=2 by norm_num] at hw
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg m) hl 8)
    (Nat.cast_nonneg (α:=ℝ) (trials m).card)
  rw [mul_pow] at hr
  have hh := ha.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg t) (Nat.cast_le.mpr hX) 3)
    (mul_nonneg major_pos.le (by positivity)))
  rw [trials_count] at hr hh
  unfold sieveLoss
  linarith only [hr,hh]

#print axioms energy_bound
end
end Barycenter.RowEight
