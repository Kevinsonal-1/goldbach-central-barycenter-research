import FourCells
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}
variable {X : ℕ}


abbrev Entry := Σ _n : ℕ, ℕ × ℕ × (Fin 3 → ℕ)
def catalogue (X : ℕ) : Finset Entry :=
  (Icc (2*X) (4*X)).sigma fun n =>
    row X n ×ˢ row X n ×ˢ (Fintype.piFinset fun _ : Fin 3 => range X)
def encode (x : Entry) := stack x.1 x.2.1 x.2.2.1 x.2.2.2
def trials (X : ℕ) := (catalogue X).image encode

lemma code_inj : Function.Injective encode := by
  rintro ⟨n,p,s,F⟩ ⟨m,q,r,G⟩ h
  change stack n p s F = stack m q r G at h
  have hn : n=m := congrFun h 0
  have hp : p=q := congrFun h 1
  have hs : s=r := congrFun h 2
  have hf : F=G := by
    funext k
    simpa only [stack,Fin.cons_succ] using congrFun h k.succ.succ.succ
  subst m q r G
  rfl

def rowEnergy (X : ℕ) := ∑ n∈Icc (2*X) (4*X),((row X n).card:ℝ)^2

lemma trials_count (X : ℕ) :
    ((trials X).card:ℝ) = rowEnergy X * (X:ℝ)^3 := by
  rw [trials,card_image_of_injective _ code_inj,catalogue,card_sigma,Nat.cast_sum,rowEnergy,sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  simp [sq,mul_assoc]

lemma trials_info (hz : 4*z ≤ X) (hp : 0 < z) (hv : 4*X < 48*t) :
    trials X ⊆ block (48*t) ∧ ∀ x∈trials X, survives (sampler 0) (sievers z) x := by
  have h (x : Point) (hx : x∈trials X) :
      x∈block (48*t) ∧ survives (sampler 0) (sievers z) x := by
    obtain ⟨⟨n,p,s,F⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨_,h₁⟩ := mem_sigma.mp hy
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₁
    obtain ⟨h₄,h₅⟩ := mem_product.mp h₃
    have hF : ∀ k,F k∈range X := Fintype.mem_piFinset.mp h₅
    exact ⟨stack_mem h₂ h₄ hv (fun k => mem_range.mp (hF k)),avoid_stack h₂ h₄ hz hp F⟩
  exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩

theorem row_square : ∀ᶠ X : ℕ in atTop,
    rowEnergy X * (log X)^4 ≤ 16*major*(X:ℝ)^3 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp system_bound
  filter_upwards [eventually_ge_atTop (4*M+100:ℕ)] with X h
  let t := X/4
  have ht : M ≤ t ∧ 4*t ≤ X ∧ 4*X < 48*t ∧ 25 ≤ t := by unfold t;omega
  obtain ⟨z,hz,htz,he⟩ := hM t ht.1
  obtain ⟨hs,hv⟩ := trials_info (by omega : 4*z ≤ X) (by omega) ht.2.2.1
  have ha := he (sampler_centered 0) hs hv
  have hX : t ≤ X := by omega
  have ht' : 0 < t := by omega
  have hx' : 0 < X := by omega
  have hl : log X ≤ 2 * log t := by
    have hu : X ≤ t^2 := by
      have : 25 ≤ t := ht.2.2.2
      nlinarith [ht.2.2.1]
    have hw := log_le_log (by positivity) (show (X:ℝ)≤(t:ℝ)^2 by exact_mod_cast hu)
    rwa [log_pow,show ((2:ℕ):ℝ)=2 by norm_num] at hw
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg X) hl 4)
    (Nat.cast_nonneg (α:=ℝ) (trials X).card)
  rw [mul_pow] at hr
  have hh := ha.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg t) (Nat.cast_le.mpr hX) 6) major_pos.le)
  rw [trials_count] at hr hh
  apply le_of_mul_le_mul_right _ (by positivity : 0<(X:ℝ)^3)
  linarith only [hr,hh]

#print axioms row_square
end
end Barycenter.Quartet
