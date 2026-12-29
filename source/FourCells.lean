-- Uses the consolidated JointOverlap module.
import FourValues
import JointOverlap
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}
variable {X : ℕ}


def row (X n : ℕ) := (range (4*X)).filter fun p => (n,p)∈band X
def stack (n p s : ℕ) (F : Fin 3 → ℕ) : Point :=
  Fin.cons n (Fin.cons p (Fin.cons s F))
def which (p s : ℕ) (b : Bool) := if b then s else p

lemma large_pair (hp : p∈row X n) (hz : 4*z ≤ X) (hz' : 0 < z) :
    z < p ∧ z < n-p ∧ p < n ∧ p.Prime ∧ (n-p).Prime := by
  obtain ⟨h,_,hh,hm⟩ := mem_filter.mp (mem_filter.mp hp).2
  have hv : 2*X≤n ∧ n≤4*X := mem_Icc.mp (mem_product.mp h).1
  change Mid n p at hm
  unfold Mid at hm
  exact ⟨by omega, by omega, hh⟩

lemma stack_mem (hp : p∈row X n) (hs : s∈row X n) (hz : 4*X < 48*t)
    {F : Fin 3 → ℕ} (hf : ∀ k,F k<X) : stack n p s F ∈ block (48*t) := by
  have hp' := mem_range.mp (mem_filter.mp hp).1
  have hs' := mem_range.mp (mem_filter.mp hs).1
  have hn : n≤4*X := (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).2).1).1).2
  apply block_mem.mpr
  intro i
  refine Fin.cases (by change n<_;omega) (fun i => ?_) i
  refine Fin.cases (by change p<_;omega) (fun i => ?_) i
  refine Fin.cases (by change s<_;omega) (fun i => ?_) i
  rw [stack,Fin.cons_succ,Fin.cons_succ,Fin.cons_succ]
  have := hf i
  omega

lemma avoid_stack (hp : p∈row X n) (hs : s∈row X n) (hz : 4*z ≤ X) (hz' : 0 < z)
    (F : Fin 3 → ℕ) : survives (sampler 0) (sievers z) (stack n p s F) := by
  intro l hl
  obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hl).1
  have hn (a : ℕ) (h : a.Prime) (ha' : z < a) : (a:ZMod l) ≠ 0 := by
    intro h₀
    exact (ha.trans_lt ha').ne
      ((Nat.prime_dvd_prime_iff_eq hb h).mp ((ZMod.natCast_eq_zero_iff _ _).mp h₀))
  have he (i : Label) : form 0 i (residue l (stack n p s F)) ≠ 0 := by
    rcases i with ⟨b,u⟩
    have h : which p s b ∈ row X n := by cases b;exact hp;exact hs
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := large_pair h hz hz'
    have ho : stack n p s F (owner b) = which p s b := by cases b <;> rfl
    cases u
    · simpa only [form,slope,residue,Bool.false_eq_true,ite_false,ho] using hn _ h₄ h₁
    have hh := hn _ h₅ h₂
    rw [Nat.cast_sub h₃.le] at hh
    simp only [form,slope,residue,ite_true,ho]
    exact hh
  simp only [sampler,bump,ite_eq_right (he _),sub_zero,sum_const,nsmul_eq_mul,card_univ,label_card]
  push_cast
  ring

#print axioms avoid_stack
end
end Barycenter.Quartet
