import TowerKernel
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {T N n : ℕ} {C : ℝ}

lemma square_tail (hT : 1 ≤ T) (ht : ∀ q∈P,T < q) :
    (T:ℝ)*(∑ q : ↥P,1/(q.val:ℝ)^2) ≤ 1 := by
  let F (i : ℕ) := 1/((T:ℝ)+i)
  let G (q : ↥P) := q.val - T - 1
  have hg (q : ↥P) : T+G q+1=q.val := by unfold G; have := ht _ q.property; omega
  have hgi : Function.Injective G := by
    intro p q he
    exact Subtype.ext (by rw [←hg p,he,hg q])
  have h₀ : (0:ℝ) < T := by exact_mod_cast hT
  have hstep (i : ℕ) : 1/((T:ℝ)+i+1)^2 ≤ F i-F (i+1) := by
    unfold F
    rw [Nat.cast_add,Nat.cast_one,←add_assoc]
    have ha : 0 < (T:ℝ)+i := by positivity
    field_simp
    linarith
  let M := univ.sup G + 1
  have hm : univ.image G ⊆ range M := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hq))
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun i => F i-F (i+1)) hm
    (fun i _ _ => le_trans (by positivity) (hstep i))
  have hh' : ∑ i∈range M,(F i-F (i+1)) = F 0-F M := by
    have hs' := Finset.sum_range_sub F M
    rw [sum_sub_distrib] at hs' ⊢
    linarith
  rw [sum_image hgi.injOn,hh'] at hh
  have hs : (∑ q : ↥P,1/(q.val:ℝ)^2) ≤ F 0 - F M := by
    refine le_trans ?_ hh
    refine sum_le_sum fun q _ => ?_
    have he : (T:ℝ)+G q+1=q.val := by exact_mod_cast hg q
    rw [←he]
    exact hstep _
  have hf : 0 ≤ F M := by unfold F; positivity
  have hz : F 0=1/(T:ℝ) := by simp [F]
  rw [hz] at hs
  rw [mul_comm,←le_div_iff₀ h₀]
  linarith

def cost (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ q : ↥P,if q.val ∣ n then 1/(q.val:ℝ) else 0

def extra (T p : ℕ) := exp ((T:ℝ)/p)-1

lemma extra_pos (T p : ℕ) : 0 ≤ extra T p :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

lemma cost_exp (hT : 1 ≤ T) (ht : ∀ q∈P,T < q) :
    ∏ q : ↥P,(1+extra T q.val / q.val) ≤ exp (exp 1) := by
  have h : (∑ q : ↥P,extra T q.val/q.val) ≤ exp 1 := by
    refine le_trans (b:=exp 1*(T*∑ q : ↥P,1/(q.val:ℝ)^2)) ?_
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (square_tail hT ht) (exp_pos 1).le)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun q _ => ?_
    have hh : (T:ℝ) < q.val := by exact_mod_cast ht _ q.property
    have hp : 0 < (q.val:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) T]
    let x := (T:ℝ)/q.val
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
    rw [←exp_add,neg_add_cancel,exp_zero] at h₁
    have hx : x ≤ 1 := (div_le_one hp).mpr hh.le
    have h₂ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by positivity : 0 ≤ (T:ℝ)/q.val)
    have h₃ : extra T q.val ≤ x*exp 1 := by
      unfold extra
      unfold x at *
      linarith
    refine (div_le_div_of_nonneg_right h₃ hp.le).trans_eq ?_
    unfold x
    ring
  refine le_trans ?_ (exp_le_exp.mpr h)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun q _ => add_nonneg zero_le_one
    (div_nonneg (extra_pos _ _) (Nat.cast_nonneg _)))
    (fun q _ => by simpa [add_comm] using add_one_le_exp (extra T q.val/q.val))
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {T N n : ℕ} {C : ℝ}

lemma cost_expand (P : Finset ℕ) (n T : ℕ) :
    exp (T*cost P n) = ∑ s : Finset ↥P,(∏ q∈s,extra T q.val) *
        (if ∀ q∈s, q.val ∣ n then (1:ℝ) else 0) := by
  have he (q : ↥P) : exp (T*(if q.val ∣ n then 1/(q.val:ℝ) else 0)) =
      1 + extra T q.val * (if q.val ∣ n then (1:ℝ) else 0) := by
    split <;> simp [extra]
    ring
  rw [cost,mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [prod_one_add]
  have hu : (univ : Finset ↥P).powerset = univ := by
    ext s
    exact mem_powerset.trans (iff_of_true (subset_univ s) (mem_univ _))
  rw [hu]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib,prod_boole]
  split_ifs <;> rfl

lemma cost_divisor (hp : ∀ q∈P,q.Prime) (s : Finset ↥P) (N : ℕ) :
    ∑ n∈Icc 1 N,(if ∀ q∈s,q.val ∣ n then (1:ℝ) else 0) ≤ (N:ℝ)/modulus s := by
  let B := (Icc 1 N).filter fun n => ∀ q∈s,q.val ∣ n
  have hd := mod_pos hp s
  have he (n : ℕ) (hn : n∈B) : modulus s * (n/modulus s) = n := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    apply Nat.mul_div_cancel'
    have hs : s.image Subtype.val ⊆ n.primeFactors := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
      exact Nat.mem_primeFactors.mpr ⟨hp _ r.property,h₂ _ hr, (show 0 < n from (mem_Icc.mp h₁).1).ne'⟩
    have hh := dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd _)
    rw [prod_image Subtype.val_injective.injOn] at hh
    exact hh
  have ht : B.card ≤ (Icc 1 (N/modulus s)).card := by
    apply card_le_card_of_injOn (fun n => n/modulus s)
    · intro n hn
      obtain ⟨hp',hn'⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have hi := he n hn
      exact mem_Icc.mpr ⟨by
        by_contra! h
        rw [show n/modulus s = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h),mul_zero] at hi
        omega,Nat.div_le_div_right hn'⟩
    intro x hx y hy hxy
    exact (he x hx).symm.trans ((congrArg (modulus s * ·) hxy).trans (he y hy))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  have heq : ∑ n∈Icc 1 N,(if ∀ q∈s,q.val ∣ n then (1:ℝ) else 0) = (B.card:ℝ) := by
    rw [←mul_one (B.card:ℝ),←nsmul_eq_mul,←sum_const]
    unfold B
    rw [sum_filter]
  rw [heq,le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < modulus s)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp ht
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {T N n : ℕ} {C : ℝ}

theorem cost_moment (hT : 1 ≤ T) (ht : ∀ q∈P,T < q) (hp : ∀ q∈P,q.Prime) (N : ℕ) :
    ∑ n∈Icc 1 N,exp (T*cost P n) ≤ N*exp (exp 1) := by
  simp_rw [cost_expand P _ T]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_exp hT ht) (Nat.cast_nonneg N))
  rw [prod_one_add,show (univ : Finset ↥P).powerset = univ by
    ext s
    exact mem_powerset.trans (iff_of_true (subset_univ s) (mem_univ _)),mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [←mul_sum,prod_div_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (cost_divisor hp s N)
    (prod_nonneg fun q _ => extra_pos T q.val)) ?_
  rw [modulus,Nat.cast_prod]
  exact le_of_eq (by ring)

def costly (P : Finset ℕ) (N : ℕ) (C : ℝ) :=
  (Icc 1 N).filter fun n => C < cost P n

theorem cost_tail (hT : 1 ≤ T) (ht : ∀ q∈P,T < q) (hp : ∀ q∈P,q.Prime) (N : ℕ) (C : ℝ) :
    ((costly P N C).card:ℝ) * exp (T*C) ≤ N*exp (exp 1) := by
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (cost_moment hT ht hp N)
  refine le_trans (b:=∑ n∈costly P N C,exp (T*cost P n)) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le))
  exact sum_le_sum fun n hn => exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mem_filter.mp hn).2.le (Nat.cast_nonneg _))
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {T N n : ℕ} {C : ℝ}

def exclude (P : Finset ℕ) (S : Finset ℕ) (C : ℝ) (f : ℕ → ℤ) :=
  S.filter fun i => f i=0 ∨ C < cost P (f i).natAbs

theorem exclude_card {S : Finset ℕ} {f : ℕ → ℤ} (hf : Set.InjOn f S)
    (hb : ∀ i∈S,(f i).natAbs ≤ N) (P : Finset ℕ) (C : ℝ) :
    (exclude P S C f).card ≤ 1+2*(costly P N C).card := by
  let A := costly P N C
  let E := insert (0:ℤ) ((A.image fun n : ℕ => (n:ℤ)) ∪ (A.image fun n : ℕ => -(n:ℤ)))
  have hu : (exclude P S C f).card ≤ E.card := by
    refine card_le_card_of_injOn f ?_ (hf.mono ?_)
    · intro i hi
      obtain ⟨his,hi'⟩ := mem_filter.mp hi
      rcases hi' with h|h
      · exact mem_insert.mpr (.inl h)
      by_cases h₀ : f i=0
      · exact mem_insert.mpr (.inl h₀)
      have hm : (f i).natAbs ∈ A := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr h₀,hb i his⟩,h⟩
      refine mem_insert.mpr (.inr (mem_union.mpr ?_))
      rcases le_total 0 (f i) with hi|hi
      · exact .inl (mem_image.mpr ⟨(f i).natAbs,hm,by omega⟩)
      exact .inr (mem_image.mpr ⟨(f i).natAbs,hm,by omega⟩)
    exact fun i hi => (mem_filter.mp hi).1
  refine hu.trans ?_
  have ht := card_insert_le (0:ℤ) ((A.image fun n : ℕ => (n:ℤ)) ∪ (A.image fun n : ℕ => -(n:ℤ)))
  have hh := (card_union_le (A.image fun n : ℕ => (n:ℤ)) (A.image fun n : ℕ => -(n:ℤ))).trans
    (Nat.add_le_add card_image_le card_image_le)
  change E.card ≤ 1+2*A.card
  unfold E
  omega

def conflicts {ι : Type} (P : Finset ℕ) (S : Finset ℕ) (C : ℝ) (I : Finset ι) (f : ι → ℕ → ℤ) :=
  I.biUnion fun i => exclude P S C (f i)

theorem conflict_bound {ι : Type} {S : Finset ℕ} {I : Finset ι} {f : ι → ℕ → ℤ}
    (hT : 1 ≤ T) (ht : ∀ q∈P,T < q) (hp : ∀ q∈P,q.Prime)
    (hf : ∀ i∈I,Set.InjOn (f i) S) (hb : ∀ i∈I,∀ n∈S,(f i n).natAbs ≤ N) (C : ℝ) :
    ((conflicts P S C I f).card:ℝ)*exp (T*C) ≤
      I.card*(exp (T*C)+2*(N*exp (exp 1))) := by
  have hh : (conflicts P S C I f).card ≤ I.card*(1+2*(costly P N C).card) := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i hi => exclude_card (hf _ hi) (hb _ hi) P C)).trans ?_)
    simp
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hh'
  refine (mul_le_mul_of_nonneg_right hh' (exp_pos _).le).trans ?_
  rw [mul_assoc,add_mul,one_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (cost_tail hT ht hp N C) (by norm_num))) (Nat.cast_nonneg _)
end
end Barycenter.TowerMoment
#print axioms Barycenter.TowerMoment.square_tail
#print axioms Barycenter.TowerMoment.cost_moment
#print axioms Barycenter.TowerMoment.cost_tail
#print axioms Barycenter.TowerMoment.exclude_card
#print axioms Barycenter.TowerMoment.conflict_bound
