import Mathlib
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {α : Type} [Fintype α] {A : Finset (Finset α)} {m : ℕ}
variable {R E : ℝ} {a : α → ℝ} {f : Finset α → ℕ → ℝ} {Y : Finset ℕ}

def cols (g : Fin m → Finset α) (p : α) := univ.filter fun i => p∈g i

def weight (x : ℝ) (s : Finset (Fin m)) :=
  if s.card = 1 then (0:ℝ) else x^s.card

def localSum (m : ℕ) (x : ℝ) := ∑ s : Finset (Fin m),weight x s

omit [Fintype α] in
lemma column_inj : Function.Injective (cols (α:=α) (m:=m)) := by
  intro g h he
  funext i
  ext p
  have hs := congrFun he p
  simpa [cols] using (show i∈cols g p ↔ i∈cols h p by rw [hs])

lemma rearrange (g : Fin m → Finset α) (a : α → ℝ) :
    ∏ i,∏ p∈g i,a p = ∏ p,(a p)^(cols g p).card := by
  have hs (i : Fin m) : ∏ p∈g i,a p = ∏ p : α,if p∈g i then a p else 1 := by
    rw [←prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [hs]
  rw [prod_comm]
  refine prod_congr rfl fun p _ => ?_
  rw [←prod_filter,prod_const]
  rfl

lemma weight_pos (ha : 0 ≤ R) (s : Finset (Fin m)) : 0 ≤ weight R s := by
  unfold weight
  split <;> positivity

lemma euler (ha : ∀ p, 0 ≤ a p) (M : Finset (Fin m → Finset α)) :
    ∑ g∈M,∏ p,weight (a p) (cols g p) ≤ ∏ p,localSum m (a p) := by
  let F := fun h : α → Finset (Fin m) => ∏ p,weight (a p) (h p)
  have he : (∏ p,localSum m (a p)) = ∑ h : α → Finset (Fin m),F h := by
    unfold localSum F
    rw [prod_univ_sum]
    simp
  rw [he]
  have hh := sum_le_sum_of_subset_of_nonneg
    (show M.image cols ⊆ (univ:Finset (α → Finset (Fin m))) from subset_univ _)
    (f:=F) (fun i _ _ => prod_nonneg fun p _ => weight_pos (ha p) _)
  rw [sum_image column_inj.injOn] at hh
  exact hh
end
end Barycenter.TowerMoment

namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {α : Type} [Fintype α] {A : Finset (Finset α)} {m : ℕ}
variable {R E : ℝ} {a : α → ℝ} {f : Finset α → ℕ → ℝ} {Y : Finset ℕ}


def family (A : Finset (Finset α)) (m : ℕ) := Fintype.piFinset fun _ : Fin m => A

def Centered (Y : Finset ℕ) (A : Finset (Finset α)) (m : ℕ)
    (f : Finset α → ℕ → ℝ) (E : ℝ) :=
  ∀ g∈family A m, ∀ p, (cols g p).card = 1 →
    |∑ y∈Y,∏ i,f (g i) y| ≤ E

omit [Fintype α] in
lemma factor_one (hR : 1 ≤ R) (_ha : ∀ p,0 ≤ a p)
    {S : Finset α} (hs : S.Nonempty) {b : ℝ} (hf : |b| ≤ ∏ p∈S,a p) :
    |R*b| ≤ ∏ p∈S,R*a p := by
  have hp : 0 < R := by linarith
  rw [abs_mul,abs_of_pos hp,prod_mul_distrib,prod_const]
  exact mul_le_mul (by simpa using pow_le_pow_right₀ hR (show 1 ≤ S.card from card_pos.mpr hs))
    hf (abs_nonneg _) (by positivity)

lemma summand (hR : 1 ≤ R) (ha : ∀ p,0 ≤ a p) (hs : ∀ s∈A,s.Nonempty)
    (hf : ∀ s∈A,∀ y∈Y,|f s y| ≤ ∏ p∈s,a p)
    (he : 0 ≤ E) (hc : Centered Y A m f E)
    (g : Fin m → Finset α) (hg : g∈family A m) :
    R^m * ∑ y∈Y,∏ i,f (g i) y ≤
      R^m*E + (Y.card:ℝ)*∏ p,weight (R*a p) (cols g p) := by
  have hR₀ : 0 < R := by linarith
  by_cases h : ∃ p, (cols g p).card = 1
  · obtain ⟨p,hp⟩ := h
    have hw := prod_nonneg (s:=(univ:Finset α)) (f:=fun r => weight (R*a r) (cols g r))
      (fun r _ => weight_pos (mul_nonneg hR₀.le (ha r)) _)
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc _ hg p hp))
      (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  push Not at h
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [mul_sum,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun y hy => ?_
  have hx : R^m*(∏ i,f (g i) y) = ∏ i,R*f (g i) y := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [hx]
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  refine le_trans (b:=∏ i,∏ p∈g i,R*a p)
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_) ?_
  · intro i _
    have hi := Fintype.mem_piFinset.mp hg i
    exact factor_one hR ha (hs _ hi) (hf _ hi _ hy)
  rw [rearrange g (fun p => R*a p)]
  exact le_of_eq (prod_congr rfl fun p _ => (ite_eq_right (h p)).symm)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {α : Type} [Fintype α] {A : Finset (Finset α)} {m : ℕ}
variable {R E : ℝ} {a : α → ℝ} {f : Finset α → ℕ → ℝ} {Y : Finset ℕ}

theorem moment_bound (hR : 1 ≤ R) (ha : ∀ p,0 ≤ a p) (hs : ∀ s∈A,s.Nonempty)
    (hf : ∀ s∈A,∀ y∈Y,|f s y| ≤ ∏ p∈s,a p)
    (he : 0 ≤ E) (hc : Centered Y A m f E) :
    R^m * ∑ y∈Y,(∑ s∈A,f s y)^m ≤
      (A.card:ℝ)^m*(R^m*E)+(Y.card:ℝ)*∏ p,localSum m (R*a p) := by
  simp_rw [sum_pow']
  rw [sum_comm,mul_sum]
  have hh := sum_le_sum (summand hR ha hs hf he hc)
  refine hh.trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have h₀ : (family A m).card=A.card^m := by simp [family]
  rw [h₀,Nat.cast_pow]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (euler (fun p => mul_nonneg (by linarith : 0 ≤ R) (ha p)) _) (Nat.cast_nonneg _))
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {α : Type} [Fintype α] {A : Finset (Finset α)} {m : ℕ}
variable {R E : ℝ} {a : α → ℝ} {f : Finset α → ℕ → ℝ} {Y : Finset ℕ}

lemma evalLocal (m : ℕ) (x : ℝ) : localSum m x + m*x = (1+x)^m := by
  have hu : (univ : Finset (Fin m)).powerset = univ := by ext; simp
  have hc : (univ.filter fun s : Finset (Fin m) => s.card = 1) =
      (univ : Finset (Fin m)).powersetCard 1 := by ext; simp
  have hl : (∑ s : Finset (Fin m), if s.card = 1 then x else 0) = m*x := by
    rw [←sum_filter,hc,sum_const,card_powersetCard]
    simp
  have he := prod_one_add (f:=fun _ : Fin m => x) univ
  rw [hu,prod_const,card_univ,Fintype.card_fin] at he
  unfold localSum
  rw [←hl,←sum_add_distrib,he]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_const]
  by_cases hs : s.card = 1 <;> simp [weight,hs]

lemma exp_tail {x : ℝ} (hx : 0 ≤ x) : exp x ≤ 1+x+x^2*exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [←exp_add,neg_add_cancel,exp_zero] at h
  have h₁ : exp x ≤ 1+x*exp x := by linarith
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ hx]

lemma boundLocal (m : ℕ) {x C : ℝ} (hx : 0 ≤ x) (hc : m*x ≤ C) :
    localSum m x ≤ exp ((m*x)^2*exp C) := by
  have h : (1+x)^m ≤ exp (m*x) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using add_one_le_exp x) _
  have h₂ := exp_tail (show 0 ≤ (m:ℝ)*x by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hc) (sq_nonneg ((m:ℝ)*x))
  linarith only [h,h₂,h₃,evalLocal m x,add_one_le_exp (((m:ℝ)*x)^2*exp C)]

theorem moment_exp {C : ℝ} (hR : 1 ≤ R) (ha : ∀ p,0 ≤ a p) (hs : ∀ s∈A,s.Nonempty)
    (hf : ∀ s∈A,∀ y∈Y,|f s y| ≤ ∏ p∈s,a p)
    (hC : ∀ p,m*(R*a p) ≤ C) (he : 0 ≤ E) (hc : Centered Y A m f E) :
    R^m * ∑ y∈Y,(∑ s∈A,f s y)^m ≤
      (A.card:ℝ)^m*(R^m*E)+(Y.card:ℝ)*exp ((m*R)^2*exp C * ∑ p,(a p)^2) := by
  refine (moment_bound hR ha hs hf he hc).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  rw [mul_sum,Real.exp_sum]
  have hu (p : α) := mul_nonneg (show 0 ≤ R by linarith) (ha p)
  refine prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => weight_pos (hu p) _) ?_
  intro p _
  rw [show (m*R)^2*exp C * (a p)^2 = (m*(R*a p))^2*exp C by ring]
  exact boundLocal m (hu p) (hC p)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {α : Type} [Fintype α] {A : Finset (Finset α)} {m : ℕ}
variable {R E : ℝ} {a : α → ℝ} {f : Finset α → ℕ → ℝ} {Y : Finset ℕ}

lemma grid_sum (F : ℕ → ℝ) (L p N : ℕ) :
    ∑ y∈range (L*p),F (N+y) = ∑ j∈range p,∑ i∈range L,F (N+i+L*j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring_nf

lemma period_bound {F : ℕ → ℝ} {D : ℕ} (hD : 0 < D)
    (hu : ∀ y, |F y| ≤ 1) (hz : ∀ N, ∑ y∈range D,F (N+y) = 0) (N : ℕ) :
    |∑ y∈range N,F y| ≤ D := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < D
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hu i)).trans ?_)
      simpa using (show (n:ℝ) ≤ D by exact_mod_cast hn.le)
    have ht := ih (n-D) (by omega)
    rw [show n=n-D+D by omega,sum_range_add,hz,add_zero]
    exact ht

omit [Fintype α] in
lemma single_cancel {g : Fin m → Finset α} {p : α} (hp : (cols g p).card = 1)
    {L P : ℕ}
    (hu : ∀ i, p∉g i → ∀ y j, f (g i) (y+L*j) = f (g i) y)
    (hz : ∀ i, p∈g i → ∀ y, ∑ j∈range P,f (g i) (y+L*j) = 0)
    (N : ℕ) : ∑ y∈range (L*P),∏ i,f (g i) (N+y) = 0 := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hp
  have he (u : Fin m) : p∈g u ↔ u=i := by
    simpa [cols] using (show u∈cols g p ↔ u∈({i}:Finset (Fin m)) by rw [hi])
  rw [grid_sum (fun y => ∏ i,f (g i) y),sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have ha (j : ℕ) : (∏ u,f (g u) (N+k+L*j)) =
      f (g i) (N+k+L*j) * ∏ u∈univ.erase i,f (g u) (N+k) := by
    rw [←mul_prod_erase _ _ (mem_univ i)]
    exact congrArg _ (prod_congr rfl fun u h =>
      hu _ (mt (he u).mp (mem_erase.mp h).1) _ _)
  simp_rw [ha]
  rw [←sum_mul,hz i ((he i).mpr rfl),zero_mul]

def Block (A : Finset (Finset α)) (m : ℕ) (f : Finset α → ℕ → ℝ) (E : ℝ) :=
  ∀ g∈family A m, ∀ p, (cols g p).card = 1 →
    ∃ L P : ℕ, 0 < L*P ∧ ((L*P:ℕ):ℝ) ≤ E ∧
      (∀ i, p∉g i → ∀ y j, f (g i) (y+L*j) = f (g i) y) ∧
      (∀ i, p∈g i → ∀ y, ∑ j∈range P,f (g i) (y+L*j) = 0)

omit [Fintype α] in
theorem of_block (N : ℕ) (hf : ∀ s∈A,∀ y,|f s y| ≤ 1) (hb : Block A m f E) :
    Centered (range N) A m f E := by
  intro g hg p hp
  obtain ⟨L,P,hD,hE,hu,hz⟩ := hb g hg p hp
  refine le_trans ?_ hE
  refine period_bound (F:=fun y => ∏ i,f (g i) y) hD ?_ (single_cancel hp hu hz) _
  intro y
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf _ (Fintype.mem_piFinset.mp hg i) _)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {α : Type} [Fintype α] {A : Finset (Finset α)} {m : ℕ}
variable {R E : ℝ} {a : α → ℝ} {f : Finset α → ℕ → ℝ} {Y : Finset ℕ}

lemma pay {x : ℝ} (hm : 0 < m) (h : Even m) : 8*|x| ≤ 1+8^m*x^m := by
  have he : 8^m*x^m = (8*|x|)^m := by rw [mul_pow,h.pow_abs]
  rw [he]
  by_cases hx : 8*|x| ≤ 1
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  exact (show 8*|x| ≤ (8*|x|)^m by simpa using pow_le_pow_right₀ (not_le.mp hx).le (show 1 ≤ m from hm)).trans (le_add_of_nonneg_left (by norm_num))

lemma small_mass {B : Finset ℕ} {F : ℕ → ℝ} (hm : 0 < m) (h : Even m) (hb : B ⊆ Y)
    (hc : 8^m*(∑ y∈Y,(F y)^m) ≤ (B.card:ℝ)) :
    4*(∑ y∈B,|F y|) ≤ (B.card:ℝ) := by
  have hh := sum_le_sum (s:=B) (fun i _ => pay (x:=F i) hm h)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum] at hh
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun y => (F y)^m) hb
    (fun i _ _ => h.pow_nonneg _)
  linarith only [hh,hc,mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 8^m by positivity)]

theorem small_moment {B : Finset ℕ} {C : ℝ} (hm : 0 < m) (h : Even m) (hb : B ⊆ Y)
    (hR : 1 ≤ R) (ha : ∀ p,0 ≤ a p) (hs : ∀ s∈A,s.Nonempty)
    (hf : ∀ s∈A,∀ y∈Y,|f s y| ≤ ∏ p∈s,a p)
    (hC : ∀ p,m*(R*a p) ≤ C) (he : 0 ≤ E) (hc : Centered Y A m f E)
    (hpay : 8^m * ((A.card:ℝ)^m*(R^m*E)+(Y.card:ℝ)*exp ((m*R)^2*exp C * ∑ p,(a p)^2))
        ≤ (B.card:ℝ)*R^m) : 4*(∑ y∈B,|∑ s∈A,f s y|) ≤ (B.card:ℝ) := by
  apply small_mass (F:=fun y => ∑ s∈A,f s y) hm h hb
  have hr : 0 < R := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hr m)
  rw [mul_assoc,mul_comm _ (R^m)]
  exact (mul_le_mul_of_nonneg_left (moment_exp hR ha hs hf hC he hc)
    (by positivity)).trans hpay
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {α : Type} [Fintype α] {A : Finset (Finset α)} {m : ℕ}
variable {R E : ℝ} {a : α → ℝ} {f : Finset α → ℕ → ℝ} {Y : Finset ℕ}

def short (α : Type) [Fintype α] (K : ℕ) : Finset (Finset α) :=
  univ.filter fun s => s.Nonempty ∧ s.card ≤ K

def long (α : Type) [Fintype α] (K : ℕ) : Finset (Finset α) :=
  univ.filter fun s => K < s.card

variable {K : ℕ} {U G : ℝ} {B : Finset ℕ}

theorem rankin (hU : 1 ≤ U) (ha : ∀ p, 0 ≤ a p) :
    U^K*(∑ s∈long α K,∏ p∈s,a p) ≤ exp (U*∑ p,a p) := by
  have hu : 0 ≤ U := by linarith
  rw [mul_sum]
  calc
    _ ≤ ∑ s∈long α K,∏ p∈s,U*a p := by
      refine sum_le_sum fun s hs => ?_
      rw [prod_mul_distrib,prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hU (mem_filter.mp hs).2.le)
        (prod_nonneg fun p _ => ha p)
    _ ≤ ∑ s∈(univ:Finset α).powerset,∏ p∈s,U*a p := by
      exact sum_le_sum_of_subset_of_nonneg (by intro s _; simp) fun s _ _ =>
        prod_nonneg fun p _ => mul_nonneg hu (ha p)
    _ ≤ _ := by
      rw [←prod_one_add,mul_sum,Real.exp_sum]
      exact prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (mul_nonneg hu (ha p)))
        (fun p _ => by simpa [add_comm] using add_one_le_exp (U*a p))

theorem long_bound (hU : 1 ≤ U) (ha : ∀ p, 0 ≤ a p) (hG : 0 ≤ G)
    (ht : ∀ s∈long α K, ∑ y∈B,|f s y| ≤ G*∏ p∈s,a p)
    (hs : 4*G*exp (U*∑ p,a p) ≤ (B.card:ℝ)*U^K) :
    4*(∑ y∈B,|∑ s∈long α K,f s y|) ≤ (B.card:ℝ) := by
  have hu : 0 < U := by linarith
  have hf := sum_le_sum (s:=B) (fun y _ => abs_sum_le_sum_abs (fun s => f s y) (long α K))
  rw [sum_comm (f:=fun y s => |f s y|)] at hf
  have ht' := sum_le_sum ht
  rw [←mul_sum] at ht'
  refine (mul_le_mul_of_nonneg_left (hf.trans ht') (show (0:ℝ) ≤ 4 by norm_num)).trans ?_
  apply le_of_mul_le_mul_right _ (pow_pos hu K)
  rw [←mul_assoc,mul_assoc,mul_comm _ (U^K)]
  exact (mul_le_mul_of_nonneg_left (rankin hU ha) (by positivity)).trans hs
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {α : Type} [Fintype α] {A : Finset (Finset α)} {m : ℕ}
variable {R E : ℝ} {a : α → ℝ} {f : Finset α → ℕ → ℝ} {Y : Finset ℕ}

variable {K : ℕ} {B : Finset ℕ}

lemma split_all (f : Finset α → ℕ → ℝ) (K y : ℕ) :
    ∑ s,f s y = f ∅ y + ∑ s∈short α K,f s y + ∑ s∈long α K,f s y := by
  have he (s : Finset α) : (if s = ∅ then f s y else 0) +
      (if s.Nonempty ∧ s.card ≤ K then f s y else 0) +
      (if K < s.card then f s y else 0) = f s y := by
    by_cases h : s = ∅
    · simp [h]
    have h' := nonempty_iff_ne_empty.mpr h
    by_cases hc : s.card ≤ K
    · simp [h,h',hc,not_lt.mpr hc]
    simp [h,h',hc,lt_of_not_ge hc]
  have hs := sum_congr (s₁:=univ) rfl (fun s _ => he s)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,←sum_filter] at hs
  rw [show (univ.filter fun s : Finset α => s=∅) = {∅} by ext; simp,sum_singleton] at hs
  simpa [short,long] using hs.symm

theorem mass {b : α → ℝ} {U G C : ℝ} {N : ℕ}
    (hm : 0 < m) (h : Even m) (hb : B ⊆ range N)
    (hR : 1 ≤ R) (ha : ∀ p,0 ≤ a p)
    (h₀ : ∀ y∈B,f ∅ y = 1)
    (hf : ∀ s∈short α K,∀ y∈range N,|f s y| ≤ ∏ p∈s,a p)
    (hf' : ∀ s∈short α K,∀ y,|f s y| ≤ 1)
    (hC : ∀ p,m*(R*a p) ≤ C) (he : 0 ≤ E) (hc : Block (short α K) m f E)
    (hpay : 8^m * (((short α K).card:ℝ)^m*(R^m*E)+(N:ℝ)*exp ((m*R)^2*exp C * ∑ p,(a p)^2))
        ≤ (B.card:ℝ)*R^m)
    (hU : 1 ≤ U) (hb' : ∀ p,0 ≤ b p) (hG : 0 ≤ G)
    (ht : ∀ s∈long α K, ∑ y∈B,|f s y| ≤ G*∏ p∈s,b p)
    (hs : 4*G*exp (U*∑ p,b p) ≤ (B.card:ℝ)*U^K) :
    (B.card:ℝ) ≤ 2*(∑ y∈B,∑ s,f s y) := by
  have hi := small_moment hm h hb hR ha (fun _ h => (mem_filter.mp h).2.1) hf hC he
    (of_block N hf' hc) (by simpa only [card_range] using hpay)
  have hj := long_bound hU hb' hG ht hs
  have hl := sum_le_sum (s:=B) (fun y hy =>
    (show (1:ℝ) ≤ (∑ s,f s y)+|∑ s∈short α K,f s y|+|∑ s∈long α K,f s y| by
      rw [split_all f K y,h₀ y hy]
      linarith only [neg_le_abs (∑ s∈short α K,f s y),neg_le_abs (∑ s∈long α K,f s y)]))
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib] at hl
  linarith only [hi,hj,hl]
end
end Barycenter.TowerMoment
#print axioms Barycenter.TowerMoment.moment_bound
#print axioms Barycenter.TowerMoment.moment_exp
#print axioms Barycenter.TowerMoment.of_block
#print axioms Barycenter.TowerMoment.small_moment
#print axioms Barycenter.TowerMoment.long_bound
#print axioms Barycenter.TowerMoment.mass
