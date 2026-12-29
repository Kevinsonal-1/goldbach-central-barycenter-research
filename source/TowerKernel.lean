import TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {B : Finset ℕ} {p x y L j K m z : ℕ}

def kernel (p x y : ℕ) : ℝ :=
  (1 - (if (x:ZMod p)+y=2 then (p:ℝ) else 0))/(p-1:ℝ)

lemma kernel_one (hp : p.Prime) (x y : ℕ) : |kernel p x y| ≤ 1 := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 0 < (p:ℝ)-1 := by linarith
  unfold kernel
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul,abs_le]
  split <;> constructor <;> linarith

lemma kernel_period (hl : p ∣ L) (x y j : ℕ) :
    kernel p x (y+L*j) = kernel p x y := by
  unfold kernel
  rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hl,zero_mul,add_zero]

lemma kernel_zero (hp : p.Prime) (hl : ¬ p ∣ L) (x y : ℕ) :
    ∑ j∈range p,kernel p x (y+L*j) = 0 := by
  let : Fact (p.Prime) := ⟨hp⟩
  let u : ZMod p := (2-x-y)/(L:ZMod p)
  have hn : (L:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hl
  have he (j : ℕ) (hj : j∈range p) :
      (x:ZMod p)+((y+L*j:ℕ):ZMod p) = 2 ↔ j = u.val := by
    rw [Nat.cast_add,Nat.cast_mul]
    have ht : (j:ZMod p) = u ↔ j = u.val := by
      constructor
      · intro h
        simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
      · intro h
        rw [h,ZMod.natCast_zmod_val]
    rw [←ht]
    unfold u
    rw [eq_div_iff hn]
    constructor <;> intro h <;> linear_combination h
  have hs : (∑ j∈range p,if (x:ZMod p)+((y+L*j:ℕ):ZMod p)=2 then (p:ℝ) else 0) = p := by
    refine Eq.trans (b:=∑ j∈range p,if j=u.val then (p:ℝ) else 0)
      (sum_congr rfl fun j hj => by simp only [he j hj]) ?_
    simp [u.val_lt]
  unfold kernel
  rw [←sum_div,sum_sub_distrib,hs]
  simp
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {B : Finset ℕ} {p x y L j K m z : ℕ}

def avg (B : Finset ℕ) (s : Finset ↥P) (y : ℕ) : ℝ :=
  (∑ x∈B,∏ q∈s,kernel q.val x y) / B.card

lemma avg_one (hp : ∀ q∈P,q.Prime) (B : Finset ℕ) (s : Finset ↥P) (y : ℕ) :
    |avg B s y| ≤ 1 := by
  by_cases hb : B.Nonempty
  · have hb' : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
    unfold avg
    rw [abs_div,abs_of_pos hb',div_le_iff₀ hb',one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [←mul_one (B.card:ℝ),←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x _ => ?_
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => kernel_one (hp q.val q.property) _ _
  simp [avg,not_nonempty_iff_eq_empty.mp hb]

lemma avg_period {s : Finset ↥P} (hl : ∀ q∈s, q.val ∣ L) (B : Finset ℕ) (y j : ℕ) :
    avg B s (y+L*j) = avg B s y := by
  unfold avg
  congr 1
  exact sum_congr rfl fun x _ => prod_congr rfl fun q hq => kernel_period (hl _ hq) _ _ _

lemma avg_zero {s : Finset ↥P} {u : ↥P} (hp : u.val.Prime) (hu : u∈s)
    (hn : ¬ u.val ∣ L) (hl : ∀ q∈s, q ≠ u → q.val ∣ L) (B : Finset ℕ) (y : ℕ) :
    ∑ j∈range u.val,avg B s (y+L*j) = 0 := by
  unfold avg
  rw [←sum_div,sum_comm]
  suffices (∑ x∈B,∑ j∈range u.val,∏ q∈s,kernel q.val x (y+L*j)) = 0 by
    rw [this,zero_div]
  refine sum_eq_zero fun x _ => ?_
  have he (j : ℕ) : (∏ q∈s,kernel q.val x (y+L*j)) =
      kernel u.val x (y+L*j) * (∏ q∈s.erase u,kernel q.val x y) := by
    rw [←mul_prod_erase _ _ hu]
    exact congrArg _ (prod_congr rfl fun q hq =>
      kernel_period (hl _ (mem_erase.mp hq).2 (mem_erase.mp hq).1) _ _ _)
  simp_rw [he]
  rw [←sum_mul,kernel_zero hp hn,zero_mul]
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {B : Finset ℕ} {p x y L j K m z : ℕ}

theorem avg_block (B : Finset ℕ) (hp : ∀ q∈P,q.Prime) (hz : ∀ q∈P,q ≤ z)
    (hz' : 1 ≤ z) (K m : ℕ) :
    Block (short ↥P K) m (avg B) ((z:ℝ)^(m*K)) := by
  intro g hg u hs
  let S := univ.biUnion g
  have hu : u∈S := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (cols g u).card by omega)
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [cols] using hi⟩
  let L := ∏ q∈S.erase u,q.val
  have hd : L*u.val = ∏ q∈S,q.val := prod_erase_mul _ _ hu
  have h₁ : 0 < L*u.val := by
    rw [hd]
    exact prod_pos fun q _ => (hp _ q.property).pos
  have hn : ¬u.val ∣ L := by
    intro h
    obtain ⟨q,hq,hh⟩ := ((hp _ u.property).prime.dvd_finsetProd_iff (fun v : ↥P => v.val)).mp h
    exact (mem_erase.mp hq).1 (Subtype.ext
      (((Nat.prime_dvd_prime_iff_eq (hp _ u.property) (hp _ q.property)).mp hh).symm))
  have hi (i : Fin m) (q : ↥P) (hq : q∈g i) (he : q ≠ u) : q.val ∣ L :=
    dvd_prod_of_mem (fun v : ↥P => v.val) (mem_erase.mpr
      ⟨he,mem_biUnion.mpr ⟨i,mem_univ _,hq⟩⟩)
  refine ⟨L,u.val,h₁,?_,?_,fun i h => avg_zero (hp _ u.property) h hn (hi i) B⟩
  · have h₂ : S.card ≤ m*K := by
      refine card_biUnion_le.trans ((sum_le_sum (fun i _ =>
        (mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2.2)).trans ?_)
      simp
    have hh : L*u.val ≤ z^(m*K) := by
      rw [hd]
      refine le_trans (b:=∏ _q∈S,z) (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun q _ => hz _ q.property)) ?_
      rw [prod_const]
      exact Nat.pow_le_pow_right hz' h₂
    exact_mod_cast hh
  intro i h y j
  exact avg_period (fun q hq => hi _ _ hq (by rintro rfl; contradiction)) B y j
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {B : Finset ℕ} {p x y L j K m z : ℕ}

def hit (p x y : ℕ) : ℝ := if (x:ZMod p)+y=2 then 1 else 0

lemma kernel_abs (hp : p.Prime) (x y : ℕ) :
    |kernel p x y| ≤ hit p x y + 2/(p:ℝ) := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 0 < (p:ℝ)-1 := by linarith
  have h₁ : 0 < (p:ℝ) := by linarith
  unfold kernel hit
  rw [abs_div,abs_of_pos h]
  split
  · rw [abs_of_nonpos (by linarith : (1:ℝ)-p ≤ 0),neg_sub,div_self h.ne']
    exact le_add_of_nonneg_right (by positivity)
  rw [sub_zero,abs_one,zero_add,div_le_div_iff₀ h h₁]
  linarith

def joint {β : Type} (U : Finset β) (X Y : β → ℕ) (t : Finset ↥P) :=
  U.filter fun u => ∀ q∈t,(X u:ZMod q.val)+Y u=2

theorem boundProd {β : Type} (U : Finset β) (X Y : β → ℕ) (s : Finset ↥P)
    (hp : ∀ q∈P,q.Prime) {W : ℝ}
    (ht : ∀ t ⊆ s, ((joint U X Y t).card:ℝ) ≤ W*∏ q∈t, 1/(q.val:ℝ)) :
    (∑ u∈U,|∏ q∈s,kernel q.val (X u) (Y u)|) ≤ W*∏ q∈s, 3/(q.val:ℝ) := by
  have h (u : β) : |∏ q∈s,kernel q.val (X u) (Y u)| ≤
      ∑ t∈s.powerset,(∏ q∈t,hit q.val (X u) (Y u)) * ∏ q∈s \ t, 2/(q.val:ℝ) := by
    rw [abs_prod,←prod_add]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun q _ => kernel_abs (hp _ q.property) _ _
  have hs := sum_le_sum (s:=U) (fun u _ => h u)
  rw [sum_comm (f:=fun u t => (∏ q∈t,hit q.val (X u) (Y u)) * ∏ q∈s \ t, 2/(q.val:ℝ))] at hs
  refine hs.trans ?_
  have he (q : ↥P) : 3/(q.val:ℝ) = 1/(q.val:ℝ)+2/(q.val:ℝ) := by ring
  simp_rw [he]
  rw [prod_add,mul_sum]
  refine sum_le_sum fun t ht' => ?_
  have hh : (∑ u∈U,∏ q∈t,hit q.val (X u) (Y u)) = (joint U X Y t).card := by
    simp only [hit,prod_boole]
    rw [←mul_one ((joint U X Y t).card:ℝ),←nsmul_eq_mul,←sum_const]
    unfold joint
    rw [sum_filter]
    exact sum_congr rfl fun u _ => by split_ifs <;> rfl
  rw [←sum_mul,hh,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht _ (mem_powerset.mp ht'))
    (prod_nonneg fun _ _ => by positivity)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {B : Finset ℕ} {p x y L j K m z : ℕ}

variable {N : ℕ}

def modulus (s : Finset ↥P) := ∏ q∈s,q.val

lemma mod_pos (hp : ∀ q∈P,q.Prime) (s : Finset ↥P) : 0 < modulus s :=
  prod_pos fun q _ => (hp _ q.property).pos

lemma mod_inv (s : Finset ↥P) : (∏ q∈s,1/(q.val:ℝ)) = 1/(modulus s:ℝ) := by
  rw [prod_div_distrib,prod_const_one,modulus,Nat.cast_prod]

lemma mod_dvd (hp : ∀ q∈P,q.Prime) (s : Finset ↥P) (h : 2 < x+y)
    (he : ∀ q∈s, (x:ZMod q.val)+y=2) : modulus s ∣ x+y-2 := by
  have hs : s.image Subtype.val ⊆ (x+y-2).primeFactors := by
    intro p hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    refine Nat.mem_primeFactors.mpr ⟨hp _ q.property,?_,by omega⟩
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub h.le,Nat.cast_add,he q hq,Nat.cast_ofNat,sub_self]
  have hh := dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd _)
  rw [prod_image Subtype.val_injective.injOn] at hh
  exact hh

theorem joint_bound (hp : ∀ q∈P,q.Prime) (s : Finset ↥P)
    (hb : ∀ v∈B, 2 ≤ v ∧ v < N) (hx : x∈B) :
    ((joint B (fun _ => x) id s).card:ℝ) ≤ 2*N*∏ q∈s,1/(q.val:ℝ) := by
  let d := modulus s
  let F := fun y => (x+y-2)/d
  have hd : 0 < d := mod_pos hp s
  have he (y : ℕ) (hy : y ∈ joint B (fun _ => x) id s) : d*(F y) = x+y-2 := by
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
    exact Nat.mul_div_cancel' (mod_dvd hp s (by have := hb x hx; have := hb y hy₁; omega) hy₂)
  have ht := hb x hx
  have hh : (joint B (fun _ => x) id s).card ≤ (Icc 1 (2*N/d)).card := by
    apply card_le_card_of_injOn F
    · intro y hy
      have hy' := hb _ (mem_filter.mp hy).1
      have hi := he y hy
      exact mem_Icc.mpr ⟨by
        by_contra! h
        rw [show F y = 0 by omega,mul_zero] at hi
        omega, (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm,hi]; omega)⟩
    intro y hy v hv hyv
    have h₁ := he y hy
    rw [hyv,he v hv] at h₁
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hh' : (joint B (fun _ => x) id s).card * d ≤ 2*N :=
    (Nat.le_div_iff_mul_le hd).mp hh
  rw [mod_inv,←mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < modulus s)]
  exact_mod_cast hh'
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {B : Finset ℕ} {p x y L j K m z : ℕ}

variable {N : ℕ} {W : ℝ}

def Distribution (B : Finset ℕ) (P : Finset ℕ) (K : ℕ) (W : ℝ) :=
  ∀ t : Finset ↥P, t.card ≤ K → ∀ y, ((joint B id (fun _ => y) t).card:ℝ)
    ≤ W*B.card*∏ q∈t,1/(q.val:ℝ)

lemma small_avg (hp : ∀ q∈P,q.Prime) (hB : B.Nonempty) (hd : Distribution B P K W)
    (hw : 1 ≤ W) (s : Finset ↥P) (hs : s∈short ↥P K) (y : ℕ) :
    |avg B s y| ≤ ∏ q∈s,W*(3/(q.val:ℝ)) := by
  have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  obtain ⟨hs₁,hs₂⟩ := (mem_filter.mp hs).2
  unfold avg
  rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,prod_mul_distrib,prod_const]
  have hh := boundProd B id (fun _ => y) s hp (W:=W*B.card)
    (fun t ht => hd t ((card_le_card ht).trans hs₂) y)
  refine (abs_sum_le_sum_abs _ _).trans (hh.trans ?_)
  rw [mul_right_comm W]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ hw (show 1 ≤ s.card from card_pos.mpr hs₁))
    (prod_nonneg fun _ _ => by positivity)) hb.le

lemma long_avg (hp : ∀ q∈P,q.Prime) (hB : B.Nonempty)
    (hb : ∀ v∈B,2 ≤ v ∧ v < N) (s : Finset ↥P) :
    ∑ y∈B,|avg B s y| ≤ 2*N*∏ q∈s,3/(q.val:ℝ) := by
  have hb' : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  unfold avg
  simp_rw [abs_div,abs_of_pos hb']
  rw [←sum_div,div_le_iff₀ hb']
  have hh := sum_le_sum (s:=B) (fun y _ =>
    abs_sum_le_sum_abs (fun x => ∏ q∈s,kernel q.val x y) B)
  refine hh.trans ?_
  rw [sum_comm,mul_comm _ (B.card:ℝ),←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun x hx => boundProd B (fun _ => x) id s hp
    (fun t _ => joint_bound hp t hb hx)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {B : Finset ℕ} {p x y L j K m z : ℕ}

def clean (P : Finset ℕ) (v : ℕ × ℕ) :=
  ∀ q : ↥P, (v.1:ZMod q.val)+v.2 ≠ 2

def goodPairs (B P : Finset ℕ) := (B ×ˢ B).filter (clean P)

def factorV (P : Finset ℕ) : ℝ := ∏ q : ↥P, ((q.val:ℝ)-1)/q.val

lemma factorV_pos (hp : ∀ q∈P,q.Prime) : 0 < factorV P := by
  refine prod_pos fun q _ => ?_
  have hh : (1:ℝ) < q.val := by exact_mod_cast (hp _ q.property).one_lt
  exact div_pos (by linarith) (by linarith)

lemma norm_kernel (hp : p.Prime) (x y : ℕ) :
    ((p:ℝ)-1)/p*(1+kernel p x y) =
      (if (x:ZMod p)+y ≠ 2 then (1:ℝ) else 0) := by
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₁ : 0 < (p:ℝ) := by linarith
  have h₂ : 0 < (p:ℝ)-1 := by linarith
  unfold kernel
  split_ifs <;> first | contradiction | field_simp; ring

lemma norm_weight (hp : ∀ q∈P,q.Prime) (x y : ℕ) :
    factorV P * (∑ s : Finset ↥P,∏ q∈s,kernel q.val x y) =
      (if clean P (x,y) then (1:ℝ) else 0) := by
  have h := prod_one_add (f:=fun q : ↥P => kernel q.val x y) univ
  rw [show (univ : Finset ↥P).powerset=univ by ext s; exact mem_powerset.trans (iff_of_true (subset_univ s) (mem_univ _))] at h
  rw [←h,factorV,←prod_mul_distrib]
  simp_rw [fun q : ↥P => norm_kernel (hp _ q.property) x y]
  rw [Fintype.prod_boole]
  unfold clean
  split_ifs <;> rfl

theorem recover (hp : ∀ q∈P,q.Prime) (hB : B.Nonempty) :
    factorV P * B.card * (∑ y∈B,∑ s : Finset ↥P,avg B s y) = (goodPairs B P).card := by
  have hh : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  rw [goodPairs,←mul_one ((filter _ _).card:ℝ),←nsmul_eq_mul,←sum_const,sum_filter,sum_product]
  rw [sum_comm (f:=fun x y => if clean P (x,y) then (1:ℝ) else 0),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold avg
  rw [←sum_div,mul_assoc,mul_div_cancel₀ _ hh.ne',sum_comm,mul_sum]
  exact sum_congr rfl fun x _ => norm_weight hp x y
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P : Finset ℕ} {B : Finset ℕ} {p x y L j K m z : ℕ}

variable {R W C U : ℝ} {N : ℕ}

structure Budget (P : Finset ℕ) (M N z K m : ℕ) (R W C U : ℝ) : Prop where
  hm : 0 < m
  even_m : Even m
  hR : 1 ≤ R
  hW : 1 ≤ W
  hU : 1 ≤ U
  hC : ∀ q : ↥P, m*(R*(W*(3/(q.val:ℝ)))) ≤ C
  short_cost : 8^m * (((short ↥P K).card:ℝ)^m*(R^m*(z:ℝ)^(m*K)) +
      N*exp ((m*R)^2*exp C * ∑ q : ↥P,(W*(3/(q.val:ℝ)))^2)) ≤ M*R^m
  long_cost : 4*(2*N:ℝ)*exp (U*∑ q : ↥P,3/(q.val:ℝ)) ≤ M*U^K

theorem count_pairs (hp : ∀ q∈P,q.Prime) (hz : ∀ q∈P,q ≤ z) (hz' : 1 ≤ z)
    (hB : B.Nonempty) (hb : ∀ v∈B,2 ≤ v ∧ v < N) (hd : Distribution B P K W)
    (hw : Budget P B.card N z K m R W C U) :
    factorV P * (B.card:ℝ)^2 ≤ 2*(goodPairs B P).card := by
  have hW : 0 ≤ W := zero_le_one.trans hw.hW
  have h₀ (y : ℕ) (_hy : y∈B) : avg (P:=P) B ∅ y = 1 := by
    have hc : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
    simp [avg,div_self hc.ne']
  have hh := mass (B:=B) (N:=N) (a:=fun q : ↥P => W*(3/(q.val:ℝ)))
    (b:=fun q : ↥P => 3/(q.val:ℝ)) hw.hm hw.even_m
    (fun x hx => mem_range.mpr (hb x hx).2) hw.hR (fun _ => by positivity)
    h₀ (fun s hs y _ => small_avg hp hB hd hw.hW s hs y)
    (fun s _ y => avg_one hp _ s y) hw.hC (by positivity)
    (avg_block B hp hz hz' K m) hw.short_cost hw.hU (fun _ => by positivity)
    (by positivity) (fun s _ => long_avg hp hB hb s) hw.long_cost
  have hf := factorV_pos hp
  rw [←recover hp hB]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ factorV P * B.card by positivity)]
end
end Barycenter.TowerMoment
#print axioms Barycenter.TowerMoment.kernel_zero
#print axioms Barycenter.TowerMoment.avg_block
#print axioms Barycenter.TowerMoment.boundProd
#print axioms Barycenter.TowerMoment.joint_bound
#print axioms Barycenter.TowerMoment.small_avg
#print axioms Barycenter.TowerMoment.long_avg
#print axioms Barycenter.TowerMoment.recover
#print axioms Barycenter.TowerMoment.count_pairs
