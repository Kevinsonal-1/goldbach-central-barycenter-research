import TowerSieve
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P Q B : Finset ℕ} {L D R N K m z T : ℕ} {W : ℝ}

def Shape (B Q : Finset ℕ) (m : ℕ) :=
  ∀ p∈Q,∃ F : Finset (ZMod p),F.card=m ∧ ∀ x∈B,(x:ZMod p)∉F

lemma shift_shape {A : Finset ℕ} {u : ℕ} (hp : ∀ p∈Q,p.Prime)
    (hs : Shape B Q m) (hl : ∀ p∈Q,¬p ∣ L) (ha : ∀ i∈A,u+L*i∈B) : Shape A Q m := by
  intro p h
  let : Fact (p.Prime) := ⟨hp p h⟩
  obtain ⟨F,he,hF⟩ := hs p h
  have hn : (L:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hl p h)
  let G := fun v : ZMod p => (v-u)/L
  have hi : Function.Injective G := by
    intro a b hab
    exact sub_left_inj.mp ((div_left_inj₀ hn).mp hab)
  refine ⟨F.image G,(card_image_of_injective F hi).trans he,?_⟩
  intro i hh hv
  obtain ⟨v,hv',hi'⟩ := mem_image.mp hv
  apply hF _ (ha i hh)
  have h₁ : v-u=(i:ZMod p)*L := (div_eq_iff hn).mp hi'
  rw [Nat.cast_add,Nat.cast_mul,show (u:ZMod p) + (L:ZMod p)*i = v by linear_combination -h₁]
  exact hv'

lemma divide_set {A : Finset ℕ} (hs : ∀ x∈A,x < N)
    (hd : ∀ x∈A,∀ y∈A, L ∣ x-y) (ha : A.Nonempty) :
    ∃ u : ℕ, ∃ S ⊆ range (N/L+1), S.card=A.card ∧ ∀ i∈S,u+L*i∈A := by
  let u := A.min' ha
  let F := fun x => (x-u)/L
  have hu := min'_mem A ha
  have he (x : ℕ) (h : x∈A) : u+L*F x = x := by
    have hh : u ≤ x := min'_le A x h
    unfold F
    rw [Nat.mul_div_cancel' (hd _ h _ hu)]
    omega
  refine ⟨u,A.image F,?_,card_image_iff.mpr ?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((Nat.sub_le x u).trans (hs _ hx).le)))
  · intro x hx y hy hxy
    rw [←he _ hx,hxy,he _ hy]
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  rwa [he _ hx]
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P Q B : Finset ℕ} {L D R N K m z T : ℕ} {W : ℝ}

def sieveGain (Q : Finset ℕ) (m : ℕ) := ∏ p∈Q,(1+ratio m p)
def sieveLog (Q : Finset ℕ) (m : ℕ) := ∑ p∈Q,(m/(p:ℝ))*log p

lemma frac_ratio (hp : 0 < N) (hm : 2*m ≤ N) :
    ratio m N/(1+ratio m N) = (m:ℝ)/N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hp
  have h : (m:ℝ) < N := by exact_mod_cast (show m < N by omega)
  have hd := sub_pos.mpr h
  unfold ratio
  have hh : 0 < 1+(m:ℝ)/(N-m:ℝ) := by positivity
  field_simp
  ring

theorem plain_upper (hp : ∀ p∈Q,p.Prime) (hm : ∀ p∈Q,2*m ≤ p)
    (hr : 1 < R) (hc : 2*sieveLog Q m ≤ log R)
    {A : Finset ℕ} (ha : A ⊆ range N) (hs : Shape A Q m) :
    (A.card:ℝ)*sieveGain Q m ≤ 2*N+4*(R:ℝ)^4 := by
  have he (q : ↥Q) := hs q.val q.property
  choose F hF hw using he
  have hf (q : ↥Q) : gainAt F q = ratio m q.val := by rw [gainAt,hF]
  have ht (q : ↥Q) : gainAt F q/(1+gainAt F q) = (m:ℝ)/q.val := by
    rw [hf]
    exact frac_ratio (hp _ q.property).pos (hm _ q.property)
  have hh : 2*(∑ q : ↥Q,(gainAt F q/(1+gainAt F q))*log q.val) ≤ log R := by
    simp_rw [ht]
    change 2*(∑ q∈Q.attach,(m/(q.val:ℝ))*log q.val) ≤ log R
    rw [sum_attach Q (fun p => (m/(p:ℝ))*log p)]
    exact hc
  have hu := filtered_upper hp (B:=F) (fun q => by rw [hF]; exact hm _ q.property)
    hr hh ha (fun i hi q => hw q i hi)
  simp_rw [hf] at hu
  rw [sieveGain,←prod_attach Q (fun p => 1+ratio m p)]
  exact hu

theorem on_progression (hp : ∀ p∈Q,p.Prime) (hm : ∀ p∈Q,2*m ≤ p)
    (hr : 1 < R) (hc : 2*sieveLog Q m ≤ log R)
    (hb : ∀ x∈B,x < N) (hs : Shape B Q m) (hl : ∀ p∈Q,¬p ∣ L)
    {A : Finset ℕ} (ha : A ⊆ B) (hd : ∀ x∈A,∀ y∈A, L ∣ x-y) :
    (A.card:ℝ)*sieveGain Q m ≤ 2*((N/L+1:ℕ):ℝ)+4*(R:ℝ)^4 := by
  by_cases hh : A.Nonempty
  · obtain ⟨u,S,hu,he,hS⟩ := divide_set (L:=L) (fun x hx => hb x (ha hx)) hd hh
    rw [←he]
    exact plain_upper hp hm hr hc hu (shift_shape hp hs hl (fun i hi => ha (hS i hi)))
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,zero_mul]
  positivity
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P Q B : Finset ℕ} {L D R N K m z T : ℕ} {W : ℝ}

lemma ratio_nn {p : ℕ} (h : 2*m ≤ p) : 0 ≤ ratio m p := by
  have hi : (m:ℝ) ≤ p := by exact_mod_cast (show m ≤ p by omega)
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hi)

lemma ratio_bound {p : ℕ} (h : 2*m ≤ p) (ht : T ≤ p) (ht' : 0 < T) :
    1+ratio m p ≤ exp (2*(m:ℝ)/T) := by
  have h₁ : (2:ℝ)*m ≤ p := by exact_mod_cast h
  have h₂ : (T:ℝ) ≤ p := by exact_mod_cast ht
  have h₃ : (0:ℝ) < T := by exact_mod_cast ht'
  have h₄ : 0 < (p:ℝ)-m := by linarith
  have he : ratio m p ≤ 2*(m:ℝ)/T := by
    rw [ratio,div_le_div_iff₀ h₄ h₃]
    have h₅ : (T:ℝ) ≤ 2*(p-m:ℝ) := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg m)]
  linarith only [he,add_one_le_exp (2*(m:ℝ)/T)]

lemma normalized (hm : ∀ p∈Q,2*m ≤ p) : 1 ≤ sieveGain Q m := by
  exact one_le_prod₀ (fun p h => le_add_of_nonneg_right (ratio_nn (hm _ h)))

lemma removed {S : Finset ℕ} (hm : ∀ p∈Q,2*m ≤ p) (ht : ∀ p∈S,T ≤ p)
    (ht' : 0 < T) (hk : S.card ≤ K) :
    sieveGain Q m ≤ sieveGain (Q \ S) m * exp ((K:ℝ)*(2*(m:ℝ)/T)) := by
  have he : sieveGain Q m = sieveGain (Q \ S) m * sieveGain (Q ∩ S) m := by
    unfold sieveGain
    rw [←prod_union (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2)]
    congr 1
    ext p
    simp
  rw [he]
  have hh : 0 ≤ sieveGain (Q \ S) m := zero_le_one.trans (normalized (fun q h => hm q (mem_sdiff.mp h).1))
  refine mul_le_mul_of_nonneg_left ?_ hh
  have hp : (Q ∩ S).card ≤ K := (card_le_card inter_subset_right).trans hk
  refine le_trans (b:=∏ _p∈Q ∩ S,exp (2*(m:ℝ)/T)) ?_ ?_
  · refine prod_le_prod₀ (fun p h => add_nonneg zero_le_one (ratio_nn (hm _ (mem_inter.mp h).1))) ?_
    exact fun p h => ratio_bound (hm _ (mem_inter.mp h).1) (ht _ (mem_inter.mp h).2) ht'
  rw [prod_const,←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity))
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P Q B : Finset ℕ} {L D R N K m z T : ℕ} {W : ℝ}

lemma joint_step (hp : ∀ p∈P,p.Prime) (hd : ∀ p∈P,¬p ∣ D)
    (hb : ∀ x∈B,3 ≤ x ∧ D ∣ x+1) (s : Finset ↥P) (u : ℕ)
    {x y : ℕ} (hx : x∈joint B id (fun _ => u) s) (hy : y∈joint B id (fun _ => u) s) :
    D*modulus s ∣ x-y := by
  have hc : D.Coprime (modulus s) := Nat.coprime_prod_right_iff.mpr fun q _ =>
    ((hp _ q.property).coprime_iff_not_dvd.mpr (hd _ q.property)).symm
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  obtain ⟨hx₃,hx₄⟩ := hb _ hx₁
  obtain ⟨hy₃,hy₄⟩ := hb _ hy₁
  apply hc.mul_dvd_of_dvd_of_dvd
  · simpa using Nat.dvd_sub hx₄ hy₄
  have h₁ := mod_dvd hp s (x:=x) (y:=u) (by omega) hx₂
  have h₂ := mod_dvd hp s (x:=y) (y:=u) (by omega) hy₂
  rw [show x-y=(x+u-2)-(y+u-2) by omega]
  exact Nat.dvd_sub h₁ h₂

lemma avoiding (hp : ∀ p∈Q,p.Prime) (hd : ∀ p∈Q,¬p ∣ D)
    (hP : ∀ p∈P,p.Prime) (s : Finset ↥P)
    (q : ℕ) (hq : q∈Q \ s.image Subtype.val) : ¬q ∣ D*modulus s := by
  obtain ⟨hq₁,hq₂⟩ := mem_sdiff.mp hq
  intro he
  have hh := ((hp _ hq₁).dvd_mul.mp he).resolve_left (hd _ hq₁)
  obtain ⟨r,hr,hdv⟩ := ((hp _ hq₁).prime.dvd_finsetProd_iff (fun v : ↥P => v.val)).mp hh
  exact hq₂ (mem_image.mpr ⟨r,hr,((Nat.prime_dvd_prime_iff_eq (hp _ hq₁) (hP _ r.property)).mp hdv).symm⟩)

lemma expense_small {d M : ℕ} (hm : d ≤ M) :
    (2*((N/(D*d)+1:ℕ):ℝ)+4*(R:ℝ)^4)*d ≤
    2*((N/D:ℕ):ℝ)+(2+4*(R:ℝ)^4)*M := by
  have hh : (N/(D*d))*d ≤ N/D := by
    rw [←Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have ht := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [Nat.cast_mul] at ht
  have hc := mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr hm)
    (show (0:ℝ) ≤ 2+4*(R:ℝ)^4 by positivity)
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hc,ht]
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P Q B : Finset ℕ} {L D R N K m z T : ℕ} {W : ℝ}

theorem distribution (hp : ∀ p∈P,p.Prime) (hd : ∀ p∈P,¬p ∣ D)
    (hpQ : ∀ p∈Q,p.Prime) (hdQ : ∀ p∈Q,¬p ∣ D)
    (hm : ∀ p∈Q,2*m ≤ p) (hr : 1 < R) (hc : 2*sieveLog Q m ≤ log R)
    (ht : ∀ p∈P,T ≤ p) (ht' : 0 < T) (hz : ∀ p∈P,p ≤ z) (hz' : 1 ≤ z)
    (hb : ∀ x∈B,3 ≤ x ∧ D ∣ x+1) (hN : ∀ x∈B,x < N) (hs : Shape B Q m)
    (hbudget : (2*((N/D:ℕ):ℝ)+(2+4*(R:ℝ)^4)*((z^K:ℕ):ℝ))*exp ((K:ℝ)*(2*(m:ℝ)/T))
      ≤ W*B.card*sieveGain Q m) : Distribution B P K W := by
  intro s hk u
  let S := s.image Subtype.val
  let Q' := Q \ S
  let A := joint B id (fun _ => u) s
  have hs' : A ⊆ B := filter_subset _ _
  have hsub : Q' ⊆ Q := sdiff_subset
  have hl : 2*sieveLog Q' m ≤ log R := by
    refine le_trans ?_ hc
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => mul_nonneg (by positivity) (log_natCast_nonneg p))) (by norm_num)
  have hshape : Shape B Q' m := fun p hh => hs p (hsub hh)
  have hdiv : ∀ x∈A,∀ y∈A,D*modulus s ∣ x-y := fun _ hx _ hy =>
    joint_step hp hd hb s u hx hy
  have hu := on_progression (fun p hh => hpQ p (hsub hh)) (fun p hh => hm p (hsub hh))
    hr hl hN hshape (avoiding hpQ hdQ hp s) hs' hdiv
  have hstep : modulus s ≤ z^K := by
    refine le_trans (b:=∏ _q∈s,z) (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun q _ => hz _ q.property)) ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right hz' hk
  have hsize := (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (modulus s))).trans
    (expense_small hstep)
  have htS (p : ℕ) (hh : p∈S) : T ≤ p := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hh
    exact ht _ q.property
  have he := removed hm htS ht' (card_image_le.trans hk)
  have hh : 0 < sieveGain Q m := lt_of_lt_of_le one_pos (normalized hm)
  have hv : (0:ℝ) < modulus s := by exact_mod_cast mod_pos hp s
  rw [mod_inv,←mul_div_assoc,mul_one,le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ hh
  calc
    _ ≤ (A.card:ℝ)*modulus s*(sieveGain Q' m * exp ((K:ℝ)*(2*(m:ℝ)/T))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (A.card:ℝ)*sieveGain Q' m*modulus s*exp ((K:ℝ)*(2*(m:ℝ)/T)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsize (exp_pos _).le).trans hbudget
end
end Barycenter.TowerMoment
#print axioms Barycenter.TowerMoment.shift_shape
#print axioms Barycenter.TowerMoment.plain_upper
#print axioms Barycenter.TowerMoment.on_progression
#print axioms Barycenter.TowerMoment.removed
#print axioms Barycenter.TowerMoment.joint_step
#print axioms Barycenter.TowerMoment.distribution
