import TowerKernel
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P : Finset ℕ} {R N : ℕ}

def Local (P : Finset ℕ) (w : ↥P → ℕ → ℝ) (a : ↥P → ℝ) :=
  (∀ q : ↥P,∀ L : ℕ, q.val ∣ L → ∀ x j,w q (x+L*j)=w q x) ∧
  (∀ q : ↥P,∀ L : ℕ, ¬ q.val ∣ L → ∀ x,
    ∑ j∈range q.val,w q (x+L*j) = q.val*a q)

lemma no_factor (hp : ∀ p∈P,p.Prime) {s : Finset ↥P} {q : ↥P} (h : q∉s) :
    ¬ q.val ∣ modulus s := by
  intro hd
  obtain ⟨r,hr,h₁⟩ := ((hp _ q.property).prime.dvd_finsetProd_iff (fun v : ↥P => v.val)).mp hd
  have he : q = r := Subtype.ext ((Nat.prime_dvd_prime_iff_eq
    (hp _ q.property) (hp _ r.property)).mp h₁)
  exact h (he.symm ▸ hr)

theorem complete {w : ↥P → ℕ → ℝ} {a : ↥P → ℝ} (hp : ∀ p∈P,p.Prime)
    (hl : Local P w a) (s : Finset ↥P) (x : ℕ) :
    ∑ i∈range (modulus s),∏ q∈s,w q (x+i) = (modulus s:ℝ)*∏ q∈s,a q := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q s h ih =>
    have he : modulus (insert q s) = modulus s*q.val := by
      unfold modulus
      rw [prod_insert h,mul_comm]
    rw [he,grid_sum (fun y => ∏ u∈insert q s,w u y),sum_comm]
    have hj (i j : ℕ) : (∏ u∈insert q s,w u (x+i+modulus s*j)) =
        w q (x+i+modulus s*j) * ∏ u∈s,w u (x+i) := by
      rw [prod_insert h]
      exact congrArg _ (prod_congr rfl fun u hu =>
        hl.1 u (modulus s) (dvd_prod_of_mem (fun v : ↥P => v.val) hu) _ _)
    simp_rw [hj,←sum_mul,hl.2 q _ (no_factor hp h)]
    rw [←mul_sum,ih,prod_insert h,Nat.cast_mul]
    ring

lemma discrepancy {F : ℕ → ℝ} {D : ℕ} {a : ℝ} (hD : 0 < D)
    (hf : ∀ i,|F i| ≤ 1) (ha : |a| ≤ 1)
    (he : ∀ x, ∑ i∈range D,F (x+i) = D*a) (N : ℕ) :
    ∑ i∈range N,F i ≤ N*a+2*D := by
  have hu (i : ℕ) : |(F i-a)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
    exact (abs_sub _ _).trans (by linarith only [hf i,ha])
  have hz (x : ℕ) : ∑ i∈range D,(F (x+i)-a)/2 = 0 := by
    rw [←sum_div,sum_sub_distrib,he,sum_const,nsmul_eq_mul,card_range,sub_self,zero_div]
  have hh := (le_abs_self _).trans (period_bound (F:=fun i => (F i-a)/2) hD hu hz N)
  rw [←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at hh
  linarith
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P : Finset ℕ} {R N : ℕ}

structure Flat (P : Finset ℕ) (w : ↥P → ℕ → ℝ) (a : ↥P → ℝ) : Prop where
  zero : Local P w (fun _ => 0)
  square : Local P (fun q i => (w q i)^2) a
  small : ∀ q i, |w q i| ≤ 1
  pos : ∀ q, 0 ≤ a q
  one : ∀ q, a q ≤ 1

variable {w : ↥P → ℕ → ℝ} {a : ↥P → ℝ}

def coeff (a : ↥P → ℝ) (s : Finset ↥P) := ∏ q∈s,a q
def basis (w : ↥P → ℕ → ℝ) (s : Finset ↥P) (x : ℕ) := ∏ q∈s,w q x

lemma two_local (hf : Flat P w a) (s t : Finset ↥P) :
    Local P (fun q i => if q∈s∩t then (w q i)^2 else w q i)
      (fun q => if q∈s∩t then a q else 0) := by
  constructor
  · intro q L hl x j
    simp only [hf.zero.1 _ _ hl]
  intro q L hl x
  by_cases h : q∈s∩t
  · simp only [h,ite_true]
    exact hf.square.2 q _ hl x
  simp only [h,ite_false]
  exact hf.zero.2 q _ hl x

lemma two_basis (w : ↥P → ℕ → ℝ) (s t : Finset ↥P) (x : ℕ) :
    basis w s x * basis w t x =
      ∏ q∈s∪t,if q∈s∩t then (w q x)^2 else w q x := by
  unfold basis
  rw [←prod_union_inter]
  have he : (s∪t).filter (fun q => q∈s∩t) = s∩t := by ext; simp; tauto
  conv_lhs =>
    rhs
    rw [←he,prod_filter]
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun q _ => by split <;> simp [sq]

lemma two_mean (a : ↥P → ℝ) (s t : Finset ↥P) :
    (∏ q∈s∪t,if q∈s∩t then a q else 0) = if s=t then coeff a s else 0 := by
  by_cases h : s=t
  · subst t
    simp only [union_idempotent,inter_self,ite_true,coeff]
    exact prod_congr rfl fun q hq => by simp [hq]
  rw [ite_eq_right h]
  have he : ¬ s∪t ⊆ s∩t := by
    intro he'
    apply h
    ext q
    exact ⟨fun hq => (mem_inter.mp (he' (mem_union_left _ hq))).2,
      fun hq => (mem_inter.mp (he' (mem_union_right _ hq))).1⟩
  obtain ⟨q,hq,hq'⟩ := not_subset.mp he
  exact prod_eq_zero hq (ite_eq_right hq')
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P : Finset ℕ} {R N : ℕ}

variable {w : ↥P → ℕ → ℝ} {a : ↥P → ℝ}

theorem orthogonal (hp : ∀ p∈P,p.Prime) (hf : Flat P w a)
    {s t : Finset ↥P} (hs : modulus s ≤ R) (ht : modulus t ≤ R) (N : ℕ) :
    (∑ i∈range N,basis w s i*basis w t i) ≤
      (if s=t then (N:ℝ)*coeff a s else 0) + 2*(R:ℝ)^2 := by
  have he (x : ℕ) : (∑ i∈range (modulus (s∪t)),basis w s (x+i)*basis w t (x+i)) =
      (modulus (s∪t):ℝ)*(if s=t then coeff a s else 0) := by
    simp_rw [two_basis]
    rw [complete hp (two_local hf s t),two_mean]
  have hu (S : Finset ↥P) (i : ℕ) : |basis w S i| ≤ 1 := by
    rw [basis,abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun q _ => hf.small _ _)
  have hc : |if s=t then coeff a s else 0| ≤ 1 := by
    split
    · rw [abs_of_nonneg (show 0 ≤ coeff a s from prod_nonneg fun q _ => hf.pos q)]
      exact prod_le_one₀ (fun q _ => hf.pos q) (fun q _ => hf.one q)
    norm_num
  have hh : modulus (s∪t) ≤ R^2 := by
    refine (Nat.le_mul_of_pos_right _ (mod_pos hp (s∩t))).trans ?_
    unfold modulus
    rw [prod_union_inter,sq]
    exact Nat.mul_le_mul hs ht
  have hh' : (modulus (s∪t):ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hh
  have hm := discrepancy (F:=fun i => basis w s i*basis w t i) (mod_pos hp (s∪t))
    (by intro i; rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hu s i)).trans (hu t i)) hc he N
  refine hm.trans (add_le_add ?_ (by linarith only [hh']))
  split <;> simp

def tests (P : Finset ℕ) (R : ℕ) :=
  univ.filter fun s : Finset ↥P => modulus s ≤ R

lemma tests_card (hp : ∀ p∈P,p.Prime) (R : ℕ) : (tests P R).card ≤ R := by
  have he (s : Finset ↥P) (q : ↥P) : q∈s ↔ q.val ∣ modulus s :=
    ⟨fun h => dvd_prod_of_mem (fun r : ↥P => r.val) h,fun h => by
      by_contra hn
      exact no_factor hp hn h⟩
  have hh : (tests P R).card ≤ (Icc 1 R).card := by
    refine card_le_card_of_injOn modulus ?_ ?_
    · intro s hs
      exact mem_Icc.mpr ⟨mod_pos hp s,(mem_filter.mp hs).2⟩
    intro s _ t _ h
    ext q
    rw [he,he,h]
  simpa using hh
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P : Finset ℕ} {R N : ℕ}

variable {w : ↥P → ℕ → ℝ} {a : ↥P → ℝ}

def gain (a : ↥P → ℝ) (R : ℕ) := ∑ s∈tests P R,coeff a s
def score (w : ↥P → ℕ → ℝ) (R x : ℕ) := ∑ s∈tests P R,basis w s x

theorem second_moment (hp : ∀ p∈P,p.Prime) (hf : Flat P w a) (R N : ℕ) :
    (∑ i∈range N,(score w R i)^2) ≤ N*gain a R + 2*(R:ℝ)^4 := by
  have he (i : ℕ) : (score w R i)^2 =
      ∑ s∈tests P R,∑ t∈tests P R,basis w s i*basis w t i := by
    unfold score
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  have h (s : Finset ↥P) (hs : s∈tests P R) :
      (∑ i∈range N,∑ t∈tests P R,basis w s i*basis w t i) ≤
        N*coeff a s + (tests P R).card*(2*(R:ℝ)^2) := by
    rw [sum_comm]
    refine (sum_le_sum (fun t ht => orthogonal hp hf (s:=s) (t:=t) (R:=R)
      (mem_filter.mp hs).2 (mem_filter.mp ht).2 N)).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    simp [tests,(mem_filter.mp hs).2]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,gain]
  refine add_le_add le_rfl ?_
  have hh : ((tests P R).card:ℝ) ≤ R := by exact_mod_cast tests_card hp R
  calc
    _ ≤ (R:ℝ)*(R*(2*(R:ℝ)^2)) := by gcongr
    _ = _ := by ring

theorem sieve (hp : ∀ p∈P,p.Prime) (hf : Flat P w a) (R : ℕ)
    {A : Finset ℕ} (ha : A ⊆ range N) (hw : ∀ i∈A,∀ q,w q i=a q) :
    (A.card:ℝ)*(gain a R)^2 ≤ N*gain a R + 2*(R:ℝ)^4 := by
  have he (i : ℕ) (hi : i∈A) : score w R i = gain a R := by
    exact sum_congr rfl fun s _ => prod_congr rfl fun q _ => hw _ hi q
  refine le_trans ?_ (second_moment hp hf R N)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => (score w R i)^2)
    ha (fun _ _ _ => sq_nonneg _))
  rw [←nsmul_eq_mul,←sum_const]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [he i hi])
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P : Finset ℕ} {R N : ℕ}

variable {a : ↥P → ℝ}

theorem expense (hp : ∀ p∈P,p.Prime) (ha : ∀ q,0 ≤ a q) (s : Finset ↥P) :
    ∑ t∈s.powerset, coeff a t * log (modulus t) =
      (∏ q∈s,(1+a q)) * ∑ q∈s,(a q / (1+a q))*log q.val := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q s h ih =>
    have hq := (hp q.val q.property).pos
    have he (t : Finset ↥P) (ht : t∈s.powerset) :
        coeff a (insert q t)*log (modulus (insert q t)) =
          a q * (coeff a t * log (modulus t) + coeff a t*log q.val) := by
      have hn : q∉t := fun hh => h (mem_powerset.mp ht hh)
      have hv := mod_pos hp t
      have hx : modulus (insert q t) = q.val*modulus t := prod_insert hn
      have hy : coeff a (insert q t) = a q*coeff a t := prod_insert hn
      rw [hx,Nat.cast_mul,log_mul (by positivity) (by positivity),hy]
      ring
    have hc : (∑ t∈s.powerset,coeff a t) = ∏ q∈s,(1+a q) := (prod_one_add (f:=a) s).symm
    rw [sum_powerset_insert h,sum_congr rfl he,←mul_sum,sum_add_distrib,←sum_mul,hc,
      ih,prod_insert h,sum_insert h]
    have hn : 0 < 1+a q := add_pos_of_pos_of_nonneg one_pos (ha q)
    field_simp
    ring

theorem gain_lower (hp : ∀ p∈P,p.Prime) (ha : ∀ q,0 ≤ a q) (hr : 1 < R)
    (hc : 2*(∑ q : ↥P,(a q / (1+a q))*log q.val) ≤ log R) :
    (∏ q,(1+a q)) ≤ 2*gain a R := by
  have h (s : Finset ↥P) (_hs : s∈univ) : coeff a s * log R ≤
      (if modulus s ≤ R then coeff a s else 0) * log R + coeff a s*log (modulus s) := by
    have hu : 0 ≤ coeff a s := prod_nonneg fun q _ => ha q
    split
    · exact le_add_of_nonneg_right (mul_nonneg hu (log_natCast_nonneg _))
    · rename_i ht
      rw [zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ hu
      exact log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hr) (by exact_mod_cast (not_le.mp ht).le)
  have he := sum_le_sum h
  rw [←sum_mul,sum_add_distrib,←sum_mul,←sum_filter] at he
  have hu : (univ : Finset ↥P).powerset = univ := by
    ext s
    exact mem_powerset.trans (iff_of_true (subset_univ s) (mem_univ _))
  have h₁ := expense hp ha univ
  rw [hu] at h₁
  have h₂ : (∑ s : Finset ↥P,coeff a s) = ∏ q,(1+a q) := by
    rw [prod_one_add,hu]
    rfl
  rw [h₁,h₂] at he
  have ht := mul_le_mul_of_nonneg_left hc (show 0 ≤ ∏ q,(1+a q) from
    prod_nonneg fun q _ => add_nonneg zero_le_one (ha q))
  apply le_of_mul_le_mul_right _ (log_pos (show (1:ℝ) < R by exact_mod_cast hr))
  unfold gain tests
  linarith only [he,ht]
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P : Finset ℕ} {R N : ℕ}

def ratio (b p : ℕ) : ℝ := (b:ℝ)/((p:ℝ)-b)
def value {p : ℕ} (B : Finset (ZMod p)) (x : ℕ) : ℝ :=
  if (x:ZMod p)∈B then -1 else ratio B.card p

lemma weighted_mean {p L : ℕ} (hp : p.Prime) (hl : ¬p ∣ L) (x : ℕ)
    (B : Finset (ZMod p)) (hb : 2*B.card ≤ p) :
    (∑ j∈range p,value B (x+L*j)) = 0 := by
  let : Fact (p.Prime) := ⟨hp⟩
  let W := fun z : ZMod p => if z∈B then (-1:ℝ) else ratio B.card p
  have hn : (L:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hl
  have he : (∑ j∈range p,value B (x+L*j)) = ∑ z : ZMod p,W z := by
    let F := fun j : ℕ => (x:ZMod p)+(L:ZMod p)*(j:ZMod p)
    refine sum_bij (fun j _ => F j) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro j hj k hk he
      have hjk : (j:ZMod p)=(k:ZMod p) := mul_left_cancel₀ hn (add_left_cancel he)
      simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj),
        Nat.mod_eq_of_lt (mem_range.mp hk)] using congrArg ZMod.val hjk
    · intro z _
      let u := (z-x)/(L:ZMod p)
      refine ⟨u.val,mem_range.mpr u.val_lt,?_⟩
      rw [show F u.val = (x:ZMod p)+(L:ZMod p)*(u.val:ZMod p) from rfl,ZMod.natCast_zmod_val]
      unfold u
      field_simp
      ring
    intro j _
    simp [value,W,F]
  rw [he,←sum_add_sum_compl B]
  have h₁ (z : ZMod p) (hz : z∈B) : W z = -1 := ite_eq_left hz
  have h₂ (z : ZMod p) (hz : z∈Bᶜ) : W z = ratio B.card p := ite_eq_right (mem_compl.mp hz)
  rw [sum_congr rfl h₁,sum_congr rfl h₂,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_compl,ZMod.card,Nat.cast_sub (by omega),ratio]
  have hh : (0:ℝ) < (p:ℝ) - B.card := by
    have := hp.pos
    exact sub_pos.mpr (by exact_mod_cast (show B.card < p by omega))
  field_simp
  ring
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P : Finset ℕ} {R N : ℕ}

def gainAt (B : ∀ q : ↥P,Finset (ZMod q.val)) (q : ↥P) := ratio (B q).card q.val

lemma flat_value (hp : ∀ p∈P,p.Prime) {B : ∀ q : ↥P,Finset (ZMod q.val)}
    (hb : ∀ q,2*(B q).card ≤ q.val) :
    Flat P (fun q => value (B q)) (gainAt B) := by
  have h (q : ↥P) : 0 ≤ gainAt B q ∧ gainAt B q ≤ 1 := by
    have hh : (2:ℝ)*(B q).card ≤ q.val := by exact_mod_cast hb q
    have hq : (0:ℝ) < q.val := by exact_mod_cast (hp _ q.property).pos
    have hd : 0 < (q.val:ℝ)-(B q).card := by linarith
    unfold gainAt ratio
    exact ⟨by positivity, (div_le_one hd).mpr (by linarith)⟩
  have he (q : ↥P) (L : ℕ) (hl : q.val ∣ L) (x j : ℕ) :
      value (B q) (x+L*j)=value (B q) x := by
    unfold value
    rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hl,zero_mul,add_zero]
  refine ⟨⟨he,?_⟩,⟨?_,?_⟩,?_,fun q => (h q).1,fun q => (h q).2⟩
  · intro q L hl x
    simpa only [mul_zero] using weighted_mean (hp _ q.property) hl x (B q) (hb q)
  · intro q L hl x j
    simp only [he q L hl]
  · intro q L hl x
    have hi (y : ℕ) : (value (B q) y)^2 =
        (gainAt B q-1)*value (B q) y+gainAt B q := by
      unfold value gainAt
      split <;> ring
    simp_rw [hi]
    rw [sum_add_distrib,←mul_sum,weighted_mean (hp _ q.property) hl _ _ (hb q),
      sum_const,nsmul_eq_mul,card_range,mul_zero,zero_add]
  intro q i
  unfold value
  split
  · norm_num
  change |gainAt B q| ≤ 1
  rw [abs_of_nonneg (h q).1]
  exact (h q).2

theorem filtered_upper {B : ∀ q : ↥P,Finset (ZMod q.val)}
    (hp : ∀ p∈P,p.Prime) (hb : ∀ q,2*(B q).card ≤ q.val)
    (hr : 1 < R)
    (hc : 2*(∑ q : ↥P,(gainAt B q / (1+gainAt B q))*log q.val) ≤ log R)
    {A : Finset ℕ} (ha : A ⊆ range N) (hw : ∀ i∈A,∀ q : ↥P,(i:ZMod q.val)∉B q) :
    (A.card:ℝ)*(∏ q,(1+gainAt B q)) ≤ 2*N+4*(R:ℝ)^4 := by
  have hf := flat_value hp hb
  have hs := sieve hp hf R ha (fun i hi q => ite_eq_right (hw i hi q))
  have hl := gain_lower hp hf.pos hr hc
  have h₁ : 1 ≤ gain (gainAt B) R := by
    have hu : (∅:Finset ↥P) ∈ tests P R := mem_filter.mpr
      ⟨mem_univ _,by simpa [modulus] using hr.le⟩
    have hh := single_le_sum (f:=coeff (gainAt B))
      (fun s _ => prod_nonneg fun q _ => hf.pos q) hu
    simpa [coeff,gain] using hh
  have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg A.card)
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le one_pos h₁)
  linarith only [mul_le_mul_of_nonneg_right ht (zero_le_one.trans h₁),hs,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (R:ℝ)^4 by positivity)]
end
end Barycenter.TowerMoment
#print axioms Barycenter.TowerMoment.complete
#print axioms Barycenter.TowerMoment.orthogonal
#print axioms Barycenter.TowerMoment.second_moment
#print axioms Barycenter.TowerMoment.gain_lower
#print axioms Barycenter.TowerMoment.filtered_upper
