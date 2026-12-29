-- Finite linear sieve with explicit upper and lower functions.
-- Partial result. Compile Fourth23 first.
import Fourth23

-- ChenDown
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}

def d : ℝ := 52/25
def k : ℝ := 31/20
def T : ℝ := d+1
def K : ℝ := T+1/k
lemma kp : 0 < k := by norm_num [k]
lemma tp : 0 < T := by norm_num [T,d]
lemma Kp : 0 < K := by norm_num [K,T,d,k]
def down (s : ℝ) := if s ≤ d then 1 else exp (k*(d-s))
def up (s : ℝ) := if s ≤ T then K/s-1 else exp (k*(T-s))/(k*T)
def remD (s : ℝ) := if s ≤ d then d-s+1/k else exp (k*(d-s))/k
def remU (s : ℝ) := if s ≤ T then K*log (T/s)-(T-s)+1/(k^2*T)
  else exp (k*(T-s))/(k^2*T)

lemma exp_secant (x y : ℝ) : exp x * (1+(y-x)) ≤ exp y := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rwa [add_comm,← exp_add,add_sub_cancel] at he

lemma down_top (s : ℝ) : down s ≤ 1 := by
  unfold down
  split
  · exact le_rfl
  next h => exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos kp.le (by linarith))

lemma remD_pos (s : ℝ) : 0 ≤ remD s := by
  have hk := kp
  unfold remD
  split
  next h => exact add_nonneg (by linarith) (by positivity)
  positivity

lemma remD_gap (h : x ≤ y) : (y-x)*down y ≤ remD x - remD y := by
  have hk := kp
  by_cases hy : y ≤ d
  · simp only [down,remD,ite_eq_left hy,ite_eq_left (h.trans hy)]
    linarith
  simp only [down,remD,ite_eq_right hy]
  by_cases hx : x ≤ d
  · rw [ite_eq_left hx]
    have he := exp_secant (k*(d-y)) 0
    rw [exp_zero] at he
    have hu := down_top y
    rw [down,ite_eq_right hy] at hu
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_left hu (mul_nonneg hk.le (sub_nonneg.mpr hx))]
  rw [ite_eq_right hx]
  field_simp
  linarith only [exp_secant (k*(d-y)) (k*(d-x))]

lemma up_budget (hs₀ : 0 < s) : remD (s-1) ≤ s*up s := by
  have hk := kp
  have ht := tp
  by_cases hs : s ≤ T
  · simp only [remD,up,ite_eq_left hs,ite_eq_left (by unfold T at hs;linarith : s-1 ≤ d)]
    unfold K T
    field_simp
    linarith
  simp only [remD,up,ite_eq_right hs,ite_eq_right (by unfold T at hs;linarith : ¬s-1 ≤ d)]
  rw [show d-(s-1)=T-s by unfold T;ring]
  field_simp
  exact le_of_not_ge hs
end
end Barycenter.Chen

-- ChenUp
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}

lemma up_left (hx : 0 < x) (h : x ≤ y) (hy : y ≤ T) :
    (y-x)*up y ≤ remU x-remU y := by
  have ht := tp
  have hp := hx.trans_le h
  simp only [remU,up,ite_eq_left hy,ite_eq_left (h.trans hy)]
  have hu := log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hx.ne' hp.ne'] at hu
  rw [log_div ht.ne' hx.ne',log_div ht.ne' hp.ne']
  have he := mul_le_mul_of_nonneg_left hu Kp.le
  rw [mul_sub K (x/y),← mul_div_assoc] at he
  rw [show (y-x)*(K/y-1)=K-K*x/y-(y-x) by field_simp]
  linarith only [he]

lemma remU_boundary : remU T = exp (k*(T-T))/(k^2*T) := by
  simp [remU,tp.ne']

lemma up_right (h : T ≤ x) (hy : T < y) :
    (y-x)*up y ≤ remU x-remU y := by
  have ht := tp
  have hk := kp
  have hx : remU x = exp (k*(T-x))/(k^2*T) := by
    rcases h.eq_or_lt with h|h
    · subst x;exact remU_boundary
    rw [remU,ite_eq_right h.not_ge]
  rw [hx,up,remU,ite_eq_right hy.not_ge,ite_eq_right hy.not_ge]
  field_simp
  linarith only [exp_secant (k*(T-y)) (k*(T-x))]

lemma remU_gap (hx : 0 < x) (h : x ≤ y) : (y-x)*up y ≤ remU x-remU y := by
  by_cases hy : y ≤ T
  · exact up_left hx h hy
  have hy' := lt_of_not_ge hy
  by_cases hm : T ≤ x
  · exact up_right hm hy'
  have hm' := le_of_not_ge hm
  have he : up y ≤ up T := by
    have ht := tp
    have hk := kp
    rw [up,up,ite_eq_right hy,ite_eq_left le_rfl,K]
    have he := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hy'.le))
    exact (div_le_div_of_nonneg_right he (by positivity : 0 ≤ k*T)).trans_eq
      (by field_simp;ring)
  linarith only [up_right le_rfl hy',up_left hx hm' le_rfl,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hm')]

lemma remU_pos (hx : 0 < x) : 0 ≤ remU x := by
  have ht := tp
  have hk := kp
  by_cases h : x ≤ T
  · have h₁ : 0 ≤ up T := by
      rw [up,ite_eq_left le_rfl,sub_nonneg,le_div_iff₀ ht,K]
      linarith [show (0:ℝ) ≤ 1/k by positivity]
    have h₂ := up_left hx h le_rfl
    rw [remU_boundary] at h₂
    exact le_trans (mul_nonneg (sub_nonneg.mpr h) h₁) (h₂.trans (sub_le_self _ (by positivity)))
  rw [remU,ite_eq_right h]
  positivity
end
end Barycenter.Chen

-- ChenMesh
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}

lemma wconv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 1 < x) (hxy : x ≤ y) (hy : y ≤ T+1) (hs : s=a*x+b*y) :
    remU (s-1) ≤ a*remU (x-1) + b*remU (y-1) := by
  have he : s-1=a*(x-1)+b*(y-1) := by linarith
  have hv : x ≤ s := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hxy),congrArg (fun u : ℝ => u*x) hab]
  have hw : s ≤ y := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hxy),congrArg (fun u : ℝ => u*y) hab]
  have hx' : 0 < x-1 := by linarith
  have hy' : 0 < y-1 := by linarith
  have hs' : 0 < s-1 := by linarith
  have hg := strictConcaveOn_log_Ioi.concaveOn.2
    (show x-1 ∈ Set.Ioi (0:ℝ) from hx') (show y-1 ∈ Set.Ioi (0:ℝ) from hy') ha hb hab
  simp only [smul_eq_mul,← he] at hg
  simp only [remU,ite_eq_left (by linarith : s-1 ≤ T),ite_eq_left (by linarith : x-1 ≤ T),
    ite_eq_left (by linarith : y-1 ≤ T),log_div tp.ne' hx'.ne',log_div tp.ne' hy'.ne',
    log_div tp.ne' hs'.ne']
  linarith only [mul_le_mul_of_nonneg_left hg Kp.le,hs,
    congrArg (fun v : ℝ => v*(K*log T-T-1+1/(k^2*T))) hab]

lemma mesh_piece (hx : 1 < x) (hxy : x < y) (hy : y ≤ T+1) (hl : x ≤ s) (hr : s ≤ y)
    (h₁ : remU (x-1) ≤ x*exp (k*(d-x)))
    (h₂ : remU (y-1) ≤ y*(1-k*(y-x))*exp (k*(d-x))) :
    remU (s-1) ≤ s*exp (k*(d-s)) := by
  let a := (y-s)/(y-x)
  let b := (s-x)/(y-x)
  have hp := sub_pos.mpr hxy
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) hp.le
  have hab : a+b=1 := by unfold a b; field_simp;ring
  have hs : s=a*x+b*y := by unfold a b;field_simp;ring
  refine (wconv ha hb hab hx hxy.le hy hs).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans ?_)
  have hb' : b*(y-x)=s-x := by unfold b;field_simp
  have h := exp_secant (k*(d-x)) (k*(d-s))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ s by linarith))
  have h' : s*(s-x) ≤ y*(s-x) := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl)
  have he := exp_pos (k*(d-x))
  linarith only [mul_le_mul_of_nonneg_right h' (mul_pos kp he).le,
    congrArg (fun v : ℝ => v*exp (k*(d-x))) hs,
    congrArg (fun v : ℝ => v*y*k*exp (k*(d-x))) hb']
end
end Barycenter.Chen

-- ChenCert
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}

def point (j : ℕ) : ℝ := d+j/10
def goal (j : ℕ) : ℝ := point j * (if j=0 then 1 else (845/1000)*(856/1000:ℝ)^(j-1))
def proofStep (j : ℕ) := remU (point j-1) ≤ goal j

lemma exp_minor : 856/1000 ≤ exp (-k/10) := by
  have h := Real.exp_bound (x:=-k/10) (by norm_num [k]) (show 0 < (5:ℕ) by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial,k] at h ⊢
  linarith [(abs_le.mp h).1]

lemma exp_mesh (j : ℕ) :
    (856/1000:ℝ)^j ≤ exp (k*(d-point j)) := by
  have hh := pow_le_pow_left₀ (by norm_num) exp_minor j
  rw [show k*(d-point j) = j*(-k/10) by unfold point;ring,Real.exp_nat_mul]
  exact hh

lemma log_check {a : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (hc : x ≤ 1+a+a^2/2+a^3/6+a^4/24+a^5/120+a^6/720) :
    log x ≤ a := by
  refine (Real.log_le_iff_le_exp hx).mpr (hc.trans (le_trans ?_ (Real.sum_le_exp_of_nonneg ha 7)))
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma certify (j : ℕ) (a : ℝ) (hj : j ≤ 20) (ha : 0 ≤ a)
    (hc : T/(point j-1) ≤ 1+a+a^2/2+a^3/6+a^4/24+a^5/120+a^6/720)
    (hv : K*a-(T-(point j-1))+1/(k^2*T) ≤ goal j) : proofStep j := by
  have hj' : (j:ℝ) ≤ 20 := by exact_mod_cast hj
  have hp : 0 < point j-1 := by unfold point d;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hm : point j-1 ≤ T := by unfold point T;linarith
  rw [proofStep,remU,ite_eq_left hm]
  have he := log_check (div_pos tp hp) ha hc
  exact le_trans (by gcongr;exact Kp.le) hv
end
end Barycenter.Chen

-- ChenTable
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}

set_option maxHeartbeats 6000000
lemma mesh_check (j : ℕ) (hj : j ≤ 20) : proofStep j := by
  interval_cases j
  · exact certify 0 (1049/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 1 (960/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 2 (879/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 3 (804/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 4 (734/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 5 (668/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 6 (607/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 7 (549/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 8 (494/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 9 (443/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 10 (393/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 11 (346/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 12 (301/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 13 (259/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 14 (217/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 15 (178/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 16 (140/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 17 (103/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 18 (68/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 19 (34/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
  · exact certify 20 (1/1000) (by decide) (by norm_num) (by norm_num [point,T,d])
      (by norm_num [K,T,d,point,k,goal])
end
end Barycenter.Chen

-- ChenBudget
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}

lemma remU_tail (h : T+1 < s) : remU (s-1) ≤ s*exp (k*(d-s)) := by
  have ht := tp
  have hk := kp
  have h₁ : 1 ≤ s*(exp (k*(d-s))/exp (k*(T-(s-1))))*(k^2*T) := by
    rw [← Real.exp_sub,show k*(d-s)-k*(T-(s-1))=20*(-k/10) by unfold T;ring]
    have he := exp_minor
    have hp := pow_le_pow_left₀ (by norm_num) he 20
    rw [← Real.exp_nat_mul] at hp
    norm_num only [Nat.cast_ofNat] at hp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul h.le hp
      (by positivity) (by linarith)) (by positivity : 0 ≤ k^2*T))
    norm_num [k,T,d]
  rw [remU,ite_eq_right (by linarith : ¬s-1 ≤ T)]
  field_simp at h₁ ⊢
  linarith only [h₁]

lemma first_end (j : ℕ) (h : proofStep j) :
    remU (point j-1) ≤ point j*exp (k*(d-point j)) := by
  have hp : 0 < point j := by unfold point d;positivity
  refine h.trans ?_
  rw [goal]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine le_trans ?_ (exp_mesh j)
  cases j
  · simp
  next j =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,pow_succ']
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma next_end (j : ℕ) (h : proofStep (j+1)) :
    remU (point (j+1)-1) ≤ point (j+1)*(1-k*(point (j+1)-point j))*exp (k*(d-point j)) := by
  have hp : 0 < point (j+1) := by unfold point d;positivity
  have he : 1-k*(point (j+1)-point j)=845/1000 := by
    unfold point k
    push_cast
    ring
  rw [he]
  refine h.trans ?_
  rw [goal,ite_eq_right (Nat.succ_ne_zero _),Nat.add_one_sub_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_mesh j) (by positivity)

lemma down_budget_aux (hc : ∀ j : ℕ, j ≤ 20 → proofStep j) (hs : d ≤ s) :
    remU (s-1) ≤ s*exp (k*(d-s)) := by
  by_cases h : T+1 < s
  · exact remU_tail h
  have aux (j : ℕ) (hj : j ≤ 20) (hu : s ≤ point j) :
      remU (s-1) ≤ s*exp (k*(d-s)) := by
    induction j with
    | zero =>
      rw [show s=point 0 by simp only [point,Nat.cast_zero,zero_div,add_zero] at hu ⊢;linarith]
      exact first_end 0 (hc 0 hj)
    | succ j ih =>
      by_cases he : s ≤ point j
      · exact ih (by omega) he
      have hp : 1 < point j := by unfold point d;linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hp' : point j < point (j+1) := by unfold point;push_cast;linarith
      have hm : point (j+1) ≤ T+1 := by
        have hj' : (j:ℝ)+1 ≤ 20 := by exact_mod_cast hj
        unfold point T
        push_cast
        linarith
      exact mesh_piece hp hp' hm (le_of_not_ge he) hu
        (first_end j (hc j (by omega))) (next_end j (hc _ hj))
  exact aux 20 le_rfl (by unfold point;unfold T at h;norm_num;linarith)
lemma down_budget (hs : d < s) : remU (s-1) ≤ s*down s := by
  rw [down,ite_eq_right hs.not_ge]
  exact down_budget_aux mesh_check hs.le
end
end Barycenter.Chen

-- ChenStep
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}

variable {c a b m : ℝ}

lemma cost_join {g f : ℝ → ℝ} (hs : 0 < s) (ht : 0 < t) (hm : 0 ≤ m) (he : s=(1-c)*t)
    (hg : (t-1-(s-1))*f (t-1) ≤ g (s-1)-g (t-1)) :
    m*(g (t-1)/t) + (c*m)*f (t-1) ≤ ((1-c)*m)*(g (s-1)/s) := by
  have h : (g (t-1)+c*t*f (t-1)) ≤ g (s-1) := by
    rw [show c*t=t-1-(s-1) by rw [he];ring]
    linarith
  calc
    _ = (m/t)*(g (t-1)+c*t*f (t-1)) := by field_simp
    _ ≤ (m/t)*g (s-1) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp;rw [he];ring

lemma upper_step (hs : 1 ≤ s) (ht : s ≤ t) (hm : 0 ≤ m) (he : s=(1-c)*t) :
    m*(remD (t-1)/t) + (c*m)*down (t-1) ≤ ((1-c)*m)*(remD (s-1)/s) :=
  cost_join (by linarith) (by linarith) hm he (remD_gap (by linarith))

lemma lower_step (hs : d < s) (ht : s ≤ t) (hm : 0 ≤ m) (he : s=(1-c)*t) :
    m*(remU (t-1)/t) + (c*m)*up (t-1) ≤ ((1-c)*m)*(remU (s-1)/s) := by
  unfold d at hs
  exact cost_join (by linarith) (by linarith) hm he (remU_gap (by linarith) (by linarith))

lemma up_fit (hs : 1 ≤ s) : remD (s-1)/s ≤ up s :=
  (div_le_iff₀ (by linarith : 0 < s)).mpr ((up_budget (by linarith : 0 < s)).trans_eq (mul_comm ..))
lemma down_fit (hs : d < s) : remU (s-1)/s ≤ down s := by
  have hp := hs
  unfold d at hp
  exact (div_le_iff₀ (by linarith : 0 < s)).mpr ((down_budget hs).trans_eq (mul_comm ..))
end
end Barycenter.Chen

-- ChenCapacity
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh
variable {κ W : ℝ} {S U : SetN} {p D : ℕ}

def capacity (κ : ℝ) (S : SetN) :=
  ∀ p∈S,localDensity (S.filter fun i => i < p)*log p ≤ κ

def room (κ s : ℝ) (D : ℕ) (S U : SetN) :=
  κ*s ≤ localDensity S*(log D - log (modP U))

lemma capacity_insert (hp : ∀ i∈S, i < p) (h : capacity κ (insert p S)) :
    capacity κ S ∧ localDensity S * log p ≤ κ := by
  have he : (insert p S).filter (fun i => i < p)=S := by
    rw [filter_insert,ite_eq_right (lt_irrefl p),filter_true_of_mem hp]
  constructor
  · intro i hi
    have hh := h i (mem_insert_of_mem hi)
    rwa [filter_insert,ite_eq_right (hp i hi).not_gt] at hh
  rw [← he]
  exact h _ (mem_insert_self ..)

lemma room_empty (hκ : 0 < κ) (hs : 0 ≤ s) (hd : 0 < D) (hu : pure U)
    (hr : room κ s D ∅ U) : modP U ≤ D := by
  have hp := mod_pos hu
  simp only [room,localDensity,prod_empty,one_mul] at hr
  have hx : log (modP U) ≤ log D := sub_nonneg.mp ((mul_nonneg hκ.le hs).trans hr)
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hx

lemma room_peel (h : p.Prime) (hp : p∉S) (hp' : p∉U) (hu : pure U)
    (hcap : localDensity S*log p ≤ κ) (hs : 0 ≤ s)
    (hr : room κ s D (insert p S) U) :
    ∃ t : ℝ, s ≤ t ∧ s=(1-(p:ℝ)⁻¹)*t ∧ room κ t D S U ∧
      room κ (t-1) D S (insert p U) := by
  have hp₁ : 1 < (p:ℝ) := by exact_mod_cast h.one_lt
  have hc : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp₁)
  let t := s/(1-(p:ℝ)⁻¹)
  have he : s=(1-(p:ℝ)⁻¹)*t := (mul_div_cancel₀ s hc.ne').symm
  have ht : s ≤ t := le_div_self hs hc (by simp)
  have h₁ : room κ t D S U := by
    have hl : localDensity (insert p S)=(1-(p:ℝ)⁻¹)*localDensity S :=
      prod_insert hp
    rw [room,hl,he] at hr
    apply le_of_mul_le_mul_left _ hc
    linarith only [hr]
  refine ⟨t,ht,he,h₁,?_⟩
  have h₀ := mod_pos hu
  rw [room,show modP (insert p U)=p*modP U from prod_insert hp',Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  unfold room at h₁
  linarith only [hcap,h₁]

lemma peel_model (hw : 0 ≤ W) (hp : p∉S) (hp' : p∉U) (hd : Disjoint S U) :
    let Y := productModel W hw
    Y.val S (insert p U) = (p:ℝ)⁻¹*Y.val S U ∧
      Y.val (insert p S) U = (1-(p:ℝ)⁻¹)*Y.val S U := by
  have h₁ := disjoint_insert_right.mpr ⟨hp,hd⟩
  have h₂ := disjoint_insert_left.mpr ⟨hp',hd⟩
  simp only [productModel,ite_eq_left hd,ite_eq_left h₁,ite_eq_left h₂,localDensity,
    show modP (insert p U)=p*modP U from prod_insert hp',Nat.cast_mul,prod_insert hp,
    div_eq_mul_inv,mul_inv_rev]
  constructor <;> ring
end
end Barycenter.Chen

-- ChenControl
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh
variable {κ W : ℝ} {S U : SetN} {p D : ℕ}

variable {X Y : Mass}

def controlled (X Y : Mass) (κ : ℝ) (D : ℕ) (S : SetN) :=
  ∀ U : SetN,pure U → Disjoint S U → ∀ s : ℝ,room κ s D S U →
    (1 ≤ s → X.val S U - Y.val S U ≤ remain X Y D S U + Y.val S U*(remD (s-1)/s)) ∧
    (d < s → Y.val S U - X.val S U ≤ remain X Y D S U + Y.val S U*(remU (s-1)/s))

lemma empty_ctrl (hκ : 0 < κ) (hD : 0 < D) : controlled X Y κ D ∅ := by
  intro U hu _ s hr
  have he (hs : 0 ≤ s) : remain X Y D ∅ U = |X.val ∅ U - Y.val ∅ U| := by
    simp [remain,cost,err,room_empty hκ hs hD hu hr]
  constructor
  · intro hs
    rw [he (by linarith)]
    exact le_add_of_le_of_nonneg (le_abs_self _) (mul_nonneg (Y.pos _ _)
      (div_nonneg (remD_pos _) (by linarith)))
  intro hs
  unfold d at hs
  rw [he (by linarith),abs_sub_comm]
  exact le_add_of_le_of_nonneg (le_abs_self _) (mul_nonneg (Y.pos _ _)
    (div_nonneg (remU_pos (by linarith)) (by linarith)))

lemma ctrl_low (h : controlled X Y κ D S) (hu : pure U) (hd : Disjoint S U)
    (hr : room κ s D S U) :
    Y.val S U-X.val S U ≤ remain X Y D S U+Y.val S U*down s := by
  by_cases hs : s ≤ d
  · rw [down,ite_eq_left hs,mul_one]
    exact le_add_of_nonneg_of_le (rem_pos ..) (sub_le_self _ (X.pos _ _))
  exact ((h U hu hd s hr).2 (lt_of_not_ge hs)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (down_fit (lt_of_not_ge hs)) (Y.pos _ _)) _)

lemma ctrl_high (h : controlled X Y κ D S) (hu : pure U) (hd : Disjoint S U)
    (hr : room κ s D S U) (hs : 1 ≤ s) :
    X.val S U-Y.val S U ≤ remain X Y D S U+Y.val S U*up s :=
  ((h U hu hd s hr).1 hs).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (up_fit hs) (Y.pos _ _)) _)

theorem linear_ctrl (X : Mass) (hw : 0 ≤ W) (hκ : 0 < κ) (hD : 0 < D)
    (hS : pure S) (hc : capacity κ S) :
    controlled X (productModel W hw) κ D S := by
  let Y := productModel W hw
  change controlled X Y κ D S
  induction S using Finset.induction_on_max with
  | empty => exact empty_ctrl hκ hD
  | @insert p S hmax ih =>
    have hp : p ∉ S := fun h => (hmax p h).false
    have hP := hS p (mem_insert_self ..)
    obtain ⟨hc',ha⟩ := capacity_insert hmax hc
    have hi : controlled X Y κ D S := ih (fun i h => hS i (mem_insert_of_mem h)) hc'
    intro U hu hd s hr
    obtain ⟨hp',hd'⟩ := disjoint_insert_left.mp hd
    have hud := disjoint_insert_right.mpr ⟨hp,hd'⟩
    have hu' : pure (insert p U) := by
      intro i hv
      rcases mem_insert.mp hv with rfl|h
      · exact hP
      exact hu i h
    obtain ⟨hy,hz⟩ := peel_model hw hp hp' hd'
    constructor
    · intro hs
      obtain ⟨t,ht,he,h₁,h₂⟩ := room_peel hP hp hp' hu ha (by linarith) hr
      have h₃ := (hi U hu hd' t h₁).1 (hs.trans ht)
      have h₄ := ctrl_low hi hu' hud h₂
      have h₅ := upper_step hs ht (Y.pos S U) he
      rw [← hy,← hz] at h₅
      rw [rem_insert _ _ hp,X.split _ _ p hp,Y.split _ _ p hp]
      rw [Y.split _ _ p hp] at h₅
      linarith only [h₃,h₄,h₅]
    intro hs
    have h := hs
    unfold d at h
    obtain ⟨t,ht,he,h₁,h₂⟩ := room_peel hP hp hp' hu ha (by linarith) hr
    have h₃ := (hi U hu hd' t h₁).2 (hs.trans_le ht)
    have h₄ := ctrl_high hi hu' hud h₂ (by linarith)
    have h₅ := lower_step hs ht (Y.pos S U) he
    rw [← hy,← hz] at h₅
    rw [rem_insert _ _ hp,X.split _ _ p hp,Y.split _ _ p hp]
    rw [Y.split _ _ p hp] at h₅
    linarith only [h₃,h₄,h₅]
end
end Barycenter.Chen

-- ChenScore
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh
variable {κ W : ℝ} {S U : SetN} {p D : ℕ}

open Weighted
variable {R : SetN}
def main (X : Mass) (S : SetN) := X.val ∅ ∅*localDensity S
def signed (X : Mass) (S R : SetN) := 2*X.val S ∅ - ∑ p∈R,X.val S {p}

theorem upper_empty (X : Mass) (hκ : 0 < κ) (hD : 0 < D)
    (hS : pure S) (hc : capacity κ S) (hr : room κ s D S ∅) (hs : 1 ≤ s) :
    X.val S ∅ ≤ errTotal X S D + main X S*(1+up s) := by
  have h := ctrl_high (linear_ctrl X (X.pos ∅ ∅) hκ hD hS hc)
    (by simp [Triple.pure]) (disjoint_empty_right _) hr hs
  change X.val S ∅-(productM X).val S ∅ ≤ errTotal X S D+(productM X).val S ∅*up s at h
  rw [show (productM X).val S ∅=main X S by simp [productM,productModel,modP,main]] at h
  linarith only [h]

theorem main_bound (X : Mass) (hκ : 0 < κ) (hD : 0 < D)
    (hS : pure S) (hc : capacity κ S) (hr : room κ s D S ∅)
    (hR : pure R) (hd : Disjoint S R) (f : ℕ → ℝ)
    (hf : ∀ p∈R, 1 ≤ f p ∧ room κ (f p) D S {p}) :
    main X S*(2*(1-down s) - ∑ p∈R,(1+up (f p))/(p:ℝ)) ≤
      signed X S R + 3*errTotal X (S∪R) D := by
  have ht : controlled X (productM X) κ D S := linear_ctrl X (X.pos ∅ ∅) hκ hD hS hc
  have hl := ctrl_low ht (by simp [Triple.pure]) (disjoint_empty_right _) hr
  rw [show (productM X).val S ∅=main X S by simp [productM,productModel,modP,main]] at hl
  have hs (p : ℕ) (hp : p∈R) :
      X.val S {p} ≤ remain X (productM X) D S {p} + main X S*((1+up (f p))/(p:ℝ)) := by
    have h₁ : Disjoint S {p} := disjoint_singleton_right.mpr (fun h => disjoint_left.mp hd h hp)
    have h₂ : pure {p} := by simpa [Triple.pure] using hR p hp
    have h := ctrl_high ht h₂ h₁ (hf p hp).2 (hf p hp).1
    rw [show (productM X).val S {p}=main X S/(p:ℝ) by
      simp only [productM,productModel,ite_eq_left h₁,modP,prod_singleton,main]] at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hu := sum_le_sum hs
  rw [sum_add_distrib,← mul_sum] at hu
  have hh := bundled X (productM X) D hd
  have hm := rem_mono X (productM X) (D:=D) (S:=S) (show S ⊆ S∪R from subset_union_left) ∅
  unfold signed errTotal
  linarith only [hl,hu,hh,hm]
end
end Barycenter.Chen
#print axioms Barycenter.Chen.remD_gap
#print axioms Barycenter.Chen.remU_gap
#print axioms Barycenter.Chen.mesh_piece
#print axioms Barycenter.Chen.mesh_check
#print axioms Barycenter.Chen.up_budget
#print axioms Barycenter.Chen.down_budget
#print axioms Barycenter.Chen.room_peel
#print axioms Barycenter.Chen.linear_ctrl
#print axioms Barycenter.Chen.upper_empty
#print axioms Barycenter.Chen.main_bound
