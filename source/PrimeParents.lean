-- Many nearby prime parent positions with many genuine four-prime witnesses on typical rows.
-- Partial result. Compile PrimeRows first.
import PrimeRows

-- ParentSW
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

open AnalyticNumberTheory.PrimeDistribution

lemma sw_power (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y → ∀ q r : ℕ, 1 ≤ q → (q:ℝ) ≤ (log y)^B → r.Coprime q →
    |thetaAP y q r-y/q.totient| *(log y)^A ≤ C*y := by
  obtain ⟨D,hD,c,hc,h⟩ := siegelWalfisz_thetaAP siegelWalfisz B (by positivity)
  let J := 2*A
  refine ⟨D*(J.factorial:ℝ)/c^J,by positivity,?_⟩
  intro y hy q r hq hq' hr
  rw [←Real.rpow_natCast] at hq'
  have hy' : 0 < y := by linarith
  have hl : 0 < log y := log_pos (by linarith)
  have he := Real.pow_div_factorial_le_exp _
    (by positivity : 0 ≤ c*Real.sqrt (log y)) J
  have e : (c*Real.sqrt (log y))^J = c^J * (log y)^A := by
    rw [mul_pow,show J=2*A by rfl,pow_mul (Real.sqrt _),Real.sq_sqrt hl.le]
  rw [e,div_le_iff₀ (by positivity)] at he
  apply le_trans (mul_le_mul_of_nonneg_right (h y q r hy hq hq' hr) (by positivity))
  rw [neg_mul,Real.exp_neg]
  have h₁ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ D*y*(Real.exp (c*Real.sqrt (log y)))⁻¹ by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq (by ring)) (h₁.trans_eq ?_)
  field_simp


def line (u h d r : ℕ) := (Ioc u (u+h)).filter fun i => i.Prime ∧ i ≡ r [MOD d]

lemma line_sum (u h d r : ℕ) :
    thetaAP (u+h:ℕ) d r = thetaAP u d r + ∑ p∈line u h d r, log p := by
  simp only [thetaAP,Nat.floor_natCast,line]
  rw [←sum_union]
  · congr 1
    ext i
    simp only [mem_union,mem_filter,mem_Icc,mem_Ioc]
    grind
  apply disjoint_left.mpr
  intro i hi hi'
  have := (mem_Icc.mp (mem_filter.mp hi).1).2
  have := (mem_Ioc.mp (mem_filter.mp hi').1).1
  omega
end
end Barycenter.RowsPrime

-- ParentCount
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

open AnalyticNumberTheory.PrimeDistribution

lemma line_many (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h q r : ℕ, t ≤ u → u+h ≤ 10*t →
      (t:ℝ) ≤ h*(log t)^b → 1 ≤ q → (q:ℝ) ≤ (log t)^b → r.Coprime q →
      (t:ℝ) ≤ ((line u h q r).card:ℝ)*(log t)^(b*2+2) := by
  obtain ⟨C,hC,H⟩ := sw_power (b*2+1) b
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large_eventually,hg.eventually (eventually_ge_atTop (40*C)),
    eventually_ge_atTop 16] with t hl hc ht u h q r hu hu' hh hq hq' hr
  change 40*C ≤ log t at hc
  have hp : 4 ≤ log t := by linarith only [hl.h₁]
  have hp' : 0 < log t := by linarith
  have err (y : ℕ) (hy : t ≤ y) (hy' : y ≤ 10*t) :
      |thetaAP y q r - (y:ℝ)/q.totient| *(log t)^(b*2) ≤ (t:ℝ)/4 := by
    have hy₀ : (2:ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
    have he := log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast hy : (t:ℝ) ≤ y)
    have hs := H y hy₀ q r hq (hq'.trans (pow_le_pow_left₀ hp'.le he _)) hr
    apply le_of_mul_le_mul_right _ hp'
    rw [mul_assoc,←pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le he _) (abs_nonneg _)) (hs.trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left (by exact_mod_cast hy' : (y:ℝ) ≤ 10*t) hC.le]
  have hx : (t:ℝ) ≤ (h:ℝ)/q.totient*(log t)^(b*2) := by
    apply hh.trans
    have hf : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [pow_mul,sq,div_mul_eq_mul_div,le_div_iff₀ hf,mul_assoc]
    have he : (q.totient:ℝ) ≤ (log t)^b := le_trans (by exact_mod_cast Nat.totient_le q) hq'
    gcongr
  have he : ∑ i∈line u h q r, log i ≤ ((line u h q r).card:ℝ)*(2*log t) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    have hi' := mem_Ioc.mp (mem_filter.mp hi).1
    have hh' : (i:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast (show i ≤ t^2 by nlinarith)
    have hh₁ := log_le_log (by exact_mod_cast (show 0 < i by omega) : 0 < (i:ℝ)) hh'
    rwa [Real.log_pow,Nat.cast_ofNat] at hh₁
  have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hp'.le _)).trans
    (err u hu (by omega))
  have h₂ := (mul_le_mul_of_nonneg_right (neg_le_abs _) (pow_nonneg hp'.le _)).trans
    (err (u+h) (by omega) hu')
  rw [line_sum,Nat.cast_add,add_div] at h₂
  rw [show b*2+2=b*2+1+1 by omega,pow_succ,pow_succ]
  linarith only [h₁,h₂,hx,mul_le_mul_of_nonneg_right he (pow_nonneg hp'.le (b*2)),
    mul_le_mul_of_nonneg_left hp (by positivity :
      0 ≤ ((line u h q r).card:ℝ)*(log t)^(b*2)*log t)]
end
end Barycenter.RowsPrime

-- ParentMesh
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}


def goal (e j p : ℕ) := 4*p+2*e+2*j-6

lemma parent_mesh (ht : 16 ≤ t) (hn : 8*t ≤ n) (hn' : n < 10*t) (hp : Mid n p)
    (he : e ≤ 1) (hj : j ≤ 6) (hh : 2 ≤ h) (hh' : 100*h ≤ t) :
    ∃ k u : ℕ, k ≤ p/h+2 ∧ (u=6*t ∨ u=11*t) ∧ t ≤ k*h ∧ k*h+h ≤ 10*t ∧
      ∀ v : ℕ, k*h < v → v ≤ k*h+h →
        Triple.box t u (2*n+2*e) (goal e j v) ∧ Mid n v ∧
          h ≤ Nat.dist v p ∧ Nat.dist v p ≤ 3*h := by
  unfold Mid at hp
  have hb : 0 < h := by omega
  have h₁ : p/h*h ≤ p := Nat.div_mul_le_self p h
  have h₂ : p < p/h*h+h := by
    have hu := Nat.mod_add_div p h
    rw [mul_comm h] at hu
    have := Nat.mod_lt p hb
    omega
  by_cases h6a : 8*p ≤ 3*n
  · refine ⟨p/h+2,6*t,by omega,Or.inl rfl,?_,?_,?_⟩
    · rw [Nat.add_mul]; omega
    · rw [Nat.add_mul]; omega
    intro v hv hv'
    rw [Nat.add_mul] at hv hv'
    unfold Mid Triple.box goal Nat.dist
    exact ⟨⟨ht,by omega,by omega,by omega,by omega,Or.inl ⟨by omega,rfl⟩⟩,⟨by omega,by omega⟩,by omega,by omega⟩
  by_cases h6b : 2*p ≤ n
  · refine ⟨p/h-2,6*t,(Nat.sub_le _ _).trans (Nat.le_add_right _ _),Or.inl rfl,?_,?_,?_⟩
    · rw [Nat.sub_mul]; omega
    · rw [Nat.sub_mul]; omega
    intro v hv hv'
    rw [Nat.sub_mul] at hv hv'
    unfold Mid Triple.box goal Nat.dist
    exact ⟨⟨ht,by omega,by omega,by omega,by omega,Or.inl ⟨by omega,rfl⟩⟩,⟨by omega,by omega⟩,by omega,by omega⟩
  by_cases h11a : 8*p ≤ 5*n
  · refine ⟨p/h+2,11*t,by omega,Or.inr rfl,?_,?_,?_⟩
    · rw [Nat.add_mul]; omega
    · rw [Nat.add_mul]; omega
    intro v hv hv'
    rw [Nat.add_mul] at hv hv'
    unfold Mid Triple.box goal Nat.dist
    exact ⟨⟨ht,by omega,by omega,by omega,by omega,Or.inr ⟨by omega,rfl⟩⟩,⟨by omega,by omega⟩,by omega,by omega⟩
  refine ⟨p/h-2,11*t,(Nat.sub_le _ _).trans (Nat.le_add_right _ _),Or.inr rfl,?_,?_,?_⟩
  · rw [Nat.sub_mul]; omega
  · rw [Nat.sub_mul]; omega
  intro v hv hv'
  rw [Nat.sub_mul] at hv hv'
  unfold Mid Triple.box goal Nat.dist
  exact ⟨⟨ht,by omega,by omega,by omega,by omega,Or.inr ⟨by omega,rfl⟩⟩,⟨by omega,by omega⟩,by omega,by omega⟩
end
end Barycenter.RowsPrime

-- ParentActive
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def active (t u m : ℕ) (Y : Finset ℕ) :=
  Y.filter fun y => (t:ℝ) ≤ 4000000000*(log t)^4*hits t u m y

def sparse (t u : ℕ) (Y : Finset ℕ) :=
  (range (20*t+1)).filter fun m =>
    (∀ y∈Y, Triple.box t u m y ∧ Clean m y) ∧
      2000000000*(log t)^4*(∑ y∈Y,hits t u m y) < (Y.card:ℝ)*t

lemma sparse_bound (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ Y : Finset ℕ, ((sparse t u Y).card:ℝ)*Y.card*(log t)^a < (t:ℝ)^2 := by
  filter_upwards [rectangles4 a,eventually_ge_atTop 1] with t h ht u hu hu' Y
  by_contra! he
  let M := sparse t u Y
  have hb : Board t u (M ×ˢ Y) := fun _ hx =>
    (mem_filter.mp (mem_product.mp hx).1).2.1 _ (mem_product.mp hx).2
  have hh := h u hu hu' _ _ hb (by rw [card_product,Nat.cast_mul];exact he)
  have hn : M.Nonempty := by
    by_contra! hn
    change (t:ℝ)^2 ≤ (M.card:ℝ)*Y.card*(log t)^a at he
    rw [hn,card_empty,Nat.cast_zero,zero_mul,zero_mul] at he
    exact (by positivity : 0 < (t:ℝ)^2).not_ge he
  unfold total at hh
  rw [card_product,Nat.cast_mul,mul_assoc,sum_product,mul_sum,←nsmul_eq_mul,←sum_const] at hh
  exact hh.not_gt (sum_lt_sum_of_nonempty hn fun _ hm => (mem_filter.mp hm).2.2)

lemma active_count (ht : 0 < t)
    (hh : (Y.card:ℝ)*t ≤ 2000000000*(log t)^4*(∑ y∈Y,hits t u m y)) :
    (Y.card:ℝ) ≤ 4000000000*(log t)^4*((active t u m Y).card:ℝ) := by
  let P := fun y => (t:ℝ) ≤ 4000000000*(log t)^4*hits t u m y
  have H (y : ℕ) :
      4000000000*(log t)^4*hits t u m y ≤
        (t:ℝ)+(if P y then 4000000000*(log t)^4*t else 0) := by
    split
    · have hc : hits t u m y ≤ t := by
        unfold hits seats
        have hx := card_filter_le (Triple.segment t u)
          (fun q => Pair m q ∧ Pair m (y-q) ∧ q ≠ y-q)
        rw [Triple.segment,Nat.card_Ioc,Nat.add_sub_cancel_left] at hx
        exact_mod_cast hx
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (le_add_of_nonneg_left (by positivity))
    next h => exact (lt_of_not_ge h).le.trans (le_add_of_nonneg_right le_rfl)
  have hs := sum_le_sum (s:=Y) (fun i _ => H i)
  rw [←mul_sum,sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t:ℝ))
  change _ ≤ 4000000000*(log t)^4*((Y.filter P).card:ℝ)*t
  linarith only [hs,hh]
end
end Barycenter.RowsPrime

-- ParentKeys
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

abbrev Key := Index × ℕ × ℕ
def launch (h : ℕ) (x : Key) :=
  (line (x.1.2.2.2*h) h (6*x.1.2.1) x.1.2.2.1).image (goal x.2.1 x.2.2)
def keys (t D h a : ℕ) :=
  (batches t D ×ˢ range 2 ×ˢ range 7).filter fun x =>
    (t:ℝ) ≤ ((launch h x).card:ℝ)*(log t)^a
def marked (t D h a : ℕ) :=
  (keys t D h a).biUnion fun x => sparse t x.1.1 (launch h x)

lemma few_sparse (a b c : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((marked t (cap t b) (gap t b) c).card:ℝ)*(log t)^a ≤ t := by
  filter_upwards [large_eventually,good_mesh b,sparse_bound (a+c+b*4+1)]
    with t hl hg hf
  let I := keys t (cap t b) (gap t b) c
  let E := marked t (cap t b) (gap t b) c
  have hp : 0 < log t := by linarith only [hl.h₁]
  have ht := hg.1.ht
  have hs (x : Key) (hx : x∈I) :
      ((sparse t x.1.1 (launch (gap t b) x)).card:ℝ)*(log t)^a*(log t)^(b*4+1) ≤ t := by
    obtain ⟨hi,hY⟩ := mem_filter.mp hx
    obtain ⟨hu,hu'⟩ := batches_ok (mem_product.mp (mem_product.mp hi).1).1
    have hb := hf _ hu hu' (launch (gap t b) x)
    rw [add_assoc (a+c),pow_add _ (a+c),pow_add _ a] at hb
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (t:ℝ))
    linarith only [hb,mul_le_mul_of_nonneg_left hY (by positivity :
      0 ≤ ((sparse t x.1.1 (launch (gap t b) x)).card:ℝ)*(log t)^a*(log t)^(b*4+1))]
  have hI : (I.card:ℝ) ≤ (log t)^(b*4+1) := by
    have hh : I.card ≤ 12000*(cap t b)^4*(2*7) := by
      refine le_trans (card_filter_le ..) ?_
      rw [card_product,card_product,card_range,card_range]
      exact Nat.mul_le_mul_right _ (groups_count ..)
    have h' : (I.card:ℝ) ≤ 12000*(cap t b:ℝ)^4*(2*7) := by exact_mod_cast hh
    have hc := pow_le_pow_left₀ (Nat.cast_nonneg _) hg.2.2 4
    rw [pow_succ,pow_mul]
    linarith only [h',hc,mul_le_mul_of_nonneg_right
      (show 12000*2*7*2^4 ≤ log t by linarith only [hl.h₁]) (pow_nonneg (pow_nonneg hp.le b) 4)]
  have hu : E.card ≤ ∑ x∈I,(sparse t x.1.1 (launch (gap t b) x)).card := card_biUnion_le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (log t)^(b*4+1))
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (pow_nonneg hp.le a))
    (pow_nonneg hp.le (b*4+1))) ?_
  rw [Nat.cast_sum,sum_mul,sum_mul]
  refine le_trans (sum_le_sum hs) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hI (by positivity)
end
end Barycenter.RowsPrime

-- ParentPlant
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def scale (b : ℕ) := (b+1)*2+1
def cost (b : ℕ) := scale b*2+2

structure Plant (t D h b : ℕ) : Prop extends Mesh t D h where
  wide : 2 ≤ h
  high : 100*h ≤ t
  short : 12*(h:ℝ)*(log t)^b ≤ t
  caplo : (log t)^b ≤ (D:ℝ)
  many : ∀ u d r : ℕ, t ≤ u → u+h ≤ 10*t →
    0 < d → (d:ℝ) ≤ (log t)^b → r.Coprime (6*d) →
    (t:ℝ) ≤ ((line u h (6*d) r).card:ℝ)*(log t)^(cost b)

lemma plant_ok (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, Plant t (cap t (b+1)) (gap t (b+1)) b := by
  filter_upwards [large_eventually,good_mesh (b+1),line_many (scale b),
    Twin.slow (scale b+1)] with t hl hg hf hs
  obtain ⟨hm,hd,hd'⟩ := hg
  have ht := hm.ht
  have hh := hm.hh
  have hp : 100 ≤ log t := by linarith only [hl.h₁]
  have hp' : 1 ≤ log t := by linarith
  have hp₀ : 0 < log t := by linarith
  have h₁ : (t:ℝ) ≤ (gap t (b+1):ℝ)*(log t)^(scale b) := by
    have h₂ : (t:ℝ) ≤ 24*(cap t (b+1):ℝ)^2*(gap t (b+1):ℝ) := by exact_mod_cast hm.lo
    have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2
    unfold scale
    rw [pow_succ,pow_mul]
    linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (gap t (b+1))),
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (gap t (b+1):ℝ)*((log t)^(b+1))^2)]
  have h₂ := (pow_le_pow_right₀ hp' (show b ≤ b+1 by omega)).trans hd
  have h₃ : 100 ≤ cap t (b+1) := by
    have h₀ := (pow_le_pow_right₀ hp' (show 1 ≤ b+1 by omega)).trans hd
    rw [pow_one] at h₀
    exact_mod_cast hp.trans h₀
  have h₄ : 100*gap t (b+1) ≤ t :=
    (Nat.mul_le_mul_right _ (show 100 ≤ 12*cap t (b+1)^2 by nlinarith)).trans hm.hi
  refine ⟨hm,?_,h₄,?_,h₂,?_⟩
  · rw [pow_succ] at hs
    have h₀ : (log t) ≤ (gap t (b+1):ℝ) :=
      le_of_mul_le_mul_right (by rw [mul_comm];exact hs.trans h₁) (by positivity : 0 < (log t)^(scale b))
    exact_mod_cast (show (2:ℝ) ≤ (gap t (b+1):ℝ) by linarith)
  · have he : (log t)^b ≤ (cap t (b+1):ℝ)^2 := h₂.trans (by
      exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 12))
      (Nat.cast_nonneg _)).trans (by exact_mod_cast hm.hi)
  intro u d r hu hu' hq hq' hr
  refine hf _ _ _ _ hu hu' h₁ (by omega) ?_ hr
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (b:=(log t)^(b+1)) ?_ (pow_le_pow_right₀ hp' (by unfold scale;omega))
  rw [pow_succ,mul_comm]
  exact mul_le_mul hq' (by linarith) (by positivity) (by positivity)
end
end Barycenter.RowsPrime

-- ParentChoose
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def Neighbor (t b n p d v : ℕ) :=
  v.Prime ∧ Mid n v ∧ v ≠ p ∧ v ≡ p [MOD 6*d] ∧ 4*(Nat.dist v p:ℝ)*(log t)^b ≤ t

lemma choose_key (hm : Plant t D h b) (hn : 8*t ≤ n) (hn' : n < 10*t) (hp : Mid n p)
    (he : e ≤ 1) (hj : j ≤ 6) (hd : 0 < d) (hd' : (d:ℝ) ≤ (log t)^b)
    (hc : p.Coprime (6*d)) (hy : Clean (2*n+2*e) (goal e j p)) :
    ∃ x∈keys t D h (cost b), ∀ z∈launch h x,
      (Triple.box t x.1.1 (2*n+2*e) z ∧ Clean (2*n+2*e) z) ∧
        ∃ v, Neighbor t b n p d v ∧ goal e j v = z := by
  obtain ⟨k,u,hk,hu,hl,hu',H⟩ := parent_mesh hm.ht hn hn' hp he hj hm.wide hm.high
  have hh := hm.hh
  have ht := hm.ht
  have hd₀ := hm.hd
  have hh' : d ≤ D := by exact_mod_cast hd'.trans hm.caplo
  have hr := Nat.mod_lt p (by positivity : 0 < 6*d)
  let r := p%(6*d)
  let x : Key := ((u,d,r,k),e,j)
  have hx : x∈batches t D ×ˢ range 2 ×ˢ range 7 := by
    have hk' : p/h < 200*D^2 := by
      rw [Nat.div_lt_iff_lt_mul hh]
      have := hp.2
      linarith only [this,hn',hm.lo,Nat.zero_le t]
    have h₀ : 1 ≤ D^2 := one_le_pow₀ hd₀
    exact mem_product.mpr ⟨mem_product.mpr ⟨by simpa [x] using hu,mem_product.mpr
      ⟨mem_Icc.mpr ⟨hd,hh'⟩,mem_product.mpr ⟨mem_range.mpr (by change p%(6*d) < 6*D; omega),
        mem_range.mpr (by change k < 1000*D^2;omega)⟩⟩⟩,
      mem_product.mpr ⟨mem_range.mpr (by change e < 2; omega),mem_range.mpr (by change j < 7; omega)⟩⟩
  have hrc : r.Coprime (6*d) := by
    unfold r Nat.Coprime
    rw [←Nat.gcd_rec]
    exact hc.symm
  refine ⟨x,mem_filter.mpr ⟨hx,?_⟩,?_⟩
  · have heq : (launch h x).card = (line (k*h) h (6*d) r).card := by
      change ((line (k*h) h (6*d) r).image (goal e j)).card = _
      apply card_image_of_injOn
      intro i hi j' hj' heq
      have h₁ := (mem_Ioc.mp (mem_filter.mp hi).1).1
      have h₂ := (mem_Ioc.mp (mem_filter.mp hj').1).1
      change goal e j i = goal e j j' at heq
      unfold goal at heq
      omega
    rw [heq]
    exact hm.many _ _ _ hl hu' hd hd' hrc
  intro z hz
  change z ∈ (line (k*h) h (6*d) r).image (goal e j) at hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hp',hv'⟩ := mem_filter.mp hv
  obtain ⟨hb,hv₁,hv₂,hv₃⟩ := H v (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2
  have hv₄ : v ≡ p [MOD 6*d] := hv'.trans (Nat.mod_mod p (6*d))
  have hv₅ : v%3 = p%3 := hv₄.of_dvd (by omega : 3 ∣ 6*d)
  have hv₆ := hp.1
  have hv₇ := hv₁.1
  refine ⟨⟨hb,?_⟩,v,⟨hp',hv₁,?_,hv₄,?_⟩,rfl⟩
  · unfold Clean goal at *
    omega
  · intro hev
    rw [hev,Nat.dist_self] at hv₂
    omega
  have h₁ : 4*(Nat.dist v p:ℝ) ≤ 12*h := by exact_mod_cast (show 4*Nat.dist v p ≤ 12*h by omega)
  exact (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (log_natCast_nonneg _) _)).trans hm.short
end
end Barycenter.RowsPrime

-- ParentSupply
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def PoolP (t b n p d e j : ℕ) :=
  (range n).filter fun v => Neighbor t b n p d v ∧
    ∃ Q : Finset ℕ, (t:ℝ) ≤ 4000000000*(log t)^4*(Q.card:ℝ) ∧
      ∀ q∈Q, ∃ r : ℕ, Pair (2*n+2*e) q ∧ Pair (2*n+2*e) r ∧
        q ≠ r ∧ Mid (2*n+2*e) q ∧ q+r=goal e j v

lemma parent_supply (hm : Plant t D h b) (hn : 8*t ≤ n) (hn' : n < 10*t)
    (hp : Mid n p) (he : e ≤ 1) (hj : j ≤ 6) (hd : 0 < d) (hd' : (d:ℝ) ≤ (log t)^b)
    (hc : p.Coprime (6*d)) (hy : Clean (2*n+2*e) (goal e j p))
    (hx : 2*n+2*e ∉ marked t D h (cost b)) :
    (t:ℝ) ≤ 4000000000*((PoolP t b n p d e j).card:ℝ)*(log t)^(cost b+4) := by
  obtain ⟨x,hi,H⟩ := choose_key hm hn hn' hp he hj hd hd' hc hy
  let Y := launch h x
  let m := 2*n+2*e
  let A := active t x.1.1 m Y
  have ht := hm.ht
  have hs : (Y.card:ℝ)*t ≤ 2000000000*(log t)^4*(∑ y∈Y,hits t x.1.1 m y) := by
    by_contra! h₀
    exact hx (mem_biUnion.mpr ⟨x,hi,mem_filter.mpr ⟨mem_range.mpr (by omega),
      fun y hy => (H y hy).1,h₀⟩⟩)
  have ha : A ⊆ (PoolP t b n p d e j).image (goal e j) := by
    intro z hz
    obtain ⟨hz',hz''⟩ := mem_filter.mp hz
    obtain ⟨⟨hb,_⟩,v,hv,heq⟩ := H z hz'
    have h₁ := hv.2.1.2
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_range.mpr (by omega),hv,
      seats t x.1.1 m z,hz'',?_⟩,heq⟩
    intro q hq
    rw [heq]
    exact ⟨z-q,seats_ok hb hq⟩
  have heq : (A.card:ℝ) ≤ (PoolP t b n p d e j).card :=
    by exact_mod_cast (card_le_card ha).trans card_image_le
  have ha₀ : (Y.card:ℝ) ≤ 4000000000*(log t)^4*((PoolP t b n p d e j).card:ℝ) :=
    (active_count (by omega : 0 < t) hs).trans (mul_le_mul_of_nonneg_left heq (by positivity))
  apply (mem_filter.mp hi).2.trans
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_right ha₀ (pow_nonneg (log_natCast_nonneg t) (cost b))).trans_eq
    (by ring)
end
end Barycenter.RowsPrime

-- ParentProof
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def lostM (t b : ℕ) := marked t (cap t (b+1)) (gap t (b+1)) (cost b)
def lost (t b : ℕ) :=
  (lostM t b).image (fun m => m/2) ∪ (lostM t b).image (fun m => m/2-1)

lemma both_lost (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((lost t b).card:ℝ)*(log t)^a ≤ t := by
  filter_upwards [few_sparse (a+1) (b+1) (cost b),large_eventually] with t h hl
  have hh : (lost t b).card ≤ (lostM t b).card+(lostM t b).card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have hp : 0 < log t := by linarith only [hl.h₁]
  have hx : ((lost t b).card:ℝ) ≤ ((lostM t b).card:ℝ)+(lostM t b).card := by exact_mod_cast hh
  change ((lostM t b).card:ℝ)*(log t)^(a+1) ≤ t at h
  rw [pow_succ] at h
  linarith only [h,mul_le_mul_of_nonneg_right hx (pow_nonneg hp.le a),
    mul_le_mul_of_nonneg_left (show 2 ≤ log t by linarith only [hl.h₁])
      (by positivity : 0 ≤ ((lostM t b).card:ℝ)*(log t)^a)]


theorem parent_rows (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((lost t b).card:ℝ)*(log t)^a ≤ t ∧
    ∀ n : ℕ, 8*t ≤ n → n < 10*t → n∉lost t b →
    ∀ p : ℕ, Mid n p → ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
    let m := 2*n+2*e
    let y := 4*p+2*e+2*j-6
    (m%3=0 ∨ m%3=y%3) → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log t)^b →
      (p.Prime ∨ p.Coprime (6*d)) →
      (t:ℝ) ≤ 4000000000*((PoolP t b n p d e j).card:ℝ)*(log t)^(4*b+12) := by
  filter_upwards [plant_ok b,both_lost a b] with t hm hf
  refine ⟨hf,?_⟩
  intro n hn hn' he p hp e j he' hj m y hc d hd hd' hpr
  have ht := hm.ht
  have hx : m∉lostM t b := by
    intro hx
    apply he
    rcases Nat.eq_zero_or_pos e with hz|hz
    · exact mem_union_left _ (mem_image.mpr ⟨m,hx,by unfold m;omega⟩)
    exact mem_union_right _ (mem_image.mpr ⟨m,hx,by unfold m;omega⟩)
  have h₀ : d ≤ cap t (b+1) := by exact_mod_cast hd'.trans hm.caplo
  have h₁ : 12*d ≤ t := by
    have hm' : d ≤ cap t (b+1)^2 := h₀.trans (Nat.le_self_pow (by decide) _)
    exact (Nat.mul_le_mul_left _ hm').trans ((Nat.le_mul_of_pos_right _ hm.hh).trans hm.hi)
  have h₂ : p.Coprime (6*d) := by
    rcases hpr with h|h
    · have := hp.1
      exact h.coprime_iff_not_dvd.mpr fun hdv => by
        have := Nat.le_of_dvd (by omega : 0 < 6*d) hdv
        omega
    exact h
  rw [show 4*b+12=cost b+4 by unfold cost scale;omega]
  exact parent_supply hm hn hn' hp he' hj hd hd' h₂
    ⟨by omega,by unfold goal; omega,hc⟩ hx
end
end Barycenter.RowsPrime
#print axioms Barycenter.RowsPrime.sw_power
#print axioms Barycenter.RowsPrime.line_many
#print axioms Barycenter.RowsPrime.parent_mesh
#print axioms Barycenter.RowsPrime.sparse_bound
#print axioms Barycenter.RowsPrime.active_count
#print axioms Barycenter.RowsPrime.few_sparse
#print axioms Barycenter.RowsPrime.plant_ok
#print axioms Barycenter.RowsPrime.choose_key
#print axioms Barycenter.RowsPrime.parent_supply
#print axioms Barycenter.RowsPrime.both_lost
#print axioms Barycenter.RowsPrime.parent_rows
