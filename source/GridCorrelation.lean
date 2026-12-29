-- Equivalent finite-grid fourth-moment and large-value conditions.
import PlainCorrelation

-- GBase
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {a r n : ℕ} {G : ℕ → ℝ}


def stock (G : ℕ → ℝ) (x : ZMod N) := (G x.val:ℂ)

def blockWave (u : ℂ) (m : ℕ) (k : ZMod N) :=
  ∑ i∈range m, (u * ZMod.stdAddChar k)^i

lemma grid_freq (G : ℕ → ℝ) (k : ZMod N) :
    cFreq (stock G) k = linearSum G 0 N (ZMod.stdAddChar (-k)) := by
  have hi : (stock G:ZMod N → ℂ) = cyclic G 1 := by funext x; simp [stock,cyclic]
  rw [hi,cyclic_freq,one_mul]

lemma block_cFreq (hm : m ≤ N) (u : ℂ) (k : ZMod N) :
    blockWave u m k =
      cFreq (fun x : ZMod N => if x.val < m then u^x.val else 0) (-k) := by
  rw [blockWave,cFreq,univ_nat]
  let F := fun i : ℕ =>
    (if (i:ZMod N).val < m then u^(i:ZMod N).val else 0) * ZMod.stdAddChar (-((i:ZMod N)*(-k)))
  have hh : ∑ i∈range N,F i = ∑ i∈range m,F i := by
    symm
    apply sum_subset (range_mono hm)
    intro i hi ho
    unfold F
    rw [ZMod.val_natCast_of_lt (mem_range.mp hi),ite_eq_right (mt mem_range.mpr ho),zero_mul]
  refine Eq.trans ?_ hh.symm
  refine sum_congr rfl fun i hi => ?_
  have hv := mem_range.mp hi
  unfold F
  rw [ZMod.val_natCast_of_lt (hv.trans_le hm),ite_eq_left hv,mul_neg,neg_neg,phase_pow,mul_pow]

lemma stock_energy (F : ZMod N → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ∑ k, ‖cFreq F k‖^2 ≤ (N:ℝ)^2 := by
  rw [complex_energy,sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (sum_le_sum (s:=univ) (fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hF x) 2)).trans_eq
      (by rw [one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one])

lemma block_energy (hm : m ≤ N) (hu : ‖u‖=1) :
    ∑ k : ZMod N, ‖blockWave u m k‖^2 ≤ (N:ℝ)^2 := by
  let F := fun x : ZMod N => if x.val < m then u^x.val else 0
  have hF (x : ZMod N) : ‖F x‖ ≤ 1 := by
    unfold F
    split <;> simp [norm_pow,hu]
  have hh := stock_energy F hF
  have hi := Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => ‖cFreq F k‖^2)
  simp_rw [block_cFreq hm]
  exact hi.trans_le hh

lemma mul_energy (A B : ZMod N → ℂ)
    (h₁ : ∑ k, ‖A k‖^2 ≤ (N:ℝ)^2) (h₂ : ∑ k, ‖B k‖^2 ≤ (N:ℝ)^2) :
    ∑ k, ‖A k‖ * ‖B k‖ ≤ (N:ℝ)^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  exact (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖A k‖) (fun k => ‖B k‖)).trans
    (by rw [sq ((N:ℝ)^2)];exact mul_le_mul h₁ h₂ (by positivity) (by positivity))

lemma grid_invert (G : ℕ → ℝ) (hm : m+r ≤ N) (u : ℂ) :
    (N:ℂ) * (∑ i∈range m, ∑ j∈range r, (G (i+j):ℂ) * u^(i+j)) =
      ∑ k : ZMod N, cFreq (stock G) k * (blockWave u m k * blockWave u r k) := by
  simp only [blockWave,mul_sum,sum_mul]
  rw [sum_comm (s:=univ) (t:=range r),sum_comm (s:=range m) (t:=range r)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hv := mem_range.mp hi
  have hw := mem_range.mp hj
  have he : (G (i+j):ℂ) = stock G ((i+j:ℕ):ZMod N) := by
    rw [stock,ZMod.val_natCast_of_lt (by omega)]
  rw [he,←mul_assoc,invert,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [phase_pow,mul_pow,mul_pow,pow_add,pow_add]
  ring

#print axioms grid_invert
#print axioms block_energy
end
end Barycenter.Correlation


-- GConv
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {a r n : ℕ} {G : ℕ → ℝ}


def gridMinor (X N a : ℕ) [NeZero N] (G : ℕ → ℝ) (K : ℝ) :=
  ∀ k : ZMod N, ¬Major X a (ZMod.stdAddChar (-k)) → ‖cFreq (stock G) k‖ ≤ K

lemma either_grid (hx : 0<X) (hl : 2 ≤ log X) (r : ℕ)
    (hu : ‖u‖=1) (hs : ¬Major X (boosted a b) u)
    (h : gridMinor X N a G (X/(log X)^b)) (k : ZMod N) :
    ‖cFreq (stock G) k‖ ≤ X/(log X)^b ∨
    ‖blockWave u r k‖ ≤ X/(log X)^b := by
  have hp : 0 < (X:ℝ)/(log X)^b := by positivity
  have hw : ‖u * ZMod.stdAddChar k‖ = 1 := by rw [norm_mul,hu,phase_norm,one_mul]
  by_cases hd : ‖1 - u * ZMod.stdAddChar k‖ ≤ 2/(X/(log X)^b)
  · left
    apply h k
    intro hm
    have hi := major_move hx hl hw hd hm
    rw [mul_left_comm,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,mul_one] at hi
    exact hs hi
  right
  have he := lt_of_not_ge hd
  have hk : 0 < ‖1-u * ZMod.stdAddChar k‖ := lt_trans (by positivity) he
  apply (mul_le_mul_iff_left₀ hk).mp
  rw [mul_comm ((X:ℝ)/(log X)^b)]
  refine le_trans ?_ ((div_lt_iff₀ hp).mp he).le
  rw [blockWave,norm_sub_rev,←norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,hw,one_pow,norm_one,one_add_one_eq_two])

lemma grid_smooth (hm : m+r ≤ N) (hu : ‖u‖=1) (hk : 0 ≤ K)
    (hg : ∀ x<N, |G x| ≤ 1)
    (he : ∀ k : ZMod N, ‖cFreq (stock G) k‖ ≤ K ∨ ‖blockWave u r k‖ ≤ K) :
    ‖∑ i∈range m, ∑ j∈range r, (G (i+j):ℂ) * u^(i+j)‖ ≤ 2*K*N := by
  have hv := norm_sum_le (univ : Finset (ZMod N))
    (fun k => cFreq (stock G) k * (blockWave u m k * blockWave u r k))
  rw [←grid_invert G hm,norm_mul,Complex.norm_natCast] at hv
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by exact_mod_cast NeZero.pos N)
  refine hv.trans ?_
  simp only [norm_mul]
  have hc (k : ZMod N) (_ : k ∈ univ) :
      ‖cFreq (stock G) k‖*(‖blockWave u m k‖*‖blockWave u r k‖) ≤
      K*(‖blockWave u m k‖*‖blockWave u r k‖) +
      K*(‖cFreq (stock G) k‖*‖blockWave u m k‖) := by
    rcases he k with ht|ht
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
    rw [← mul_assoc,mul_comm _ ‖blockWave u r k‖]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ht (by positivity))
  refine (sum_le_sum hc).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have h₁ := block_energy (by omega : m ≤ N) hu
  have h₂ := block_energy (by omega : r ≤ N) hu
  have h₃ := stock_energy (N:=N) (stock G)
    (fun x => by rw [stock,Complex.norm_real,Real.norm_eq_abs];exact hg _ (ZMod.val_lt x))
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_energy _ _ h₁ h₂) hk)
    (mul_le_mul_of_nonneg_left (mul_energy _ _ h₃ h₁) hk)).trans_eq (by ring)

lemma grid_short (hm : m+r ≤ N) (hu : ‖u‖=1) (hk : 0 ≤ K)
    (hg : ∀ x<N, |G x| ≤ 1)
    (he : ∀ k : ZMod N, ‖cFreq (stock G) k‖ ≤ K ∨ ‖blockWave u r k‖ ≤ K) :
    (r:ℝ)*‖linearSum G 0 m u‖ ≤ 2*K*N + 2*(r:ℝ)^2 := by
  have hv (x : ℕ) (hx : x<N) : ‖(G x:ℂ)*u^x‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,hu,one_pow,mul_one]
    exact hg x hx
  have hh := slide (G:=fun i => (G i:ℂ)*u^i) (by omega : 0+m+r ≤ N) hv zero_le_one
  simp only [zero_add,mul_one] at hh
  have hs := grid_smooth hm hu hk hg he
  simp only [linearSum,zero_add]
  exact hh.trans (add_le_add_left hs _)

#print axioms grid_short
end
end Barycenter.Correlation


-- GPartial
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {a r n : ℕ} {G : ℕ → ℝ}


omit [NeZero N] in
lemma trim (hg : ∀ x<N, |G x| ≤ 1) (hu : ‖u‖=1)
    (hm : m ≤ N) (hr : N ≤ m+r) :
    ‖linearSum G 0 N u‖ ≤ ‖linearSum G 0 m u‖ + r := by
  let F := fun n : ℕ => (G n:ℂ) * u^n
  have he : linearSum G 0 N u = linearSum G 0 m u +
      ∑ i∈range (N-m),F (m+i) := by
    simpa only [linearSum,F,zero_add,Nat.add_sub_of_le hm] using sum_range_add F m (N-m)
  have hh (i : ℕ) (hi : i∈range (N-m)) : ‖F (m+i)‖ ≤ 1 := by
    have := mem_range.mp hi
    rw [show F (m+i)=(G (m+i):ℂ)*u^(m+i) by rfl,norm_mul,norm_pow,hu,one_pow,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact hg _ (by omega)
  have hs : ‖∑ i∈range (N-m),F (m+i)‖ ≤ (r:ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_range,mul_one]
    exact_mod_cast (show N-m ≤ r by omega)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_right hs _)

lemma partial_grid [NeZero (10*X)]
    (hx : 0<X) (hl : 2 ≤ log X) (hv : (log X)^(b+4) ≤ X)
    (hg : ∀ x<10*X, |G x| ≤ 1) (hu : ‖u‖=1)
    (hs : ¬Major X (boosted a (stepLog b)) u)
    (h : gridMinor X (10*X) a G (X/(log X)^(stepLog b))) (hm : m ≤ 10*X) :
    ‖linearSum G 0 m u‖ ≤ 43*X/(log X)^(b+4) := by
  have ht : 1 ≤ (log X)^(b+4) := one_le_pow₀ (by linarith)
  obtain ⟨r,hr,hr',h₁,h₂⟩ := select_r ht hv
  have he := grid_short (by omega : m-r+r ≤ 10*X) hu (by positivity : 0 ≤ (X:ℝ)/(log X)^(stepLog b))
    hg (either_grid hx hl r hu hs h)
  rw [stepLog,mul_comm (2:ℕ),pow_mul,Nat.cast_mul,Nat.cast_ofNat] at he
  have hi := interval_scale (by positivity) (by positivity) ht h₁ h₂ he
  have hh := trim (fun x h => hg x (h.trans_le hm)) hu
    (by omega : m-r ≤ m) (by omega : m ≤ m-r+r)
  have ht' : (r:ℝ) ≤ X/(log X)^(b+4) := (le_div_iff₀ (by positivity)).mpr h₁
  exact hh.trans ((add_le_add hi ht').trans_eq (by ring))

lemma grid_continuum [NeZero (10*X)]
    (hx : 0<X) (hl : 1000000 ≤ log X) (hv : (log X)^(b+4) ≤ X)
    (hg : ∀ x<10*X, |G x| ≤ 1)
    (h : gridMinor X (10*X) a G (X/(log X)^(stepLog b))) :
    FourierMinor X (10*X) (boosted a (stepLog b)) G (X/(log X)^b) := by
  intro u hu hs
  refine (partial_grid hx (by linarith) hv hg hu hs h le_rfl).trans ?_
  have hp : 0 < log X := by linarith
  rw [pow_add _ b 4]
  field_simp
  exact (by linarith : 43 ≤ log X).trans (le_self_pow₀ (by linarith) (by decide))

#print axioms grid_continuum
end
end Barycenter.Correlation


-- GMoment
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {a r n : ℕ} {G : ℕ → ℝ}


def lags (X : ℕ) := (range (4*(X/64))).filter (fun h => 0<h ∧ 2 ∣ h)

def minorGrid (N X a : ℕ) [NeZero N] :=
  (univ : Finset (ZMod N)).filter (fun k => ¬Major X a (ZMod.stdAddChar (-k)))

def pairsGrid (N X a : ℕ) [NeZero N] := lags X ×ˢ minorGrid N X a

def height (r : ℕ × ZMod N) := ‖cFreq (stock (delta indicator r.1)) r.2‖

def fourthGrid (N X a : ℕ) [NeZero N] :=
  ∑ r∈pairsGrid N X a, (height r)^4

def peaks (N X b a : ℕ) [NeZero N] :=
  (pairsGrid N X a).filter (fun r => (X:ℝ)/(log X)^b < height r)

def FourthTest (X b a : ℕ) : Prop :=
  ∃ hn : 0 < 10*X, let _ : NeZero (10*X) := ⟨hn.ne'⟩
  fourthGrid (10*X) X a ≤ (X:ℝ)^5/(log X)^b

def PeakTest (X b a : ℕ) : Prop :=
  ∃ hn : 0 < 10*X, let _ : NeZero (10*X) := ⟨hn.ne'⟩
  ((peaks (10*X) X b a).card:ℝ) ≤ X/(log X)^b

def FourthCancellation : Prop := ∀ b : ℕ, ∃ a : ℕ, ∀ᶠ X : ℕ in atTop, FourthTest X b a

def PeakCancellation : Prop := ∀ b : ℕ, ∃ a : ℕ, ∀ᶠ X : ℕ in atTop, PeakTest X b a

lemma peaks_bound (X b a : ℕ) :
    ((peaks N X b a).card:ℝ) * ((X:ℝ)/(log X)^b)^4 ≤ fourthGrid N X a := by
  rw [←nsmul_eq_mul,←sum_const]
  have hp := log_natCast_nonneg X
  have ht : 0 ≤ (X:ℝ)/(log X)^b := by positivity
  refine (sum_le_sum (fun r hr => pow_le_pow_left₀ ht (mem_filter.mp hr).2.le 4)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem peak_of_fourth (hs : FourthCancellation) : PeakCancellation := by
  intro b
  obtain ⟨a,ha⟩ := hs (5*b)
  refine ⟨a,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,hg.eventually_ge_atTop 1] with X h hl
  obtain ⟨hn,ht⟩ := h
  let _ : NeZero (10*X) := ⟨hn.ne'⟩
  refine ⟨hn,?_⟩
  change 1 ≤ log X at hl
  have hx : 0<X := by omega
  have hp : 0 < (X:ℝ)/(log X)^b := by positivity
  apply (mul_le_mul_iff_left₀ (pow_pos hp 4)).mp
  refine ((peaks_bound X b a).trans ht).trans_eq ?_
  rw [mul_comm (5:ℕ),pow_mul]
  ring

lemma row_bound {S : Finset (ZMod N)} (h : ℕ) (K : ℝ)
    (ht : ∀ k∈S, height (h,k) ≤ K) :
    ∑ k∈S, (height (h,k))^4 ≤ K^2 * (N:ℝ)^2 := by
  have hf (x : ZMod N) : ‖stock (delta indicator h) x‖ ≤ 1 := by
    rw [stock,Complex.norm_real,Real.norm_eq_abs]
    exact ind_cap _ _
  have hi (k : ZMod N) (hk : k∈S) : (height (h,k))^4 ≤
      K^2 * ‖cFreq (stock (delta indicator h)) k‖^2 := by
    rw [show 4=2+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ht k hk) 2) (sq_nonneg _)
  refine (sum_le_sum hi).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (stock_energy _ hf)) (sq_nonneg _)

lemma height_trivial (r : ℕ × ZMod N) : height r ≤ (N:ℝ) := by
  unfold height cFreq
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,phase_norm,mul_one,stock,Complex.norm_real,Real.norm_eq_abs]
  exact (sum_le_sum (s:=univ) (fun _ _ => ind_cap _ _)).trans_eq
    (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one])

#print axioms peak_of_fourth
#print axioms row_bound
end
end Barycenter.Correlation


-- GPairs
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {a r n : ℕ} {G : ℕ → ℝ}


lemma aggregate {E : Finset ℕ} (ht : ∀ h∈lags X, h∉E → ∀ k∈minorGrid N X a, height (h,k) ≤ K) :
    fourthGrid N X a ≤ X*K^2*(N:ℝ)^2 + E.card*(N:ℝ)^4 := by
  have hb (h : ℕ) (hh : h∈lags X) :
      (∑ k∈minorGrid N X a, (height (h,k))^4) ≤
      K^2 * (N:ℝ)^2 + (if h∈E then (N:ℝ)^4 else 0) := by
    split
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      exact (row_bound h (N:ℝ) (fun k _ => height_trivial (h,k))).trans_eq (by ring)
    next hi =>
      rw [add_zero]
      exact row_bound h K (ht h hh hi)
  have hl : (lags X).card ≤ X :=
    (card_le_card (filter_subset _ _)).trans ((card_range _).trans_le (by omega))
  have hc : ((lags X).filter fun h => h∈E).card ≤ E.card :=
    card_le_card fun _ hu => (mem_filter.mp hu).2
  rw [fourthGrid,pairsGrid,sum_product]
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (sq_nonneg _)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

lemma aggregate_scale (hx : 0<X) (hl : 1000000 ≤ log X) (b : ℕ) :
    X*((X:ℝ)/(log X)^(b+1))^2*((10*X:ℕ):ℝ)^2 +
      (X:ℝ)/(log X)^(b+1)*((10*X:ℕ):ℝ)^4 ≤ (X:ℝ)^5/(log X)^b := by
  have hp : 0 < log X := by linarith
  have hh : (X:ℝ)/(log X)^(b+1) ≤ X :=
    div_le_self (by positivity) (one_le_pow₀ (by linarith))
  have hv : 0 ≤ (X:ℝ)/(log X)^(b+1) := by positivity
  rw [sq ((X:ℝ)/(log X)^(b+1))]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hv) (Nat.cast_nonneg _))
    (sq_nonneg _)) _).trans ?_
  rw [pow_succ (log X) b]
  push_cast
  field_simp
  linarith

lemma plain_fourth (hx : 0<X) (hl : 1000000 ≤ log X)
    (hs : PlainTest X (b+1) a) : FourthTest X b a := by
  have hn : 0 < 10*X := by omega
  let _ : NeZero (10*X) := ⟨hn.ne'⟩
  obtain ⟨E,hE,he⟩ := hs
  have hh (h : ℕ) (hh : h∈lags X) (hi : h∉E) (k : ZMod (10*X))
      (hk : k∈minorGrid _ X a) : height (h,k) ≤ (X:ℝ)/(log X)^(b+1) := by
    obtain ⟨hw,hn',hd⟩ := mem_filter.mp hh
    rw [height,grid_freq]
    exact he h (mem_range.mp hw) hn' hd hi _ (phase_norm _) (mem_filter.mp hk).2
  refine ⟨hn,(aggregate hh).trans ?_⟩
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hE (by positivity)) _).trans
    (aggregate_scale hx hl b)

theorem fourth_of_plain (hs : PlainCancellation) : FourthCancellation := by
  intro b
  obtain ⟨a,ha⟩ := hs (b+1)
  refine ⟨a,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,eventually_ge_atTop (1:ℕ),hg.eventually_ge_atTop 1000000]
    with X h hx hl
  exact plain_fourth hx hl h

#print axioms fourth_of_plain
end
end Barycenter.Correlation


-- GPeaks
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h d c t m : ℕ} {α β : ℝ}

variable {a r n : ℕ} {G : ℕ → ℝ}


lemma peak_plain (hx : 0<X) (hl : 1000000 ≤ log X) (hv : (log X)^(b+4) ≤ X)
    (hs : PeakTest X (stepLog b) a) : PlainTest X b (boosted a (stepLog b)) := by
  obtain ⟨hn,hE⟩ := hs
  let _ : NeZero (10*X) := ⟨hn.ne'⟩
  let E := (peaks (10*X) X (stepLog b) a).image Prod.fst
  refine ⟨E,?_,?_⟩
  · have hi : (E.card:ℝ) ≤ (peaks (10*X) X (stepLog b) a).card := by
      exact_mod_cast (card_image_le (s:=peaks (10*X) X (stepLog b) a) (f:=Prod.fst))
    exact (hi.trans hE).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith) (by unfold stepLog;omega)))
  intro h hh h₀ hd he
  refine grid_continuum hx hl hv (fun i _ => ind_cap h i) ?_
  intro k hk
  by_contra! hu
  exact he (mem_image.mpr ⟨(h,k),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hh,h₀,hd⟩,mem_filter.mpr ⟨mem_univ _,hk⟩⟩,hu⟩,rfl⟩)

theorem plain_of_peak (hs : PeakCancellation) : PlainCancellation := by
  intro b
  obtain ⟨a,ha⟩ := hs (stepLog b)
  refine ⟨boosted a (stepLog b),?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,log_room b,eventually_ge_atTop (1:ℕ),hg.eventually_ge_atTop 1000000]
    with X h hv hx hl
  exact peak_plain hx hl hv h

theorem fourth_iff_plain : FourthCancellation ↔ PlainCancellation :=
  ⟨fun h => plain_of_peak (peak_of_fourth h),fourth_of_plain⟩

theorem peak_iff_plain : PeakCancellation ↔ PlainCancellation :=
  ⟨plain_of_peak,fun h => peak_of_fourth (fourth_of_plain h)⟩

theorem dyadic_of_fourth (hs : FourthCancellation) : DyadicUniformity :=
  dyadic_of_plain (fourth_iff_plain.mp hs)

theorem dyadic_of_peak (hs : PeakCancellation) : DyadicUniformity :=
  dyadic_of_plain (plain_of_peak hs)

#print axioms fourth_iff_plain
#print axioms peak_iff_plain
#print axioms dyadic_of_fourth
#print axioms dyadic_of_peak
end
end Barycenter.Correlation

namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}
open BaryAverage PairWindow.Mean

theorem fourth_rows (h : FourthCancellation) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) :=
  quantitative_rows (dyadic_of_fourth h) a b

theorem fourth_third (h : FourthCancellation) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) :=
  one_third (dyadic_of_fourth h)

#print axioms fourth_rows
#print axioms fourth_third
end
end Barycenter.Correlation
