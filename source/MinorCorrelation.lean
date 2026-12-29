-- Unconditional major arcs and conditional minor-arc transfer for prime pairs.
import PureCorrelation

-- MNorm
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}


lemma complex_energy (F : ZMod N → ℂ) :
    ∑ k, ‖cFreq F k‖^2 = (N:ℝ) * ∑ x, ‖F x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  conv_lhs =>
    arg 2
    ext k
    rhs
    rw [cFreq,map_sum]
  simp only [mul_sum,map_mul,phase_neg,neg_neg]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = (∑ k, cFreq F k * ZMod.stdAddChar (x*k)) * conj (F x) := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by rw [←invert,mul_assoc]

def shifted (F : ZMod N → ℂ) (g : ZMod N → ℝ) (h : ZMod N) :=
  ∑ x, F x * (g (x+h) : ℂ)

lemma shifted_freq (F : ZMod N → ℂ) (g : ZMod N → ℝ) (k : ZMod N) :
    cFreq (shifted F g) k = cFreq F (-k) * freq g (-k) := by
  unfold cFreq shifted freq
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft x)
    (fun y : ZMod N => F x * ZMod.stdAddChar (-(x * -k)) * ((g y:ℂ)*ZMod.stdAddChar (y * -k))))
  refine sum_congr rfl fun h _ => ?_
  simp only [Equiv.coe_addLeft,mul_neg,neg_neg]
  rw [mul_assoc (F x) (ZMod.stdAddChar (x*k)),mul_left_comm (ZMod.stdAddChar (x*k)),← AddChar.map_add_eq_mul,
    show x*k + -((x+h)*k)= -(h*k) by ring]
  ring

lemma variance (F : ZMod N → ℂ) (hg : ∀ k, ‖freq g k‖ ≤ K) :
    ∑ h, ‖shifted F g h‖^2 ≤ K^2 * ∑ x, ‖F x‖^2 := by
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < N by exact_mod_cast NeZero.pos N)).mp
  rw [←complex_energy,mul_left_comm,←complex_energy]
  have hi : ∑ k, ‖cFreq F k‖^2 = ∑ k, ‖cFreq F (-k)‖^2 :=
    (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => ‖cFreq F k‖^2)).symm
  rw [hi,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [shifted_freq,norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg _) _) (sq_nonneg _)

#print axioms complex_energy
#print axioms variance
end
end Barycenter.Correlation


-- MVariance
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple
variable {X z b k h : ℕ}

def modulate (X z : ℕ) (u : ℂ) (x : Arena X) :=
  if x.val < 10*X then (mob z x.val : ℂ) * u^x.val else 0

lemma modulate_sum (z : ℕ) (hh : h<X) (u : ℂ) :
    shifted (modulate X z u) (embed X (mob z)) (h:Arena X) =
      linearSum (delta (mob z) h) 0 (10*X) u := by
  rw [shifted,univ_nat,linearSum]
  let F := fun i : ℕ =>
    modulate X z u (i:Arena X) * (embed X (mob z) ((i:Arena X)+h):ℂ)
  have hs : ∑ i∈range (32*X+1), F i = ∑ i∈range (10*X), F i := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi ho
    have hv := mem_range.mp hi
    have hw := mt mem_range.mpr ho
    unfold F modulate
    rw [ZMod.val_natCast_of_lt hv,ite_eq_right hw,zero_mul]
  refine hs.trans (sum_congr rfl fun i hi => ?_)
  have hv := mem_range.mp hi
  unfold F modulate embed
  rw [ZMod.val_natCast_of_lt (by omega : i<32*X+1),ite_eq_left hv,zero_add,
    ← Nat.cast_add,ZMod.val_natCast_of_lt (by omega : i+h<32*X+1),ite_eq_left (by omega),
    delta,Complex.ofReal_mul]
  ring

lemma modulate_energy (hx : 16 ≤ X) (hg : gain z ≤ 2*log X) (hu : ‖u‖=1) :
    ∑ x, ‖modulate X z u x‖^2 ≤ ((32*X+1:ℕ):ℝ)*(2*log X)^2 := by
  have hh (x : Arena X) (_ : x∈univ) : ‖modulate X z u x‖^2 ≤ (2*log X)^2 := by
    unfold modulate
    split
    next hi =>
      rw [norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (mob_upto hx hg (by omega)) _
    rw [norm_zero,zero_pow (by decide : 2≠0)]
    exact sq_nonneg _
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul])

lemma wave_variance (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hg : gain z ≤ 2*log X)
    (hf : ∀ j : Arena X, ‖freq (embed X (mob z)) j‖ ≤ (log X)^3*X/(log X)^(precision b))
    (hu : ‖u‖=1) :
    ∑ h∈range X, ‖linearSum (delta (mob z) h) 0 (10*X) u‖^2 ≤
      (log X)^11*(X:ℝ)^3 / ((log X)^(precision b))^2 := by
  let F := shifted (modulate X z u) (embed X (mob z))
  have he : ∑ h∈range X, ‖linearSum (delta (mob z) h) 0 (10*X) u‖^2 =
      ∑ h∈range X, ‖F h‖^2 := by
    refine sum_congr rfl fun h hh => ?_
    rw [←modulate_sum z (mem_range.mp hh)]
  have hh : ∑ h∈range X, ‖F h‖^2 ≤ ∑ h, ‖F h‖^2 := by
    have hi : Set.InjOn (fun h : ℕ => (h:Arena X)) (↑(range X):Set ℕ) := by
      intro a ha b hb hab
      have hm := congrArg ZMod.val hab
      have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      rwa [ZMod.val_natCast_of_lt (by omega : a<32*X+1),ZMod.val_natCast_of_lt (by omega : b<32*X+1)] at hm
    rw [←sum_image (f:=fun h => ‖F h‖^2) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [he]
  refine (hh.trans (variance _ hf)).trans ?_
  refine (mul_le_mul_of_nonneg_left (modulate_energy hx hg hu) (sq_nonneg _)).trans ?_
  have hp : 0 < log X := by linarith
  have hn : ((32*X+1:ℕ):ℝ) ≤ log X*X := by
    have h₁ : (16:ℝ) ≤ X := by exact_mod_cast hx
    push_cast
    nlinarith
  have hm : 2*log X ≤ (log X)^2 := by nlinarith
  calc
    _ ≤ ((log X)^3*X/(log X)^(precision b))^2 * (log X*X*((log X)^2)^2) := by gcongr
    _ = _ := by ring

#print axioms wave_variance
end
end Barycenter.Correlation


-- MNet
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple
variable {X z b k h : ℕ} {U : Finset ℂ}

def tiny (X b : ℕ) := (X:ℝ) / (((log X)^b)^2 * log X)
def netSize (X b : ℕ) := ((log X)^b)^12 * (log X)^58

def badTone (X z b : ℕ) (u : ℂ) :=
  (range X).filter (fun h => tiny X b < ‖linearSum (delta (mob z) h) 0 (10*X) u‖)

lemma bad_tone_bound (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hg : gain z ≤ 2*log X)
    (hf : ∀ j : Arena X, ‖freq (embed X (mob z)) j‖ ≤ (log X)^3*X/(log X)^(precision b))
    (hu : ‖u‖=1) :
    ((badTone X z b u).card:ℝ) ≤ tiny X b / netSize X b := by
  have hp : 0 < log X := by linarith
  have ht : 0 < tiny X b := by unfold tiny; positivity
  apply (mul_le_mul_iff_left₀ (pow_pos ht 2)).mp
  have hh : ((badTone X z b u).card:ℝ)*(tiny X b)^2 ≤
      ∑ h∈range X, ‖linearSum (delta (mob z) h) 0 (10*X) u‖^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (fun h hh => pow_le_pow_left₀ ht.le (mem_filter.mp hh).2.le 2)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  refine (hh.trans (wave_variance hx hl hg hf hu)).trans_eq ?_
  unfold tiny netSize precision
  rw [pow_add (log X) (9*b),pow_mul (log X) 9]
  field_simp
  ring

lemma union_budget (Y : Finset ℂ) (F : ℂ → Finset ℕ)
    (hk : 0 < K) (hl : 0 ≤ L) (hc : (Y.card:ℝ) ≤ K)
    (hf : ∀ u∈Y, ((F u).card:ℝ) ≤ L/K) :
    ((Y.biUnion F).card:ℝ) ≤ L := by
  have hi : ((Y.biUnion F).card:ℝ) ≤ ∑ u∈Y, ((F u).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  refine (hi.trans (sum_le_sum hf)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L/K)).trans_eq
    (by rw [mul_div_cancel₀ _ hk.ne'])

def NetSmall (X z b : ℕ) (U : Finset ℂ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ tiny X b ∧
    ∀ h < X, h∉E → ∀ u∈U, ‖linearSum (delta (mob z) h) 0 (10*X) u‖ ≤ tiny X b

theorem net_uniform (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z k, Level (16*X) z k (precision b) →
    ∀ U : Finset ℂ, (U.card:ℝ) ≤ netSize X b → (∀ u∈U, ‖u‖=1) → NetSmall X z b U := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (16:ℕ),hlog.eventually_ge_atTop 1000000,
    precise_wave (precision b)] with X hx hl hu
  change 1000000 ≤ log X at hl
  intro z k h U hc hs
  obtain ⟨hg,hf⟩ := hu z k h
  refine ⟨U.biUnion (badTone X z b),?_,?_⟩
  · exact union_budget _ _ (by unfold netSize;positivity) (by unfold tiny; positivity) hc
      (fun u hm => bad_tone_bound hx hl hg hf (hs u hm))
  intro h hh he u hm
  exact le_of_not_gt fun ht => he (mem_biUnion.mpr ⟨u,hm,mem_filter.mpr ⟨mem_range.mpr hh,ht⟩⟩)

#print axioms net_uniform
end
end Barycenter.Correlation


-- MArc
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open AnalyticNumberTheory.AdditiveNumberTheory
variable {X z b k h : ℕ} {α β : ℝ}

def Major (X b : ℕ) (u : ℂ) :=
  ∃ a q : ℕ, 1 ≤ q ∧ a < q ∧ (q:ℝ) ≤ (log X)^b ∧
    ∃ β : ℝ, |β| ≤ (log X)^b/X ∧ u = e ((a:ℝ)/q + β)

def mesh (X b : ℕ) := (X:ℝ) * ((log X)^b)^2 * (log X)^4
def points (X b : ℕ) := range (⌊(log X)^b⌋₊ + 1)
def offsets (X b : ℕ) := range (⌊2*((log X)^b)^3 * (log X)^4⌋₊ + 1)
def move (X b i : ℕ) := -(log X)^b/X + i / mesh X b

def majorNet (X b : ℕ) :=
  ((points X b ×ˢ points X b) ×ˢ offsets X b).image
    (fun r => e ((r.1.1:ℝ)/r.1.2 + move X b r.2))

lemma arc_unit (hu : u∈majorNet X b) : ‖u‖=1 := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp hu
  exact norm_e _

lemma arc_size (hl : 1000000 ≤ log X) (b : ℕ) :
    ((majorNet X b).card:ℝ) ≤ netSize X b := by
  have hv : 1 ≤ log X := by linarith
  let T := (log X)^b
  have ht : 1 ≤ T := one_le_pow₀ hv
  have hc : ((points X b).card:ℝ) ≤ 2*T := by
    rw [points,card_range]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ T)]
  have hd : ((offsets X b).card:ℝ) ≤ 3*T^3*(log X)^4 := by
    rw [offsets,card_range]
    push_cast
    have hj : 1 ≤ T^3 * (log X)^4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ hv)
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*T^3*(log X)^4)]
  have he : ((majorNet X b).card:ℝ) ≤
      ((points X b).card:ℝ) * (points X b).card * (offsets X b).card := by
    norm_cast
    rw [← card_product,← card_product]
    exact card_image_le
  calc
    _ ≤ (2*T)*(2*T)*(3*T^3*(log X)^4) := he.trans (by gcongr)
    _ = T^5 * (12*(log X)^4) := by ring
    _ ≤ T^12 * (log X)^58 := by
      have hs : 12*(log X)^4 ≤ (log X)^58 := by
        rw [show 58=54+4 by rfl,pow_add]
        exact mul_le_mul_of_nonneg_right
          ((by linarith : 12 ≤ log X).trans (le_self_pow₀ hv (by decide))) (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ ht (by decide)) hs (by positivity) (by positivity)

lemma mesh_close (hx : 0<X) (hl : 0 < log X) (hb : |β| ≤ (log X)^b / X) :
    ∃ i∈offsets X b, |β - move X b i| ≤ 1 / mesh X b := by
  have hm : 0 < mesh X b := by unfold mesh; positivity
  let V := (β + (log X)^b / X) * mesh X b
  have h₁ : 0 ≤ V := mul_nonneg (by linarith [(abs_le.mp hb).1]) hm.le
  have h₂ : V ≤ 2*((log X)^b)^3 * (log X)^4 := by
    have hi := mul_le_mul_of_nonneg_right (abs_le.mp hb).2 hm.le
    unfold V
    unfold mesh at hi ⊢
    have he : (log X)^b / X * ((X:ℝ)*((log X)^b)^2*(log X)^4) =
        ((log X)^b)^3*(log X)^4 := by field_simp
    linarith only [hi,he]
  refine ⟨⌊V⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono h₂)),?_⟩
  have hi := Nat.floor_le h₁
  have hj := Nat.lt_floor_add_one V
  unfold V at hi hj
  rw [move,show β - (-(log X)^b/X + (⌊V⌋₊:ℝ)/mesh X b) =
    β + (log X)^b / X - (⌊V⌋₊:ℝ)/mesh X b by ring]
  rw [abs_le]
  constructor
  · have he : (⌊V⌋₊:ℝ)/mesh X b ≤ β+(log X)^b/X := (div_le_iff₀ hm).mpr hi
    linarith [show 0 ≤ 1/mesh X b by positivity]
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hm]
  linarith only [hj]

lemma arc_mesh (hx : 0<X) (hl : 0 < log X) (hu : Major X b u) :
    ∃ α β : ℝ, u = e α ∧ e β ∈ majorNet X b ∧ |α-β| ≤ 1/mesh X b := by
  obtain ⟨a,q,_,ha,hq,β,hb,rfl⟩ := hu
  obtain ⟨i,hi,hc⟩ := mesh_close hx hl hb
  have hs : q∈points X b := mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq))
  have ht : a∈points X b := mem_range.mpr (ha.trans (mem_range.mp hs))
  refine ⟨_,(a:ℝ)/q+move X b i,rfl,?_,?_⟩
  · exact mem_image.mpr ⟨((a,q),i),mem_product.mpr ⟨mem_product.mpr ⟨ht,hs⟩,hi⟩,rfl⟩
  rwa [add_sub_add_left_eq_sub]

#print axioms arc_size
#print axioms arc_mesh
end
end Barycenter.Correlation


-- MLips
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open AnalyticNumberTheory.AdditiveNumberTheory Barycenter.Triple
variable {X z b k h : ℕ} {α β : ℝ}

lemma e_lipschitz (α β : ℝ) : ‖e α - e β‖ ≤ 8*|α-β| := by
  have hstep : ‖e (α-β) - 1‖ ≤ 2 * Real.pi * |α-β| := by
    have hphase : e (α-β) = Complex.exp (Complex.I * ((2 * Real.pi * (α-β) : ℝ) : ℂ)) := by
      unfold e
      congr 1
      push_cast
      ring
    rw [hphase]
    simpa [Real.norm_eq_abs,abs_mul,abs_of_nonneg Real.pi_nonneg] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (α-β))
  have he : e α - e β = e β * (e (α-β)-1) := by
    rw [mul_sub,mul_one,← e_add,show β+(α-β)=α by ring]
  rw [he,norm_mul,norm_e,one_mul]
  exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))

lemma phase_lipschitz (α β : ℝ) (n : ℕ) :
    ‖e α ^ n - e β ^ n‖ ≤ 8*|α-β| * n := by
  rw [e_pow,e_pow]
  exact (e_lipschitz _ _).trans_eq (by rw [←sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),mul_assoc])

lemma close_mesh (hx : 16 ≤ X) (hl : 1000000 ≤ log X) (hg : gain z ≤ 2*log X)
    (hh : h<X) (hc : |α-β| ≤ 1/mesh X b) :
    ‖linearSum (delta (mob z) h) 0 (10*X) (e α) -
      linearSum (delta (mob z) h) 0 (10*X) (e β)‖ ≤ tiny X b := by
  have hp : 0 < log X := by linarith
  have hm : 0 < mesh X b := by unfold mesh; positivity
  unfold linearSum
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [zero_add,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hi (i : ℕ) (hu : i∈range (10*X)) :
      |delta (mob z) h i| * ‖e α^i - e β^i‖ ≤ (2*log X)^2 * (8*(1/mesh X b)*(10*X:ℕ)) := by
    have hs := mem_range.mp hu
    have hd : |delta (mob z) h i| ≤ (2*log X)^2 := by
      rw [delta,abs_mul,sq]
      exact mul_le_mul (mob_upto hx hg (by omega)) (mob_upto hx hg (by omega))
        (abs_nonneg _) (by positivity)
    refine mul_le_mul hd ((phase_lipschitz α β i).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  unfold tiny mesh
  push_cast
  field_simp
  linarith

lemma double_room (hx : 128 ≤ X) (hl : 1000000 ≤ log X) (b : ℕ) :
    tiny X b + tiny X b ≤ widthCost X b/4 := by
  have h : (X:ℝ) ≤ 128*((X/64:ℕ):ℝ) := by exact_mod_cast (show X≤128*(X/64) by omega)
  have hp : 0 < log X := by linarith
  unfold widthCost tiny
  rw [←two_mul]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (X/64))]

def MajorBound (X z b : ℕ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ tiny X b ∧
    ∀ h<X, h∉E → ∀ u : ℂ, Major X b u →
      ‖linearSum (delta (mob z) h) 0 (10*X) u‖ ≤ tiny X b + tiny X b

theorem major_uniform (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z k, Level (16*X) z k (precision b) → MajorBound X z b := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (16:ℕ),hlog.eventually_ge_atTop 1000000,
    precise_wave (precision b),net_uniform b] with X hx hl hg hu
  change 1000000 ≤ log X at hl
  intro z k h
  obtain ⟨E,hE,he⟩ := hu z k h (majorNet X b) (arc_size hl b) (fun _ hv => arc_unit hv)
  refine ⟨E,hE,fun d hd hm u hv => ?_⟩
  obtain ⟨α,β,rfl,hβ,hc⟩ := arc_mesh (by omega) (by linarith) hv
  have hi := close_mesh hx hl (hg z k h).1 hd hc
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hi (he d hd hm _ hβ))

#print axioms major_uniform
end
end Barycenter.Correlation


-- MMinor
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.Triple
variable {X z b k h : ℕ}

def MinorTest (z X b : ℕ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ widthCost X b/4 ∧
    ∀ h < 4*(X/64), 0 < h → 2 ∣ h → h∉E → ∀ u : ℂ, ‖u‖=1 → ¬Major X b u →
      ‖linearSum (primePair z h) 0 (10*X) u‖ ≤ widthCost X b/4

def MinorPrimeGap : Prop :=
  ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z k : ℕ, Level (16*X) z k (precision b) ∧ MinorTest z X b

lemma tiny_event (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ tiny X b ∧ tiny X b + tiny X b ≤ widthCost X b/4 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (128:ℕ),hlog.eventually_ge_atTop 1000000,
    log_event b] with X hx hl hv
  change 1000000 ≤ log X at hl
  have hp : 0 < log X := by linarith
  refine ⟨?_,double_room hx hl b⟩
  rw [tiny,le_div_iff₀ (by positivity),one_mul,←pow_mul,←pow_succ]
  exact (pow_le_pow_right₀ (by linarith : 1 ≤ log X) (by omega : b*2+1 ≤ 8*b+13)).trans
    (hv.trans (by exact_mod_cast (show X/64 ≤ X by omega)))

lemma lift_minor (hx : 11 ≤ X) (hz : 2 ≤ z) (hw : 76*Real.sqrt X*(log X)^2 ≤ widthCost X b/4)
    (ht : 1 ≤ tiny X b ∧ tiny X b + tiny X b ≤ widthCost X b/4)
    (hm : MajorBound X z b) (hc : ControlledCross z X b) (hs : MinorTest z X b) :
    ∃ E : Finset ℕ, Long (mob z) X (X/64) ((log X)^b) E := by
  obtain ⟨R,hR,hr⟩ := hm
  obtain ⟨S,hS,hs'⟩ := hs
  obtain ⟨T,hT,ht'⟩ := two_cross hc
  let E := insert 0 R ∪ S ∪ T
  refine ⟨E,?_,?_⟩
  · have hi : (E.card:ℝ) ≤ (R.card:ℝ)+1+S.card+T.card := by
      norm_cast
      exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_insert_le _ _) _)) _)
    change (E.card:ℝ) ≤ widthCost X b
    linarith only [hi,hR,hS,hT,ht.1,ht.2]
  intro h hh he u hu
  have hh' : h<X := by omega
  simp only [E,mem_union,mem_insert,not_or] at he
  change ‖linearSum (delta (mob z) h) 0 (10*X) u‖ ≤ widthCost X b
  by_cases hj : Major X b u
  · exact (hr h hh' he.1.1.2 u hj).trans (by linarith only [ht.1,ht.2])
  have hv : ‖linearSum (primePair z h) 0 (10*X) u‖ ≤ widthCost X b/4 := by
    by_cases hd : 2 ∣ h
    · exact hs' h hh (Nat.pos_of_ne_zero he.1.1.1) hd he.1.2 u hu hj
    refine (odd_sum_cost hx hz hd hh'.le hu).trans ?_
    linarith only [hw,show 0 ≤ Real.sqrt X*(log X)^2 by positivity]
  have hi := pair_sum_cost (z:=z) hx hh'.le hu
  have hj' : ‖linearSum (pair z h) 0 (10*X) u‖ ≤ widthCost X b/2 := by
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add hi hv).trans ?_)
    linarith only [hw,show 0 ≤ Real.sqrt X*(log X)^2 by positivity]
  obtain ⟨h₁,h₂⟩ := ht' h hh' he.2 u hu
  rw [split_pair]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add hj' h₁)) h₂).trans_eq (by ring)

theorem mangoldt_of_minor (hs : MinorPrimeGap) : MangoldtShifted := by
  intro b
  filter_upwards [hs b,cross_level b,major_uniform b,tiny_event b,width_event b,
    eventually_ge_atTop (11:ℕ)] with X h hc hm ht hw hx
  obtain ⟨z,k,hk,hp⟩ := h
  obtain ⟨hz,hd,_⟩ := level_size hk
  obtain ⟨hg,hh⟩ := hc z k hk
  obtain ⟨E,he⟩ := lift_minor hx hz hw.2 ht (hm z k hk) hh hp
  exact ⟨z,E,hz,hd,hg,he⟩

theorem dyadic_of_minor (hs : MinorPrimeGap) : DyadicUniformity :=
  dyadic_of_mangoldt (mangoldt_of_minor hs)

#print axioms mangoldt_of_minor
#print axioms dyadic_of_minor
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

theorem minor_rows (h : MinorPrimeGap) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) :=
  quantitative_rows (dyadic_of_minor h) a b

theorem minor_third (h : MinorPrimeGap) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) :=
  one_third (dyadic_of_minor h)

#print axioms minor_rows
#print axioms minor_third
end
end Barycenter.Correlation
