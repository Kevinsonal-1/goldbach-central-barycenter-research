-- Unconditional mixed-correlation cancellation and conditional pure prime-pair transfer.
-- Sieve and analytic prerequisites from Quantitative and RoughFourier.
import ShiftedCorrelation
import RoughFourier

-- MPhase
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}


def short (f : ZMod N → ℝ) := ∀ x, f x ≠ 0 → 2*x.val < N

def twist (u : ℂ) (d : ZMod N) :=
  if 2 * d.val < N then u^d.val else conj (u^(N-d.val))

omit [NeZero N] in
lemma twist_norm (hu : ‖u‖ = 1) (d : ZMod N) : ‖twist u d‖ = 1 := by
  unfold twist
  split <;> simp [norm_pow,hu]

omit [NeZero N] in
lemma twist_one (d : ZMod N) : twist 1 d = 1 := by
  simp [twist]

omit [NeZero N] in
lemma twist_mul (u v : ℂ) (d : ZMod N) : twist (u*v) d = twist u d * twist v d := by
  unfold twist
  split <;> simp [mul_pow]

lemma norm_one_pow (hu : ‖u‖ = 1) (a : ℕ) : u^a * conj (u^a) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,hu]
  simp

lemma twist_diff (hu : ‖u‖ = 1) {x y : ZMod N}
    (hx : 2*x.val < N) (hy : 2*y.val < N) :
    twist u (y-x) = u^y.val * conj (u^x.val) := by
  by_cases hm : x.val ≤ y.val
  · have he : y-x = ((y.val-x.val : ℕ):ZMod N) := by
      rw [Nat.cast_sub hm,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    have he₂ : u^y.val = u^(y.val-x.val) * u^x.val := by
      rw [← pow_add,Nat.sub_add_cancel hm]
    rw [twist,he,ZMod.val_natCast_of_lt (by omega),ite_eq_left (by omega), he₂,
      mul_assoc,norm_one_pow hu, mul_one]
  have he : y-x = ((N+y.val-x.val : ℕ):ZMod N) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_add]
  rw [twist,he,ZMod.val_natCast_of_lt (by omega),ite_eq_right (by omega)]
  have he₂ : u^x.val = u^y.val * u^(N-(N+y.val-x.val)) := by
    rw [← pow_add,show y.val+(N-(N+y.val-x.val))=x.val by omega]
  rw [he₂,map_mul,←mul_assoc,norm_one_pow hu,one_mul]

def tone (f : ZMod N → ℝ) (u : ℂ) :=
  ∑ x, (f x : ℂ) * u^x.val

lemma tone_sq (hf : short f) (hu : ‖u‖ = 1) :
    ((‖tone f u‖^2:ℝ):ℂ) =
      ∑ d, twist u d * (auto f d:ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  unfold tone auto
  rw [map_sum,sum_mul]
  simp only [Complex.ofReal_sum,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  refine (Equiv.sum_comp (Equiv.addLeft x)
    (fun y : ZMod N => conj ((f x:ℂ)*u^x.val)*((f y:ℂ)*u^y.val))).symm.trans ?_
  simp only [Equiv.coe_addLeft]
  refine sum_congr rfl fun d _ => ?_
  by_cases hx : f x = 0
  · simp [hx,diff]
  by_cases hy : f (x+d) = 0
  · simp [hy,diff ]
  have ht := twist_diff hu (hf x hx) (hf (x+d) hy)
  rw [add_sub_cancel_left] at ht
  simp only [ht,diff,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

def moment (f : ZMod N → ℝ) := ∑ d, (auto f d)^2

lemma tone_four (hf : short f) (hu : ‖u‖ = 1) :
    ‖tone f u‖^4 ≤ (N:ℝ) * moment f := by
  have h : ‖tone f u‖^2 ≤ ∑ d, |auto f d| := by
    conv_lhs => rw [← abs_of_nonneg (sq_nonneg ‖tone f u‖), ← Real.norm_eq_abs,← Complex.norm_real,
      tone_sq hf hu]
    exact (norm_sum_le _ _).trans_eq (by simp [twist_norm hu])
  rw [show 4 = 2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  simpa [moment,ZMod.card] using
    (sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod N => (1:ℝ)) (fun d => |auto f d|))

#print axioms tone_sq
#print axioms tone_four
end
end Barycenter.Correlation


-- MTest
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}


def test (f : ZMod N → ℝ) (Q : ZMod N → ZMod N → ℝ) (u v : ℂ) :=
  ∑ d, ∑ e, twist u d * twist v e * (Q d e : ℂ) * (auto (diff f d) e : ℂ)

def Envelope (f : ZMod N → ℝ) (Q : ZMod N → ZMod N → ℝ) (L : ℝ) :=
   ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖test f Q u v‖ ≤ L * moment f

omit [NeZero N] in
lemma short_diff (hf : short f) (d : ZMod N) : short (diff f d) := by
  exact fun x hx => hf x (left_ne_zero_of_mul hx)

lemma auto_swap (f : ZMod N → ℝ) (d e : ZMod N) :
    auto (diff f d) e = auto (diff f e) d := by
  apply sum_congr rfl
  intro x _
  simp only [diff,add_right_comm x e d]
  ring

lemma test_swap (f : ZMod N → ℝ) (u v : ℂ) :
    test f (fun _ _ => 1) u v = test f (fun _ _ => 1) v u := by
  unfold test
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  rw [auto_swap,mul_comm (twist u d)]

lemma test_tone (hf : short f) (hv : ‖v‖ = 1) (u : ℂ) :
    test f (fun _ _ => 1) u v =
      ∑ d,twist u d * ((‖tone (diff f d) v‖^2 : ℝ):ℂ) := by
  refine sum_congr rfl fun d _ => ?_
  rw [tone_sq (short_diff hf d) hv,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp [mul_assoc]

lemma test_strip (hf : short f) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖test f (fun _ _ => 1) u v‖ ≤ ‖test f (fun _ _ => 1) 1 v‖ := by
  rw [test_tone hf hv,test_tone hf hv]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,twist_norm hu,twist_one,one_mul,Complex.norm_real,Real.norm_eq_abs,
    ←Complex.ofReal_sum]
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_congr rfl fun _ _ => abs_of_nonneg (sq_nonneg _)

lemma tone_one (f : ZMod N → ℝ) (d : ZMod N) :
    tone (diff f d) 1 = (auto f d : ℂ) := by
  simp [tone,auto]

lemma test_one (hf : short f) : test f (fun _ _ => 1) 1 1 = (moment f:ℂ) := by
  rw [test_tone hf (norm_one : ‖(1:ℂ)‖ = 1)]
  simp [moment,twist_one,tone_one,Real.norm_eq_abs]

lemma moment_nonneg (f : ZMod N → ℝ) : 0 ≤ moment f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma envelope_one (hf : short f) : Envelope f (fun _ _ => 1) 1 := by
  intro u v hu hv
  refine (test_strip hf hu hv).trans ?_
  rw [test_swap]
  refine (test_strip hf hv norm_one).trans_eq ?_
  rw [test_one hf,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (moment_nonneg _),one_mul]

variable {Q R : ZMod N → ZMod N → ℝ}

lemma Envelope.mono (hq : Envelope f Q L) (hl : L ≤ K) : Envelope f Q K := by
  intro u v hu hv
  exact (hq u v hu hv).trans (mul_le_mul_of_nonneg_right hl (moment_nonneg _))

lemma Envelope.smul (hq : Envelope f Q L) (c : ℝ) :
    Envelope f (fun d e => c * Q d e) (|c| * L) := by
  intro u v hu hv
  have he : test f (fun d e => c*Q d e) u v = (c:ℂ)*test f Q u v := by
    unfold test
    simp_rw [mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    rw [Complex.ofReal_mul]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq u v hu hv) (abs_nonneg _)

lemma Envelope.add (hq : Envelope f Q L) (hr : Envelope f R K) :
    Envelope f (fun d e => Q d e + R d e) (L+K) := by
  intro u v hu hv
  have he : test f (fun d e => Q d e + R d e) u v = test f Q u v + test f R u v := by
    simp [test,mul_add,add_mul,sum_add_distrib]
  rw [he,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hq u v hu hv) (hr u v hu hv))

#print axioms envelope_one
end
end Barycenter.Correlation


-- MResidue
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {p : ℕ} [NeZero p] {Q : ZMod N → ZMod N → ℝ}

def rho (p : ℕ) (d : ZMod N) : ZMod p :=
  if 2*d.val < N then (d.val : ZMod p) else -((N-d.val:ℕ):ZMod p)

omit [NeZero p] in
lemma rho_diff {x y : ZMod N} (hx : 2*x.val < N) (hy : 2*y.val < N) :
    rho p (y-x) = (y.val : ZMod p) - (x.val : ZMod p) := by
  by_cases hm : x.val ≤ y.val
  · have he : y-x = ((y.val-x.val : ℕ):ZMod N) := by
      rw [Nat.cast_sub hm,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [rho,he,ZMod.val_natCast_of_lt (by omega),ite_eq_left (by omega),Nat.cast_sub hm]
  have he : y-x = ((N+y.val-x.val : ℕ):ZMod N) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_add]
  rw [rho,he,ZMod.val_natCast_of_lt (by omega),ite_eq_right (by omega),
    show N-(N+y.val-x.val)=x.val-y.val by omega,Nat.cast_sub (by omega),neg_sub]

omit [NeZero N] in
lemma twist_rho (d : ZMod N) (k : ZMod p) :
    twist (ZMod.stdAddChar k) d = ZMod.stdAddChar (rho p d * k) := by
  unfold twist rho
  split
  · rw [phase_pow]
  rw [neg_mul,← phase_neg,phase_pow]

def hit (a b : ZMod p) (d e : ZMod N) :=
  if rho p d * a + rho p e * b = 0 then (1:ℝ) else 0

omit [NeZero N] in
lemma hit_expand (a b : ZMod p) (d e : ZMod N) :
    (p:ℂ) * (hit a b d e:ℂ) =
    ∑ k : ZMod p, twist (ZMod.stdAddChar (a*k)) d * twist (ZMod.stdAddChar (b*k)) e := by
  simp_rw [twist_rho,← AddChar.map_add_eq_mul,← mul_assoc,← add_mul]
  unfold hit
  split
  next h => simp [h,ZMod.card]
  next h =>
    rw [Complex.ofReal_zero,mul_zero]
    exact (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)).symm

lemma test_hit (f : ZMod N → ℝ) (Q : ZMod N → ZMod N → ℝ) (a b : ZMod p) (u v : ℂ) :
    (p:ℂ) * test f (fun d e => hit a b d e * Q d e) u v =
      ∑ k : ZMod p, test f Q (u * ZMod.stdAddChar (a*k)) (v * ZMod.stdAddChar (b*k)) := by
  unfold test
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have he := hit_expand a b d e
  rw [Complex.ofReal_mul]
  calc
    _ = (p * (hit a b d e:ℂ)) * (twist u d * twist v e * (Q d e:ℂ) *
        (auto (diff f d) e:ℂ)) := by ring
    _ = _ := by
      rw [he,sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [twist_mul,twist_mul]
      ring

lemma Envelope.hit (hq : Envelope f Q L) (a b : ZMod p) :
    Envelope f (fun d e => Correlation.hit a b d e * Q d e) L := by
  intro u v hu hv
  apply (mul_le_mul_iff_right₀ (show 0 < (p:ℝ) by exact_mod_cast NeZero.pos p)).mp
  rw [← Complex.norm_natCast (n:=p),← norm_mul,test_hit]
  refine (norm_sum_le _ _).trans ?_
  have hh (k : ZMod p) (_ : k∈univ) :=
    hq (u * ZMod.stdAddChar (a*k)) (v * ZMod.stdAddChar (b*k))
      (by rw [norm_mul,hu,phase_norm,one_mul]) (by rw [norm_mul,hv,phase_norm,one_mul])
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Complex.norm_natCast])

#print axioms Envelope.hit
end
end Barycenter.Correlation


-- MLocal
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {p : ℕ} {Q : ZMod N → ZMod N → ℝ}

def shape (a b : ZMod p) : Finset (ZMod p) :=
  {0,a,b,a+b}

lemma shape_card (a b : ZMod p) :
    ((shape a b).card:ℝ) =
      4 - 2 * (if a=0 then 1 else 0) - 2 * (if b=0 then 1 else 0) -
      (if a+b=0 then 1 else 0) - (if a-b=0 then 1 else 0) +
      3 * (if a=0 then 1 else 0) * (if b=0 then 1 else 0) := by
  have hi : (shape a b).card =
      (if 0 ∈ ({a,b,a+b}:Finset (ZMod p)) then 0 else 1) +
      (if a ∈ ({b,a+b}:Finset (ZMod p)) then 0 else 1) +
      (if b = a+b then 0 else 1) + 1 := by
    unfold shape
    simp only [card_insert_eq_ite,card_singleton,mem_singleton]
    split_ifs <;> omega
  rw [hi]
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      norm_num
    norm_num [hb,Ne.symm hb]
  by_cases hb : b=0
  · subst b
    norm_num [ha,Ne.symm ha]
  have hc : a ≠ a+b := by simpa using hb
  have hd : b ≠ a+b := by simpa using ha
  simp only [mem_insert,mem_singleton,Ne.symm ha,Ne.symm hb,hc,hd,ha,hb,false_or,
    or_false,sub_eq_zero,eq_comm (a:=0) (b:=a+b)]
  split_ifs <;> norm_num

def footprint (p : ℕ) (d e : ZMod N) : Finset (ZMod p) :=
  shape (rho p d) (rho p e)

def localFactor (p : ℕ) (d e : ZMod N) :=
  1 - ((footprint p d e).card:ℝ) / p

omit [NeZero N] in
lemma footprint_bound (p : ℕ) (d e : ZMod N) :
    (footprint p d e).card ≤ 4 := by
  unfold footprint shape
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

omit [NeZero N] in
lemma localFactor_eq (p : ℕ) (d e : ZMod N) :
    localFactor p d e =
      (1 - 4/(p:ℝ)) + (2/(p:ℝ))*hit (1:ZMod p) 0 d e +
      (2/(p:ℝ))*hit (0:ZMod p) 1 d e + (1/(p:ℝ))*hit (1:ZMod p) 1 d e +
      (1/(p:ℝ))*hit (1:ZMod p) (-1) d e +
      (-(3/(p:ℝ)))*(hit (1:ZMod p) 0 d e * hit (0:ZMod p) 1 d e) := by
  unfold localFactor footprint
  rw [shape_card]
  simp only [hit,mul_one,mul_zero,zero_add,add_zero,mul_neg,← sub_eq_add_neg]
  ring

lemma Envelope.localFactor (hq : Envelope f Q L) (hl : 0 ≤ L) (hp : 2 ≤ p) :
    Envelope f (fun d e => Correlation.localFactor p d e * Q d e) ((1+9/(p:ℝ))*L) := by
  let _ : NeZero p := ⟨by omega⟩
  have hi := (hq.smul (1-4/(p:ℝ))).add (((hq.hit (1:ZMod p) 0)).smul (2/(p:ℝ)))
  have hj := (hi.add ((hq.hit (0:ZMod p) 1).smul (2/(p:ℝ)))).add
    ((hq.hit (1:ZMod p) 1).smul (1/(p:ℝ)))
  have hk := (hj.add ((hq.hit (1:ZMod p) (-1)).smul (1/(p:ℝ)))).add
    (((hq.hit (0:ZMod p) 1).hit (1:ZMod p) 0).smul (-(3/(p:ℝ))))
  simp only [localFactor_eq,add_mul,mul_assoc]
  refine hk.mono ?_
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : |1-4/(p:ℝ)| ≤ 1 := by
    have hh : 4/(p:ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ 4/(p:ℝ) by positivity]⟩
  rw [abs_neg,abs_of_nonneg (show 0 ≤ 2/(p:ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ 1/(p:ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ 3/(p:ℝ) by positivity)]
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith [mul_le_mul_of_nonneg_right h1 hl]

#print axioms Envelope.localFactor
end
end Barycenter.Correlation


-- MWeights
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}


lemma one_factor {p : ℕ} (hp : 2 ≤ p) : 1+9/(p:ℝ) ≤ ((p:ℝ)/(p-1))^9 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hh : -2 ≤ 1/((p:ℝ)-1) := by linarith [show 0 ≤ 1/((p:ℝ)-1) by positivity]
  have ht := one_add_mul_le_pow hh 9
  rw [show (1:ℝ)+1/((p:ℝ)-1)=p/(p-1) by field_simp; ring] at ht
  refine le_trans ?_ ht
  norm_num
  have hi := one_div_le_one_div_of_le (show (0:ℝ) < p-1 by linarith) (by linarith : (p:ℝ)-1 ≤ p)
  simp only [div_eq_mul_inv] at hi ⊢
  linarith

def density4 (z : ℕ) (d e : ZMod N) := ∏ p∈z.primesLE, localFactor p d e

lemma envelope_prod (hf : short f) (T : Finset ℕ) (ht : ∀ p∈T, 2 ≤ p) :
    Envelope f (fun d e => ∏ p∈T, localFactor p d e) (∏ p∈T, (1+9/(p:ℝ))) := by
  induction T using Finset.induction_on with
  | empty => simpa using envelope_one hf
  | @insert p T hp ih =>
    simp only [prod_insert hp]
    refine (ih (fun l hl => ht l (mem_insert_of_mem hl))).localFactor ?_
      (ht p (mem_insert_self _ _))
    exact prod_nonneg fun l _ => by positivity

lemma envelope_density (hf : short f) (z : ℕ) :
    Envelope f (density4 z) (gain z ^ 9) := by
  have hs : ∀ p∈z.primesLE, 2 ≤ p := fun p hp => (Nat.mem_primesLE.mp hp).2.two_le
  refine (envelope_prod hf z.primesLE hs).mono ?_
  rw [gain,← prod_pow]
  exact prod_le_prod₀ (fun p _ => by positivity) (fun p hp => one_factor (hs p hp))

lemma density_bound (hf : short f) (z : ℕ) :
    ∑ d, ∑ e, density4 z d e * auto (diff f d) e ≤ gain z ^ 9 * moment f := by
  have hh := envelope_density hf z 1 1 norm_one norm_one
  simp only [test,twist_one,one_mul,←Complex.ofReal_mul,←Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

#print axioms density_bound
end
end Barycenter.Correlation


-- MPool
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.BoxSifting

def model (B : ℕ → Finset ℕ) (S : Finset ℕ) :=
  ∏ p∈S, (1 - ((B p).card:ℝ) / p)

lemma pool_gap {B : ℕ → Finset ℕ} {X z k : ℕ} (hz : 2 ≤ z)
    (hb : ∀ p∈z.primesLE, ∀ r∈B p, r<p)
    (hs : ∀ p∈z.primesLE, (B p).card ≤ 4)
    (hx : z^(80 + 2*k) ≤ X) :
    |((Pool X 1 0 B z.primesLE).card : ℝ) - X * model B z.primesLE| ≤ X / (4:ℝ)^k := by
  have hu (p : ℕ) (hp : p∈z.primesLE) : B p ⊆ range p :=
    fun r hr => mem_range.mpr (hb p hp r hr)
  have hc (p : ℕ) (hp : p∈z.primesLE) : (B p).card ≤ p :=
    (card_le_card (hu p hp)).trans_eq (card_range _)
  have hl (p : ℕ) (hp : p∈z.primesLE) : 0 < p := (Nat.mem_primesLE.mp hp).2.pos
  by_cases ho : ∀ p∈z.primesLE, (B p).card < p
  · have hok : Ok B z.primesLE := fun p hp => ⟨(Nat.mem_primesLE.mp hp).2,hb p hp,ho p hp⟩
    have hh := (full_control B z _ hz hok (fun p hp => (Nat.mem_primesLE.mp hp).1) hs
      k X 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _)
        (by rw [one_mul,←pow_mul,←pow_add]; exact hx)).2
    rw [← Rat.cast_le (K:=ℝ)] at hh
    unfold err mainTerm at hh
    push_cast at hh
    simp only [div_one] at hh
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine hh.trans (mul_le_of_le_one_right (by positivity) ?_)
    apply prod_le_one₀
    · intro p hp
      have hp' : (0:ℝ)<p := by exact_mod_cast hl p hp
      rw [sub_nonneg,div_le_iff₀ hp',one_mul]
      exact_mod_cast hc p hp
    exact fun p _ => sub_le_self _ (by positivity)
  push Not at ho
  obtain ⟨p,hp,hc'⟩ := ho
  have he : (B p).card = p := le_antisymm (hc p hp) hc'
  have hb' : B p = range p := eq_of_subset_of_card_le (hu p hp) (by rw [card_range,he])
  have hm : model B z.primesLE = 0 := by
    apply prod_eq_zero hp
    have hp' : (0:ℝ)<p := by exact_mod_cast hl p hp
    rw [he,div_self hp'.ne',sub_self]
  have hem : Pool X 1 0 B z.primesLE = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (mem_filter.mp hi).2.2 p hp (by rw [hb',mem_range]; exact Nat.mod_lt _ (hl p hp))
  rw [hm,hem,card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
  positivity

#print axioms pool_gap
end
end Barycenter.Correlation


-- MPattern
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.BoxSifting
variable {x d e : ZMod N} {p z B h X k : ℕ}

def forbid (x d e : ZMod N) (B p : ℕ) :=
  (footprint p d e).image (fun r => (-((x.val:ZMod p)+B) - r).val)

omit [NeZero N] in
lemma forbid_card [NeZero p] (x d e : ZMod N) (B : ℕ) :
    (forbid x d e B p).card = (footprint p d e).card := by
  apply card_image_of_injective
  intro a b he
  exact sub_right_inj.mp (ZMod.val_injective p he)

omit [NeZero N] in
lemma forbid_lt [NeZero p] {r : ℕ} (hr : r ∈ forbid x d e B p) : r < p := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp hr
  exact ZMod.val_lt _

omit [NeZero N] in
lemma forbid_iff [NeZero p] :
    h%p ∈ forbid x d e B p ↔ -((x.val:ZMod p)+B)-h ∈ footprint p d e := by
  rw [forbid,mem_image]
  constructor
  · rintro ⟨r,hr,he⟩
    have he' := ZMod.val_injective p (he.trans (ZMod.val_natCast p h).symm)
    rw [← he',sub_sub_cancel]
    exact hr
  intro ht
  refine ⟨_,ht,?_⟩
  rw [sub_sub_cancel,ZMod.val_natCast]

def depth4 (x d e : ZMod N) :=
  2*x.val < N ∧ 2*(x+d).val < N ∧ 2*(x+e).val < N ∧ 2*(x+e+d).val < N

lemma deltas (p : ℕ) (hh : depth4 x d e) :
    rho p d = ((x+d).val:ZMod p) - (x.val:ZMod p) ∧
    rho p e = ((x+e).val:ZMod p) - (x.val:ZMod p) ∧
    rho p d + rho p e = ((x+e+d).val:ZMod p) - (x.val:ZMod p) := by
  have h₁ := rho_diff (p:=p) hh.1 hh.2.1
  have h₂ := rho_diff (p:=p) hh.1 hh.2.2.1
  have h₃ := rho_diff (p:=p) hh.2.2.1 hh.2.2.2
  rw [add_sub_cancel_left] at h₁ h₂ h₃
  exact ⟨h₁,h₂,by rw [h₃,h₂]; ring⟩

lemma skip_iff [NeZero p] (hh : depth4 x d e) :
    h%p ∉ forbid x d e B p ↔
      ¬p ∣ x.val+B+h ∧ ¬p ∣ (x+d).val+B+h ∧
      ¬p ∣ (x+e).val+B+h ∧ ¬p ∣ (x+e+d).val+B+h := by
  obtain ⟨h₁,h₂,h₃⟩ := deltas p hh
  have he (y : ZMod N) :
      -((x.val:ZMod p)+B)-h = (y.val:ZMod p) - x.val ↔ p ∣ y.val+B+h := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro hm <;> linear_combination -hm
  have he' : -((x.val:ZMod p)+B)-h=0 ↔ p ∣ x.val+B+h := by
    simpa using he x
  simp only [forbid_iff,footprint,shape,mem_insert,mem_singleton,h₃]
  simp only [h₁,h₂,he',he,not_or]

def lamp (z B h : ℕ) (x : ZMod N) := rough z (x.val + B + h)

lemma lamp_four (hh : depth4 x d e) (z B h : ℕ) :
    diff (diff (lamp z B h) d) e x =
      if ∀ p∈z.primesLE, h%p ∉ forbid x d e B p then (gain z)^4 else 0 := by
  have hi : (∀ p∈z.primesLE, h%p ∉ forbid x d e B p) ↔
      (∀ p∈z.primesLE, ¬p ∣ x.val+B+h) ∧ (∀ p∈z.primesLE, ¬p ∣ (x+d).val+B+h) ∧
      (∀ p∈z.primesLE, ¬p ∣ (x+e).val+B+h) ∧ (∀ p∈z.primesLE, ¬p ∣ (x+e+d).val+B+h) := by
    simp only [← forall_and]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    let _ : NeZero p := ⟨(Nat.mem_primesLE.mp hp).2.ne_zero⟩
    exact skip_iff hh
  simp only [diff,lamp,rough,hi,ite_mul,mul_ite,mul_zero,zero_mul]
  split_ifs <;> first | ring1 | tauto

lemma lamp_sum (hh : depth4 x d e) (z B X : ℕ) :
    ∑ h∈range X, diff (diff (lamp z B h) d) e x =
      ((Pool X 1 0 (forbid x d e B) z.primesLE).card:ℝ) * (gain z)^4 := by
  simp_rw [lamp_four hh]
  rw [←sum_filter,sum_const,nsmul_eq_mul,Pool]
  simp [Nat.ModEq,Nat.mod_one]

lemma lamp_approx (hh : depth4 x d e) (hz : 2 ≤ z) (hx : z^(80+2*k) ≤ X) (B : ℕ) :
    |∑ h∈range X, diff (diff (lamp z B h) d) e x - X * (gain z)^4 * density4 z d e| ≤
      (X:ℝ) / (4:ℝ)^k * (gain z)^4 := by
  have hi (p : ℕ) (hp : p∈z.primesLE) : NeZero p := ⟨(Nat.mem_primesLE.mp hp).2.ne_zero⟩
  have hb (p : ℕ) (hp : p∈z.primesLE) : ∀ r∈forbid x d e B p, r<p := by
    let _ := hi p hp
    exact fun _ hr => forbid_lt hr
  have hs (p : ℕ) (hp : p∈z.primesLE) : (forbid x d e B p).card ≤ 4 := by
    let _ := hi p hp
    rw [forbid_card]
    exact footprint_bound _ _ _
  have hd : model (forbid x d e B) z.primesLE = density4 z d e := by
    apply prod_congr rfl
    intro p hp
    let _ := hi p hp
    rw [forbid_card,localFactor]
  have he := pool_gap hz hb hs hx
  rw [hd] at he
  rw [lamp_sum hh,mul_right_comm (X:ℝ),←sub_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ gain z ^ 4 by positivity)]
  exact mul_le_mul_of_nonneg_right he (by positivity)

#print axioms lamp_approx
end
end Barycenter.Correlation


-- MMoment
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {x d e : ZMod N} {z X k : ℕ}

lemma box_moment (f : ZMod N → ℝ) :
    moment f = ∑ d, ∑ e, ∑ x, box4 f d e x := by
  refine sum_congr rfl fun d _ => ?_
  exact expand (diff f d)

omit [NeZero N] in
lemma box_mul (f g : ZMod N → ℝ) (d e x : ZMod N) :
    box4 (f*g) d e x = box4 f d e x * box4 g d e x := by
  simp only [box4,diff,Pi.mul_apply]
  ring

omit [NeZero N] in
lemma box_depth (hf : short f) (hx : box4 f d e x ≠ 0) : depth4 x d e := by
  unfold box4 diff at hx
  exact ⟨hf _ (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
    hf _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx)),
    hf _ (left_ne_zero_of_mul (right_ne_zero_of_mul hx)),
    hf _ (right_ne_zero_of_mul (right_ne_zero_of_mul hx))⟩

omit [NeZero N] in
lemma box_cap (hl : cap f L) (x d e : ZMod N) : |box4 f d e x| ≤ L^4 := by
  rw [show 4=2*2 by rfl,pow_mul]
  exact (hl.diffsq d).diffsq e x

lemma box_bound (hf : short f) (hl : cap f L) (hz : 2 ≤ z) (hx : z^(80+2*k) ≤ X)
    (B : ℕ) (d e x : ZMod N) :
    (∑ h∈range X, box4 (f*lamp z B h) d e x) ≤
      X * (gain z)^4 * (density4 z d e * box4 f d e x) +
      (X:ℝ) / (4:ℝ)^k * (gain z)^4 * L^4 := by
  simp_rw [box_mul,←mul_sum]
  by_cases h0 : box4 f d e x=0
  · rw [h0,zero_mul,mul_zero,mul_zero,zero_add]
    positivity
  have hh := lamp_approx (box_depth hf h0) hz hx B
  rw [add_comm (X * (gain z)^4 * (density4 z d e * box4 f d e x)),←sub_le_iff_le_add,mul_assoc (X:ℝ) ((gain z)^4)]
  apply le_trans (le_abs_self _)
  rw [show (X:ℝ)*((gain z)^4*(density4 z d e * box4 f d e x)) =
    box4 f d e x * (X*(gain z)^4 * density4 z d e) by ring,
    ←mul_sub,abs_mul,mul_comm]
  exact mul_le_mul hh (box_cap hl x d e) (abs_nonneg _) (by positivity)

lemma moment_mixed (hf : short f) (hl : cap f L) (hz : 2 ≤ z) (hx : z^(80+2*k) ≤ X)
    (B : ℕ) :
    (∑ h∈range X, moment (f*lamp z B h)) ≤
      X * (gain z)^13 * moment f + (N:ℝ)^3 * (X / (4:ℝ)^k * (gain z)^4 * L^4) := by
  conv_lhs => simp only [box_moment]
  rw [sum_comm]
  have he : (∑ d,∑ h∈range X, ∑ e, ∑ x,box4 (f*lamp z B h) d e x) =
        (∑ d, ∑ e, ∑ x, ∑ h∈range X, box4 (f*lamp z B h) d e x) := by
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  refine (sum_le_sum fun d _ => sum_le_sum fun e _ =>
    sum_le_sum fun x _ => box_bound hf hl hz hx B d e x).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card,←mul_sum]
  have hi := density_bound hf z
  unfold auto at hi
  unfold box4
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hi
    (show 0 ≤ X * gain z ^4 by positivity)) _) ?_
  exact le_of_eq (by ring)

lemma moment_freq (hl : cap f L) (hu : ∀ k, ‖freq f k‖ ≤ K) :
    moment f ≤ (N:ℝ) * K^2 * L^2 := by
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < N by exact_mod_cast NeZero.pos N)).mp
  unfold moment
  rw [←fourth]
  have hh (k : ZMod N) (_ : k∈univ) :
      ‖freq f k‖^4 ≤ K^2*‖freq f k‖^2 := by
    rw [show 4=2+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu k) _) (sq_nonneg _)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (energy_le hl) (sq_nonneg _)).trans_eq (by ring)

#print axioms moment_mixed
#print axioms moment_freq
end
end Barycenter.Correlation


-- MFourier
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
open scoped ArithmeticFunction.vonMangoldt
variable {X z A k B h : ℕ}

abbrev Arena (X : ℕ) := ZMod (32*X+1)

def embed (X : ℕ) (w : ℕ → ℝ) (x : Arena X) :=
  if x.val < 16*X+1 then w x.val else 0

lemma short_embed (X : ℕ) (w : ℕ → ℝ) : short (embed X w) := by
  intro x hx
  unfold embed at hx
  split at hx <;> first | contradiction | omega

lemma tone_embed (X : ℕ) (w : ℕ → ℝ) (u : ℂ) :
    tone (embed X w) u = linearSum w 0 (16*X+1) u := by
  rw [tone,univ_nat,linearSum]
  let F := fun i : ℕ =>
    (embed X w (i:Arena X):ℂ) * u^(i:Arena X).val
  have hs : ∑ i∈range (32*X+1), F i = ∑ i∈range (16*X+1), F i := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi ho
    have hv := mem_range.mp hi
    have hw := mt mem_range.mpr ho
    unfold F embed
    rw [ZMod.val_natCast_of_lt hv,ite_eq_right hw,Complex.ofReal_zero,zero_mul]
  refine hs.trans (sum_congr rfl fun i hi => ?_)
  have hv := mem_range.mp hi
  unfold F embed
  rw [ZMod.val_natCast_of_lt (by omega : i<32*X+1),ite_eq_left hv,zero_add]

lemma freq_tone (f : ZMod N → ℝ) (k : ZMod N) :
    freq f k = tone f (ZMod.stdAddChar k) := by
  apply sum_congr rfl
  intro x _
  rw [←phase_pow,ZMod.natCast_zmod_val]

lemma gain_inverse (z : ℕ) : gain z * localDensity z.primesLE = 1 := by
  rw [gain,localDensity,←prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have ht : 0 < (p:ℝ) - 1 := by linarith
  field_simp

lemma wave_form (hu : ‖u‖ = 1) : ∃ α : ℝ, u = e α := by
  refine ⟨u.arg / (2 * Real.pi),?_⟩
  have hh := Complex.norm_mul_exp_arg_mul_I u
  rw [hu,Complex.ofReal_one,one_mul] at hh
  unfold e
  push_cast
  rw [mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  exact hh.symm

lemma mob_zero (hz : 2 ≤ z) : mob z 0 = 0 := by
  have hh : ¬ (∀ l∈z.primesLE, ¬l ∣ 0) :=
    fun h => h 2 (Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩) (dvd_zero _)
  rw [mob,rough,ite_eq_right hh,ArithmeticFunction.map_zero,sub_zero]

lemma mob_linear (hz : 2 ≤ z) (W : ℕ) (α : ℝ) :
    linearSum (mob z) 0 (W+1) (e α) = -(gain z:ℂ) *
      (R z.primesLE W α - (localDensity z.primesLE:ℂ)*primeExpSum W α) := by
  rw [linearSum,show range (W+1)=insert 0 (Icc 1 W) by
    ext i; simp only [mem_range,mem_insert,mem_Icc];omega,
    sum_insert (by simp),zero_add,mob_zero hz,Complex.ofReal_zero,zero_mul,zero_add]
  simp only [R,expSum,primeExpSum,Nat.floor_natCast,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [zero_add,e_pow,mob,Complex.ofReal_sub]
  have hi : (rough z i:ℂ) = (gain z:ℂ) * rwgt z.primesLE i := by
    unfold rough rwgt avoid
    split <;> simp
  rw [hi]
  have hh : (gain z:ℂ)*(localDensity z.primesLE:ℂ) = 1 := by exact_mod_cast gain_inverse z
  linear_combination -(Λ i:ℂ) * e (α*i) * hh

lemma embed_freq (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z k, Level (16*X) z k A → ∀ j : Arena X,
      ‖freq (embed X (mob z)) j‖ ≤ gain z * (31000*(((16*X:ℕ):ℝ)/(log (16*X:ℕ))^A)) := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (rough_fourier A)
  filter_upwards [eventually_ge_atTop n₀] with X hx
  intro z k hl j
  obtain ⟨α,ha⟩ := wave_form (phase_norm j)
  rw [freq_tone,tone_embed,ha,mob_linear (by have := hl.1; omega),
    norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gain_pos _)]
  exact mul_le_mul_of_nonneg_left (h₀ _ (by omega) z k hl α) (gain_pos z).le

#print axioms embed_freq
end
end Barycenter.Correlation


-- MMertens
-- Mertens upper estimate through reserve_step and Abel summation from the
-- parallel central barycenter proof BVMertens.lean, using the same theta_bound.
namespace Barycenter.BoxSifting
open Finset Real
set_option maxHeartbeats 1600000

lemma product_factorial (T : Finset ℕ) (N : ℕ) (hs : ∀ l ∈ T, Nat.Prime l) :
    ∏ l ∈ T, l^(N/l) ∣ N.factorial := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T hl ih =>
    rw [prod_insert hl]
    have hp := hs l (mem_insert_self _ _)
    have hT : ∀ i ∈ T, Nat.Prime i := fun i hi => hs i (mem_insert_of_mem hi)
    have hco : (l^(N/l)).Coprime (∏ i ∈ T, i^(N/i)) :=
      Nat.Coprime.prod_right (fun i hi =>
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hT i hi)).mpr (by rintro rfl; contradiction)))
    refine hco.mul_dvd_of_dvd_of_dvd ?_ (ih hT)
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le N l))
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne',
      Nat.factorization_factorial_mul hp]
    omega



lemma log_weight {N : ℕ} (hN : 0 < N) (T : Finset ℕ)
    (hs : ∀ l ∈ T, Nat.Prime l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, log (l:ℝ)/l ≤ log (N:ℝ) + log 4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hprod := (Nat.le_of_dvd (Nat.factorial_pos N)
    (product_factorial T N hs)).trans (Nat.factorial_le_pow N)
  have he : (∏ l ∈ T, (l:ℝ)^(N/l)) ≤ (N:ℝ)^N := by exact_mod_cast hprod
  have hp (l : ℕ) (hl : l ∈ T) : 0 < (l:ℝ) := by exact_mod_cast (hs l hl).pos
  have hp' (l : ℕ) (hl : l ∈ T) : 0 < (l:ℝ)^(N/l) := pow_pos (hp l hl) _
  have hlog := Real.log_le_log (prod_pos hp') he
  rw [Real.log_prod (fun l hl => (hp' l hl).ne'),Real.log_pow] at hlog
  simp only [Real.log_pow] at hlog
  have ht := theta_bound T hn.le hs (fun l h => by exact_mod_cast hhi l h)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum,mul_add]
  have h (l : ℕ) (hl : l ∈ T) :
      (N:ℝ)*(log (l:ℝ)/l) ≤ ((N/l:ℕ):ℝ)*log l + log l := by
    have lt := hp l hl
    have hd : (N:ℝ) ≤ (l:ℝ)*(((N/l:ℕ):ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ N (hs l hl).pos).le
    have hle : (N:ℝ)/l ≤ ((N/l:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ lt,mul_comm]
      exact hd
    rw [mul_div_left_comm,← mul_one (log (l:ℝ))] 
    have hmul := mul_le_mul_of_nonneg_left hle
      (log_nonneg (by exact_mod_cast (hs l hl).one_lt.le : (1:ℝ) ≤ l))
    linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  linarith

noncomputable def reserve (b m : ℝ) : ℝ := (m-b-log 4)/b + log b

lemma reserve_step {b c m : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hm : m ≤ b+log 4) :
    reserve b m ≤ reserve c m := by
  have hc := hb.trans_le hbc
  have h₁ : (m-b-log 4)/b ≤ (m-b-log 4)/c := by
    rw [div_le_div_iff₀ hb hc]
    exact mul_le_mul_of_nonpos_left hbc (by linarith)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb hc)
  rw [Real.log_div hb.ne' hc.ne'] at h₂
  unfold reserve
  rw [show (m-c-log 4)/c=(m-b-log 4)/c + b/c - 1 by field_simp; ring]
  linarith

lemma abel_sharp (T : Finset ℕ) {N : ℕ} (hN : 16 ≤ N)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, 16 < l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, (1:ℝ)/l ≤
    reserve (log N) (∑ l ∈ T, log (l:ℝ)/l) - reserve (log 16) 0 := by
  induction T using Finset.induction_on_max generalizing N with
  | empty =>
    simp only [sum_empty,sub_nonneg]
    apply reserve_step (log_pos (by norm_num))
    · exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    exact add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))
  | insert l T hlt ih =>
    have ha := hlo l (mem_insert_self _ _)
    have hl : 0 < log (l:ℝ) := log_pos (by exact_mod_cast (show 1 < l by omega))
    have hp : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have hmax : ∀ i ∈ insert l T, i ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact (hlt i h).le
    have huv := hhi l (mem_insert_self _ _)
    have hstep := reserve_step hl (Real.log_le_log hp (by exact_mod_cast huv : (l:ℝ) ≤ N))
      (log_weight (by omega) _ hs hmax)
    refine le_trans ?_ (sub_le_sub_right hstep _)
    specialize ih ha.le (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hlo i (mem_insert_of_mem hi)) (fun i hi => (hlt i hi).le)
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    rw [sum_insert hn,sum_insert hn]
    refine (add_le_add_right ih _).trans ?_
    apply le_of_eq
    unfold reserve
    field_simp
    ring

lemma mertens_upper (T : Finset ℕ) {N : ℕ} (hN : 16 ≤ N)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, 16 < l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, (1:ℝ)/l ≤ log (log N) + 1/2 := by
  have h := abel_sharp T hN hs hlo hhi
  have ht := log_weight (by omega) T hs hhi
  have hn : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have hneg := div_nonpos_of_nonpos_of_nonneg
    (show (∑ l ∈ T, log (l:ℝ)/l) - log N - log 4 ≤ 0 by linarith) hn.le
  have h16 : log 16 = 4*log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have h4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hlarge : 1 ≤ log (log 16) := by
    rw [Real.le_log_iff_exp_le (log_pos (by norm_num))]
    linarith [Real.exp_one_lt_d9,Real.log_two_gt_d9]
  have ratio : (0-log 16-log 4)/log 16 = -(3/2:ℝ) := by
    rw [div_eq_iff (log_pos (by norm_num : (1:ℝ)<16)).ne']
    linarith
  unfold reserve at h
  linarith




end Barycenter.BoxSifting
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

open Barycenter.BoxSifting Barycenter.Triple

lemma gain_mertens {z : ℕ} (hz : 16 ≤ z) : gain z ≤ gain 16 * Real.exp 1 * (log z)^2 := by
  let T := z.primesLE \ Nat.primesLE 16
  have hs : Nat.primesLE 16 ⊆ z.primesLE := by
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans hz,hp'⟩
  have hprime (p : ℕ) (hp : p∈T) : p.Prime :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hsmall (p : ℕ) (hp : p∈T) : p ≤ z :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1
  have hlarge (p : ℕ) (hp : p∈T) : 16 < p :=
    lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h,hprime p hp⟩)
  have ht := mertens_upper T hz hprime hlarge hsmall
  have hev : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hr : gain z = gain 16 * ∏ p∈T, (p:ℝ)/(p-1) := by
    unfold gain
    rw [mul_comm,prod_sdiff hs]
  rw [hr,mul_assoc (gain 16) (Real.exp 1)]
  apply mul_le_mul_of_nonneg_left _ (gain_pos _).le
  have he : ∏ p∈T, (p:ℝ)/(p-1) ≤ ∏ p∈T, Real.exp (2*(1/(p:ℝ))) := by
    apply prod_le_prod₀
    · intro p hp
      have h : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
      have : (0:ℝ) < p-1 := by linarith
      positivity
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    have : (0:ℝ) < p-1 := by linarith
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    linarith
  refine he.trans ?_
  rw [← Real.exp_sum,← mul_sum]
  have heq : 2*(log (log z)+1/2) = 1 + 2*log (log z) := by ring
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2))).trans_eq
    (by rw [heq,Real.exp_add,two_mul,Real.exp_add,Real.exp_log hev,sq])

lemma gain_level (A : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ z k, Level N z k A → gain z ≤ log N := by
  let B := 2*(A+6)+2
  filter_upwards [Barycenter.Triple.log_bound (gain 16 * Real.exp 1 * (B:ℝ)^2)] with N hb
  intro z k hl
  have hz : 1 < (z:ℝ) := by exact_mod_cast (show 1 < z by have := hl.1; omega)
  have hh := log_le_log (by positivity : 0 < (z:ℝ)) hl.2.2.2.1
  rw [Real.log_pow] at hh
  refine (gain_mertens hl.1).trans ?_
  have ht : (log z)^2 ≤ ((B:ℝ)*log (log N))^2 :=
    pow_le_pow_left₀ (log_pos hz).le hh _
  have hr := mul_le_mul_of_nonneg_left ht (mul_nonneg (gain_pos 16).le (Real.exp_pos 1).le)
  exact hr.trans (le_trans (by ring_nf; exact le_rfl) hb)

#print axioms gain_level
end
end Barycenter.Correlation


-- MBudget
namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {X z k B b : ℕ}

def precision (b : ℕ) := 9*b+36
def speed (b : ℕ) (L : ℝ) := L^(2*b+4)
def mixedTarget (b : ℕ) (X : ℝ) (L : ℝ) := X/(speed b L)^2

lemma cost_pair {D W g : ℝ}
    (hl : 2 ≤ L) (hw : 0 ≤ W) (hd : 0 ≤ D) (hn : D ≤ L*W)
    (hg : 0 ≤ g) (hc : g ≤ L^2)
    (hk : 0 < K) (hj : K^2 ≤ (4:ℝ)^k) :
    D * (W * g^13 * (D * (L^3*W/K)^2 * (2*L)^2) +
        D^3 * (W / (4:ℝ)^k * g^4 * (2*L)^4)) ≤ W^5 * L^39 / K^2 := by
  have hl' : 1 ≤ L := by linarith
  have he : 2*L ≤ L^2 := by nlinarith
  calc
    _ ≤ L*W * (W * (L^2)^13 * (L*W * (L^3*W/K)^2 * (L^2)^2) +
          (L*W)^3 * (W / K^2 * (L^2)^4 * (L^2)^4)) := by gcongr
    _ = W^5*(L^38 + L^20)/K^2 := by ring
    _ ≤ W^5*L^39/K^2 := by
      have ht := pow_le_pow_right₀ hl' (by decide : 20 ≤ 38)
      have hh : L^38 + L^20 ≤ L^39 := by
        rw [pow_succ L 38]
        linarith only [ht,mul_le_mul_of_nonneg_left hl (show 0 ≤ L^38 by positivity)]
      gcongr

lemma gross_total (hf : short f) (hl : 2 ≤ L) (hc : cap f (2*L))
    (hn : (N:ℝ) ≤ L*X) (hz : 2 ≤ z) (hg : gain z ≤ L^2) (hx : z^(80+2*k) ≤ X)
    (hj : (L^(precision b))^2 ≤ (4:ℝ)^k)
    (hu : ∀ a, ‖freq f a‖ ≤ L^3*X/L^(precision b)) (B : ℕ) :
    (N:ℝ) * (∑ h∈range X, moment (f*lamp z B h)) ≤
      (X:ℝ)^5 * L^39 / (L^(precision b))^2 := by
  have hp := gain_pos z
  have h₁ := moment_mixed hf hc hz hx B
  have h₂ := moment_freq hc hu
  refine le_trans ?_ (cost_pair hl (Nat.cast_nonneg X) (Nat.cast_nonneg N) hn hp.le hg
    (by positivity) hj)
  refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (by positivity)
  exact add_le_add_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) _

def costly (f : ZMod N → ℝ) (z B X b : ℕ) (L : ℝ) :=
  (range X).filter (fun h =>
    (mixedTarget b X L)^4 < (N:ℝ) * moment (f*lamp z B h))

lemma costly_card (hl : 2 ≤ L) (hx : 0<X)
    (hg : (N:ℝ) * (∑ h∈range X, moment (f*lamp z B h)) ≤
      (X:ℝ)^5 * L^39 / (L^(precision b))^2) :
    ((costly f z B X b L).card:ℝ) ≤ X / ((L^b)^2 * L) := by
  have hp : 0 < mixedTarget b X L := by unfold mixedTarget speed; positivity
  apply (mul_le_mul_iff_left₀ (pow_pos hp 4)).mp
  have h₁ : ((costly f z B X b L).card:ℝ) * (mixedTarget b X L)^4 ≤
      (N:ℝ) * (∑ h∈range X, moment (f*lamp z B h)) := by
    rw [← nsmul_eq_mul,← sum_const,mul_sum]
    refine (sum_le_sum (fun h hh => (mem_filter.mp hh).2.le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun h _ _ => mul_nonneg (Nat.cast_nonneg _) (moment_nonneg _))
  refine (h₁.trans hg).trans_eq ?_
  unfold mixedTarget speed precision
  have hv : 0 < L := by linarith
  rw [pow_add L (9*b),pow_mul L 9,pow_add L (2*b),pow_mul L 2]
  field_simp
  ring

lemma cheap_tone (hf : short f) (hl : 2 ≤ L) {h : ℕ}
    (hh : h<X) (he : h ∉ costly f z B X b L) (hu : ‖u‖ = 1) :
    ‖tone (f*lamp z B h) u‖ ≤ mixedTarget b X L := by
  have hs : short (f*lamp z B h) := fun x hx => hf x (left_ne_zero_of_mul hx)
  have ht : (N:ℝ)*moment (f*lamp z B h) ≤ (mixedTarget b X L)^4 :=
    le_of_not_gt fun h' => he (mem_filter.mpr ⟨mem_range.mpr hh,h'⟩)
  exact le_of_pow_le_pow_left₀ (by decide : 4≠0) (by unfold mixedTarget speed; positivity)
    ((tone_four hs hu).trans ht)

#print axioms gross_total
#print axioms costly_card
#print axioms cheap_tone
end
end Barycenter.Correlation


-- MLevel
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
open scoped ArithmeticFunction.vonMangoldt
variable {X z k A : ℕ}

lemma log_stretch (hx : 16 ≤ X) :
    log X ≤ log (16*X:ℕ) ∧ log (16*X:ℕ) ≤ 2*log X := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  refine ⟨log_le_log hp (by exact_mod_cast (show X≤16*X by omega)),?_⟩
  rw [two_mul,← Real.log_mul hp.ne' hp.ne']
  exact log_le_log (by positivity) (by exact_mod_cast (show 16*X ≤ X*X by nlinarith))

lemma level_size (h : Level (16*X) z k A) : 2 ≤ z ∧ z^82 ≤ X/64 ∧ z^(80+2*(k/2)) ≤ X := by
  have hz := h.1
  have hx : z^(k+199) ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16)
    refine le_trans ?_ h.2.2.2.2.2
    rw [show k+200=k+199+1 by omega,pow_succ' z (k+199)]
    exact Nat.mul_le_mul_right _ hz
  refine ⟨by omega,?_,(Nat.pow_le_pow_right (by omega) (by omega)).trans hx⟩
  rw [Nat.le_div_iff_mul_le (by decide)]
  refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (show 84 ≤ k+199 by omega)).trans hx)
  rw [show 84=82+2 by rfl,pow_add]
  exact Nat.mul_le_mul_left _ (by nlinarith)

lemma level_depth (h : Level (16*X) z k A) (hx : 16 ≤ X) :
    ((log X)^A)^2 ≤ (4:ℝ)^(k/2) := by
  have hs := h.2.1
  have ht := (log_stretch hx).1
  have hj := h.2.2.1
  have hv : 2*((log X)^A)^2 ≤ (z:ℝ) := by
    refine le_trans ?_ hj
    rw [mul_add (2:ℕ) A 6,pow_add,mul_comm (2:ℕ) A,pow_mul,
      mul_comm (2:ℝ)]
    refine mul_le_mul (by have := log_natCast_nonneg X; gcongr) ?_ (by norm_num) (by positivity)
    exact hs.trans (le_self_pow₀ (by linarith) (by decide))
  have hc : (z:ℝ) ≤ 2^k :=
    (le_self_pow₀ (by have := h.1; exact_mod_cast (show 1 ≤ z by omega)) (by decide)).trans
      h.2.2.2.2.1
  have hh : (2:ℝ)^k ≤ 2*4^(k/2) := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

lemma mob_upto (hx : 16 ≤ X) (hg : gain z ≤ 2*log X) {n : ℕ} (hn : n < 16*X+1) :
    |mob z n| ≤ 2*log X := by
  have hu := rough_bounds z n
  have hh : Λ n ≤ 2*log X := by
    rcases eq_or_ne n 0 with h|h
    · rw [h,ArithmeticFunction.map_zero]
      exact mul_nonneg (by norm_num) (log_natCast_nonneg X)
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rw [two_mul,← Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show n ≤ X*X by nlinarith))
  rw [mob,abs_le]
  constructor <;> linarith [show 0 ≤ Λ n by positivity]

lemma mob_either (hx : 16 ≤ X) (hg : gain z ≤ 2*log X) :
    cap (embed X (mob z)) (2*log X) := by
  intro x
  unfold embed
  split
  next hh => exact mob_upto hx hg hh
  rw [abs_zero]
  exact mul_nonneg (by norm_num) (log_natCast_nonneg X)

lemma precise_wave (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z k, Level (16*X) z k A →
      gain z ≤ 2*log X ∧ ∀ j : Arena X,
      ‖freq (embed X (mob z)) j‖ ≤ (log X)^3*X/(log X)^A := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (gain_level A)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop (16:ℕ),embed_freq A,
    hg.eventually_ge_atTop 1000000] with X hx hn hu hl
  intro z k h
  change 1000000 ≤ log X at hl
  have hp : 0 < log X := by linarith
  obtain ⟨h₁,h₂⟩ := log_stretch hn
  have hm := (h₀ _ (by omega) z k h).trans h₂
  refine ⟨hm,fun j => (hu z k h j).trans ?_⟩
  calc
    _ ≤ 2*log X * (31000 * (((16*X:ℕ):ℝ)/(log X)^A)) := by gcongr
    _ = 992000 * log X * X / (log X)^A := by push_cast;ring
    _ ≤ _ := by
      rw [show (log X)^3 = (log X)^2 * log X by ring]
      have hh : 992000 ≤ (log X)^2 := by nlinarith
      gcongr

#print axioms precise_wave
#print axioms level_depth
end
end Barycenter.Correlation


-- MSelection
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
variable {X b z k h a m B : ℕ}

def cross (z B h n : ℕ) := mob z n * rough z (n+B+h)

def widthCost (X b : ℕ) := ((X/64:ℕ):ℝ)/((log X)^b)^2

def ControlledCross (z X b : ℕ) :=
  ∀ B : ℕ, ∃ E : Finset ℕ, (E.card:ℝ) ≤ widthCost X b/4 ∧
    ∀ h < X, h∉E → ∀ a≤X, ∀ m ≤ 10*X, ∀ u : ℂ, ‖u‖=1 →
      ‖linearSum (cross z B h) a m u‖ ≤ widthCost X b/4

lemma cap_cross (hx : 16 ≤ X) (hg : gain z ≤ 2*log X) (B h : ℕ) :
    ∀ x<16*X+1, |cross z B h x| ≤ (2*log X)^2 := by
  intro x hu
  obtain ⟨h₁,h₂⟩ := rough_bounds z (x+B+h)
  rw [cross,abs_mul,abs_of_nonneg h₁,sq]
  exact mul_le_mul (mob_upto hx hg hu) (h₂.trans hg) h₁ (by have := gain_pos z; linarith)

lemma embed_cross (X z B h : ℕ) :
    embed X (cross z B h) = embed X (mob z) * lamp z B h := by
  funext x
  simp only [embed,Pi.mul_apply,cross,lamp]
  split <;> simp

lemma spare_room (hx : 128 ≤ X) (hl : 1000000 ≤ log X) (b : ℕ) :
    X / (((log X)^b)^2 * log X) ≤ widthCost X b/4 ∧
    6*(2*log X)^2 / speed b (log X) * (4*X:ℕ) ≤ widthCost X b/4 := by
  have h : (X:ℝ) ≤ 128*((X/64:ℕ):ℝ) := by exact_mod_cast (show X≤128*(X/64) by omega)
  have hp : 0 < log X := by linarith
  unfold widthCost speed
  constructor
  · field_simp
    linarith only [h,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (X/64))]
  rw [pow_add _ (2*b),mul_comm (2:ℕ) b,pow_mul]
  push_cast
  field_simp
  have he : 1000000 ≤ (log X)^2 := by nlinarith
  linarith only [h,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (X/64))]

lemma speed_event (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, speed b (log X) ≤ (4*X:ℕ) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [log_event b,hg.eventually_ge_atTop 2] with X hs hl
  change 2 ≤ log X at hl
  exact (pow_le_pow_right₀ (by linarith : 1 ≤ log X) (by omega : 2*b+4 ≤ 8*b+13)).trans
    (hs.trans (by exact_mod_cast (show X/64 ≤ 4*X by omega)))

lemma cross_narrow (hx : 128 ≤ X) (hl : 1000000 ≤ log X) (hg : gain z ≤ 2*log X)
    (hv : speed b (log X) ≤ (4*X:ℕ))
    (hh : h<X) (he : h ∉ costly (embed X (mob z)) z B X b (log X))
    (ha : a ≤ X) (hm : m ≤ 10*X) (hu : ‖u‖ = 1) :
    ‖linearSum (cross z B h) a m u‖ ≤ widthCost X b/4 := by
  have hs : 1 ≤ speed b (log X) := one_le_pow₀ (by linarith)
  have hw (v : ℂ) (hd : ‖v‖=1) :
      ‖linearSum (cross z B h) 0 (16*X+1) v‖ ≤ ((4*X:ℕ):ℝ)/(speed b (log X))^2 := by
    rw [←tone_embed,embed_cross]
    exact (cheap_tone (short_embed _ _) (by linarith) hh he hd).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (show X≤4*X by omega)) (sq_nonneg _))
  exact (subinterval (by omega : m ≤ 4*(4*X)) (by omega : a+m+4*X ≤ 16*X+1) hs hv
    (by linarith : 1 ≤ 2*log X) (cap_cross (by omega) hg B h) hw hu).trans (spare_room hx hl b).2

theorem cross_level (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z k, Level (16*X) z k (precision b) →
    gain z ≤ 2*log X ∧ ControlledCross z X b := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (128:ℕ),hlog.eventually_ge_atTop 1000000,
    speed_event b,precise_wave (precision b)] with X hx hl hv hu
  change 1000000 ≤ log X at hl
  intro z k h
  obtain ⟨hg,hf⟩ := hu z k h
  obtain ⟨hz,_,hs⟩ := level_size h
  refine ⟨hg,fun B => ⟨costly (embed X (mob z)) z B X b (log X),?_,?_⟩⟩
  · have hn : ((32*X+1:ℕ):ℝ) ≤ log X*X := by
      have h₁ : (128:ℝ) ≤ X := by exact_mod_cast hx
      push_cast
      nlinarith
    have hh := gross_total (short_embed X (mob z)) (by linarith : 2 ≤ log X)
      (mob_either (by omega) hg) hn hz (by nlinarith) hs (level_depth h (by omega)) hf B
    exact (costly_card (by linarith) (by omega) hh).trans (spare_room hx hl b).1
  exact fun _ hh he _ ha _ hm _ hu' => cross_narrow hx hl hg hv hh he ha hm hu'

#print axioms cross_level
end
end Barycenter.Correlation


-- MReverse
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
variable {X b z k a h B : ℕ}

lemma cross_reverse (z X : ℕ) :
    ∃ B : ℕ, ∀ h<X, ∀ n, cross z B (X-1-h) (h+n) = rough z n * mob z (n+h) := by
  let P := X * modP z.primesLE
  have hm : X ≤ P := Nat.le_mul_of_pos_right X (mod_pos
    (fun _ hp => (Nat.mem_primesLE.mp hp).2))
  refine ⟨P-X+1,fun h hh n => ?_⟩
  have he (p : ℕ) (hp : p∈z.primesLE) : p ∣ P :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun l => l) hp) _
  have hs : rough z (n+P) = rough z n := by
    have hi : (∀ p∈z.primesLE, ¬p ∣ n+P) ↔ (∀ p∈z.primesLE, ¬p ∣ n) := by
      apply forall_congr'
      intro p
      apply forall_congr'
      intro hp
      exact not_congr (Nat.dvd_add_left (he p hp))
    simp only [rough,hi]
  rw [cross,show h+n+(P-X+1)+(X-1-h)=n+P by omega,hs,add_comm h,mul_comm]

lemma shift_wave {F G : ℕ → ℝ} (he : ∀ n, G (h+n) = F n) (m : ℕ) (hu : ‖u‖=1) :
    ‖linearSum F 0 m u‖ = ‖linearSum G h m u‖ := by
  have hi : linearSum G h m u = u^h * linearSum F 0 m u := by
    rw [linearSum,linearSum,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [he,zero_add,pow_add]
    ring
  rw [hi,norm_mul,norm_pow,hu,one_pow,one_mul]

def symCross (z h n : ℕ) := rough z n * mob z (n+h)

lemma two_cross (hs : ControlledCross z X b) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ widthCost X b/2 ∧
      ∀ h<X, h∉E → ∀ u : ℂ, ‖u‖=1 →
      ‖linearSum (cross z 0 h) 0 (10*X) u‖ ≤ widthCost X b/4 ∧
      ‖linearSum (symCross z h) 0 (10*X) u‖ ≤ widthCost X b/4 := by
  obtain ⟨B,hB⟩ := cross_reverse z X
  obtain ⟨E₁,h₁,hf⟩ := hs 0
  obtain ⟨E₂,h₂,hg⟩ := hs B
  let F := E₂.image (fun i => X-1-i)
  refine ⟨E₁∪F,?_,?_⟩
  · have hc : (E₁∪F).card ≤ E₁.card + E₂.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have hd : ((E₁∪F).card:ℝ) ≤ E₁.card + (E₂.card:ℝ) := by exact_mod_cast hc
    linarith only [h₁,h₂,hd]
  intro h hh he u hu
  have hi : X-1-h ∉ E₂ := by
    intro hm
    apply he
    exact mem_union_right _ (mem_image.mpr ⟨_,hm,by omega⟩)
  refine ⟨hf h hh (fun ha => he (mem_union_left _ ha)) _ (Nat.zero_le _) _ le_rfl u hu,?_⟩
  rw [shift_wave (F:=symCross z h) (hB h hh) _ hu]
  exact hg _ (by omega) hi _ hh.le _ le_rfl u hu

#print axioms two_cross
end
end Barycenter.Correlation


-- MPure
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
open scoped ArithmeticFunction.vonMangoldt
variable {X b z k h m : ℕ} {E : Finset ℕ}

def pair (z h n : ℕ) := Λ n * Λ (n+h) - rough z n * rough z (n+h)

def Gap (z X b : ℕ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ widthCost X b/2 ∧
    ∀ h < 4*(X/64), h∉E → ∀ u : ℂ, ‖u‖=1 →
      ‖linearSum (pair z h) 0 (10*X) u‖ ≤ widthCost X b/2

def MangoldtGap : Prop :=
  ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z k : ℕ, Level (16*X) z k (precision b) ∧ Gap z X b

lemma split_pair (z h m : ℕ) (u : ℂ) :
    linearSum (delta (mob z) h) 0 m u =
      linearSum (pair z h) 0 m u - linearSum (cross z 0 h) 0 m u -
        linearSum (symCross z h) 0 m u := by
  unfold linearSum
  rw [← sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [delta,mob,pair,cross,symCross,add_zero,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

lemma with_cross (hs : ControlledCross z X b) (hp : Gap z X b) :
    ∃ E : Finset ℕ, Long (mob z) X (X/64) ((log X)^b) E := by
  obtain ⟨E,hE,he⟩ := two_cross hs
  obtain ⟨F,hF,hf⟩ := hp
  refine ⟨E ∪ F,?_,?_⟩
  · have ht : ((E ∪ F).card:ℝ) ≤ (E.card:ℝ)+F.card := by exact_mod_cast card_union_le E F
    exact ht.trans ((add_le_add hE hF).trans_eq (add_halves _))
  intro h hh hu u hv
  obtain ⟨h₁,h₂⟩ := he h (by omega) (fun hi => hu (mem_union_left _ hi)) u hv
  have h₃ := hf h hh (fun hi => hu (mem_union_right _ hi)) u hv
  rw [split_pair]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add h₃ h₁)) h₂).trans_eq ?_
  unfold widthCost
  ring

theorem mangoldt_of_gap (h : MangoldtGap) : MangoldtShifted := by
  intro b
  filter_upwards [h b,cross_level b] with X h₀ h₁
  obtain ⟨z,k,hk,hp⟩ := h₀
  obtain ⟨hg,hs⟩ := h₁ z k hk
  obtain ⟨hz,hd,_⟩ := level_size hk
  obtain ⟨E,he⟩ := with_cross hs hp
  exact ⟨z,E,hz,hd,hg,he⟩

theorem dyadic_of_gap (h : MangoldtGap) : DyadicUniformity :=
  dyadic_of_mangoldt (mangoldt_of_gap h)

#print axioms split_pair
#print axioms mangoldt_of_gap
#print axioms dyadic_of_gap
end
end Barycenter.Correlation


-- MPrimeGap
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
open scoped ArithmeticFunction.vonMangoldt
variable {X b z h m n : ℕ}

def primePair (z h n : ℕ) := theta n * theta (n+h) - rough z n * rough z (n+h)

lemma lambda_theta (n : ℕ) : Λ n - theta n = powers n := by
  have hi := remove_power 0 n
  rw [mob,Pi.sub_apply] at hi
  linarith

lemma both_caps (hx : 11 ≤ X) (hn : n < 11*X) :
    |Λ n| ≤ 2*log X ∧ |theta n| ≤ 2*log X := by
  have hn' : Λ n ≤ 2*log X := by
    rcases eq_or_ne n 0 with h|h
    · rw [h,ArithmeticFunction.map_zero]
      exact mul_nonneg (by norm_num) (log_natCast_nonneg X)
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rw [two_mul,← Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show n ≤ X*X by nlinarith))
  rw [abs_of_nonneg (show 0 ≤ Λ n by positivity),abs_of_nonneg (theta_nonneg _)]
  exact ⟨hn',by linarith [power_pos n,lambda_theta n]⟩

lemma pair_cost (hx : 11 ≤ X) {i : ℕ} (hi : i+h < 11*X) :
    |pair z h i - primePair z h i| ≤ 2*log X*(powers i + powers (i+h)) := by
  have hu := (both_caps hx (by omega : i<11*X)).2
  have hv := (both_caps hx hi).1
  have he : pair z h i - primePair z h i =
      powers i * Λ (i+h) + theta i * powers (i+h) := by
    rw [←lambda_theta,←lambda_theta (i+h)]
    unfold pair primePair
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (power_pos _),abs_of_nonneg (power_pos _),
    mul_add,mul_comm (powers i)]
  exact add_le_add (mul_le_mul_of_nonneg_right hv (power_pos i))
    (mul_le_mul_of_nonneg_right hu (power_pos _))

lemma pair_sum_cost (hx : 11 ≤ X) (hh : h ≤ X)
    (hu : ‖u‖=1) :
    ‖linearSum (pair z h) 0 (10*X) u - linearSum (primePair z h) 0 (10*X) u‖ ≤
      64*Real.sqrt X*(log X)^2 := by
  have hp := log_natCast_nonneg X
  have h₁ := powers_sum hx hh
  have h₂ := powers_sum hx (Nat.zero_le X)
  simp only [add_zero] at h₂
  unfold linearSum
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [zero_add,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_pow,hu,one_pow,mul_one]
  refine (sum_le_sum fun i hi => pair_cost hx (z:=z) (by have := mem_range.mp hi;omega : i+h < 11*X)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have hs : Real.sqrt (11*(X:ℝ)) ≤ 4*Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.sqrt_le_iff]
    norm_num
  have hl : log (11*(X:ℝ)) ≤ 2*log X := by
    rw [two_mul,← Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show 11*X ≤ X*X by nlinarith))
  have hd : 0 ≤ log (11*(X:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 11*X by omega))
  have hr := mul_le_mul hs hl hd (by positivity : 0 ≤ 4*Real.sqrt X)
  have he : (∑ i∈range (10*X),powers i) + (∑ i∈range (10*X),powers (i+h)) ≤
      32*Real.sqrt X*log X := by linarith only [h₁,h₂,hr]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*log X)).trans_eq (by ring)


lemma odd_model (hz : 2 ≤ z) (hh : ¬ 2 ∣ h) (n : ℕ) :
    rough z n * rough z (n+h) = 0 := by
  have ht := Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩
  have hm : 2 ∣ n ∨ 2 ∣ n+h := by omega
  unfold rough
  rcases hm with hr | hr
  · rw [ite_eq_right (show ¬(∀ p∈z.primesLE, ¬p ∣ n) from fun he => he 2 ht hr),zero_mul]
  rw [ite_eq_right (show ¬(∀ p∈z.primesLE, ¬p ∣ n+h) from fun he => he 2 ht hr),mul_zero]

lemma odd_zero (hz : 2 ≤ z) (hh : ¬ 2 ∣ h) (hn : 3 ≤ n) : primePair z h n = 0 := by
  rw [primePair,odd_model hz hh,sub_zero]
  have hp (i : ℕ) (hi : 3 ≤ i) (hd : 2 ∣ i) : theta i = 0 := by
    have hn' : ¬i.Prime := by
      intro h'
      rcases (Nat.dvd_prime h').mp hd with he|he <;> omega
    rw [theta,ite_eq_right hn']
  rcases (show 2 ∣ n ∨ 2 ∣ n+h by omega) with he|he
  · rw [hp _ hn he,zero_mul]
  rw [hp _ (by omega : 3 ≤ n+h) he,mul_zero]

lemma odd_sum_cost (hx : 11 ≤ X) (hz : 2 ≤ z) (hh : ¬ 2 ∣ h) (hs : h ≤ X)
    (hu : ‖u‖=1) :
    ‖linearSum (primePair z h) 0 (10*X) u‖ ≤ 12*Real.sqrt X*(log X)^2 := by
  have ht : linearSum (primePair z h) 0 (10*X) u = linearSum (primePair z h) 0 3 u := by
    symm
    apply sum_subset (range_mono (by omega))
    intro n _ hn
    rw [zero_add,odd_zero hz hh (le_of_not_gt (mt mem_range.mpr hn)),Complex.ofReal_zero,zero_mul]
  rw [ht]
  unfold linearSum
  refine (norm_sum_le _ _).trans ?_
  simp only [zero_add,norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hi (i : ℕ) (hh' : i∈range 3) : |primePair z h i| ≤ (2*log X)^2 := by
    have := mem_range.mp hh'
    rw [primePair,odd_model hz hh,sub_zero,abs_mul,sq]
    exact mul_le_mul (both_caps hx (by omega)).2 (both_caps hx (by omega)).2
      (abs_nonneg _) (mul_nonneg (by norm_num) (log_natCast_nonneg X))
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have h1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤X by omega))
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (log X))]

#print axioms pair_sum_cost
#print axioms odd_sum_cost
end
end Barycenter.Correlation


-- MEven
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
variable {X b z h : ℕ}

def EvenTest (z X b : ℕ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ widthCost X b/4 ∧
    ∀ h < 4*(X/64), 0 < h → 2 ∣ h → h∉E → ∀ u : ℂ, ‖u‖=1 →
      ‖linearSum (primePair z h) 0 (10*X) u‖ ≤ widthCost X b/4

def EvenPrimeGap : Prop :=
  ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z k : ℕ, Level (16*X) z k (precision b) ∧ EvenTest z X b

lemma width_event (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ widthCost X b/4 ∧
      76*Real.sqrt X*(log X)^2 ≤ widthCost X b/4 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [power_event (b+1),hg.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)]
    with X hv hl hx
  change 2 ≤ log X at hl
  have hp : 0 < log X := by linarith
  have hh : 76*Real.sqrt X*(log X)^2 ≤ widthCost X b/4 := by
    rw [widthCost,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    rw [pow_succ (log X) b,mul_pow] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right (show 3 ≤ (log X)^2 by nlinarith)
      (show 0 ≤ Real.sqrt X*(log X)^2*((log X)^b)^2 by positivity)]
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by exact_mod_cast hx)
  refine ⟨le_trans ?_ hh,hh⟩
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hs) (one_le_pow₀ (by linarith))

lemma gap_even (hx : 11 ≤ X) (hz : 2 ≤ z)
    (hw : 1 ≤ widthCost X b/4 ∧ 76*Real.sqrt X*(log X)^2 ≤ widthCost X b/4)
    (hs : EvenTest z X b) : Gap z X b := by
  obtain ⟨E,hE,he⟩ := hs
  refine ⟨insert 0 E,?_,?_⟩
  · have hi : ((insert 0 E).card:ℝ) ≤ E.card + (1:ℝ) := by exact_mod_cast card_insert_le 0 E
    linarith only [hi,hE,hw.1]
  intro h hh hF u hu
  have hv : ‖linearSum (primePair z h) 0 (10*X) u‖ ≤ widthCost X b/4 := by
    by_cases hd : 2 ∣ h
    · have hn : 0 < h := Nat.pos_of_ne_zero (by rintro rfl;exact hF (mem_insert_self _ _))
      exact he h hh hn hd (fun hi => hF (mem_insert_of_mem hi)) u hu
    refine (odd_sum_cost hx hz hd (by omega) hu).trans ?_
    linarith only [hw.2,show 0 ≤ Real.sqrt X*(log X)^2 by positivity]
  have hi := pair_sum_cost (z:=z) hx (by omega : h ≤ X) hu
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hi hv).trans ?_)
  linarith only [hw.2,show 0 ≤ Real.sqrt X*(log X)^2 by positivity]

theorem gap_of_even (hs : EvenPrimeGap) : MangoldtGap := by
  intro b
  filter_upwards [hs b,width_event b,eventually_ge_atTop (11:ℕ)] with X h hw hx
  obtain ⟨z,k,hk,hp⟩ := h
  exact ⟨z,k,hk,gap_even hx (level_size hk).1 hw hp⟩

theorem dyadic_of_even (hs : EvenPrimeGap) : DyadicUniformity :=
  dyadic_of_gap (gap_of_even hs)

#print axioms gap_of_even
#print axioms dyadic_of_even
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

theorem even_rows (h : EvenPrimeGap) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) :=
  quantitative_rows (dyadic_of_even h) a b

theorem even_third (h : EvenPrimeGap) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) :=
  one_third (dyadic_of_even h)

#print axioms even_rows
#print axioms even_third
end
end Barycenter.Correlation
