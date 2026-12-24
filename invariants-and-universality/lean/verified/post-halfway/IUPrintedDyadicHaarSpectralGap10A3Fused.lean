import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Nat.Bits
import IUCantorHaarPrefixDifferentiationStock
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import IUObservationBayesEnergy10A1Stock
import IUSpectralStraightening10A2Stock






section
open Set Function Relation
open scoped Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.DyadicSpectralGap

variable {A J : Type*} [Fintype A] [Fintype J]

def finiteTagEnergy (moves : J→A≃A) (f : A→ℂ) : ℝ :=
  ∑ j,∑ a,‖f (moves j a)-f a‖^2

def finiteTagStep (moves : J→A≃A) (a b : A) : Prop :=
  ∃ j : J,moves j a=b

theorem finiteTagEnergy_nonneg (moves : J→A≃A) (f : A→ℂ) : 0≤finiteTagEnergy moves f :=
  Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))

theorem finiteTag_edge_bound (moves : J→A≃A) (f : A→ℂ) {a b : A}
    (h : finiteTagStep moves a b) : ‖f b-f a‖≤Real.sqrt (finiteTagEnergy moves f) := by
  obtain ⟨j,rfl⟩ := h
  apply Real.le_sqrt_of_sq_le
  refine (Finset.single_le_sum (f:=fun x=>‖f (moves j x)-f x‖^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ a)).trans ?_
  exact Finset.single_le_sum (f:=fun k=>∑ x,‖f (moves k x)-f x‖^2)
    (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Finset.mem_univ j)

theorem finiteTag_path_bound (moves : J→A≃A) {a b : A}
    (h : ReflTransGen (finiteTagStep moves) a b) :
    ∃ d : ℕ,∀ f : A→ℂ,‖f b-f a‖≤d*Real.sqrt (finiteTagEnergy moves f) := by
  induction h with
  | refl =>
    refine ⟨0,?_⟩
    intro f
    simp
  | @tail x y hxy hstep ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d+1,?_⟩
    intro f
    calc
      _ ≤ ‖f y-f x‖+‖f x-f a‖ := by
        rw [show f y-f a=(f y-f x)+(f x-f a) by ring]
        exact norm_add_le _ _
      _ ≤ Real.sqrt (finiteTagEnergy moves f)+d*Real.sqrt (finiteTagEnergy moves f) :=
        add_le_add (finiteTag_edge_bound moves f hstep) (hd f)
      _ = _ := by push_cast; ring

theorem finite_tag_zero_mode_gap [Nonempty A] (moves : J→A≃A)
    (hConn : ∀ a b,ReflTransGen (finiteTagStep moves) a b) :
    ∃ K : ℝ,0<K ∧ ∀ f : A→ℂ,(∑ a,f a)=0→
      (∑ a,‖f a‖^2)≤K*finiteTagEnergy moves f := by
  choose d hd using (fun a b=>finiteTag_path_bound moves (hConn a b))
  let D : ℕ := ∑ a,∑ b,d a b
  let M : ℝ := Fintype.card A
  have hM : 0<M := by
    unfold M
    exact_mod_cast (Fintype.card_pos (α:=A))
  let K : ℝ := max 1 (M*(D:ℝ)^2)
  refine ⟨K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro f hf
  let E := finiteTagEnergy moves f
  have hE : 0≤E := finiteTagEnergy_nonneg moves f
  have hh (a b : A) : ‖f a-f b‖≤(D:ℝ)*Real.sqrt E := by
    refine (hd b a f).trans ?_
    have le : d b a≤D :=
      (Finset.single_le_sum (f:=fun x=>d b x) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f:=fun y=>∑ x,d y x) (fun _ _=>Nat.zero_le _) (Finset.mem_univ b))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (Real.sqrt_nonneg _)
  have hrow (a : A) : ‖f a‖ ≤ (D:ℝ)*Real.sqrt E := by
    have eq : (Fintype.card A:ℂ)*f a=(∑ b : A,(f a-f b)) := by
      rw [Finset.sum_sub_distrib,hf,sub_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hs : M*‖f a‖≤M*((D:ℝ)*Real.sqrt E) := calc
      M*‖f a‖ = ‖(Fintype.card A:ℂ)*f a‖ := by
        rw [norm_mul,Complex.norm_natCast]
      _ ≤ ∑ b : A,‖f a-f b‖ := by rw [eq]; exact norm_sum_le _ _
      _ ≤ ∑ _ : A,(D:ℝ)*Real.sqrt E := Finset.sum_le_sum (fun b _=>hh a b)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact le_of_mul_le_mul_left hs hM
  calc
    _ ≤ ∑ _ : A,(D:ℝ)^2*E := by
      apply Finset.sum_le_sum
      intro a _
      have h := pow_le_pow_left₀ (norm_nonneg _) (hrow a) 2
      rwa [mul_pow,Real.sq_sqrt hE] at h
    _ = (M*(D:ℝ)^2)*E := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE

end InvariantsUniversality.InvariantChoice.DyadicSpectralGap
end

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.DyadicSpectralGap

def centeredFrequency {N : ℕ} {I : Type*} (x : I→ZMod N) (i : I) : ℝ :=
  ((x i).valMinAbs:ℝ)/(N:ℝ)

def frequencyShear {N : ℕ} {I : Type*} (i j : I) (c : ZMod N) (x : I→ZMod N) (k : I) :
    ZMod N := if k=j then x k+c*x i else x k

theorem frequencyShear_fixed {N : ℕ} {I : Type*} {i j : I} (hij : i≠j)
    (c : ZMod N) (x : I→ZMod N) : frequencyShear i j c x i=x i := by
  simp [frequencyShear,hij]

theorem frequencyShear_inverse {N : ℕ} {I : Type*} {i j : I} (hij : i≠j)
    (c : ZMod N) (x : I→ZMod N) :
    frequencyShear i j (-c) (frequencyShear i j c x)=x := by
  ext k
  by_cases h : k=j
  · subst k
    simp [frequencyShear,hij]
  · simp [frequencyShear,h]

def frequencyShearEquiv {N : ℕ} {I : Type*} {i j : I} (hij : i≠j) (c : ZMod N) :
    (I→ZMod N)≃(I→ZMod N) where
  toFun := frequencyShear i j c
  invFun := frequencyShear i j (-c)
  left_inv := frequencyShear_inverse hij c
  right_inv x := by simpa using frequencyShear_inverse hij (-c) x

theorem frequencyShear_add {N : ℕ} {I : Type*} {i j : I} (hij : i≠j)
    (c d : ZMod N) (x : I→ZMod N) :
    frequencyShear i j c (frequencyShear i j d x)=frequencyShear i j (c+d) x := by
  ext k
  by_cases h : k=j
  · subst k
    simp [frequencyShear,hij]
    ring
  · simp [frequencyShear,h]

theorem frequencyShear_natCast_iteration {N : ℕ} {I : Type*} {i j : I} (hij : i≠j)
    (n : ℕ) (x : I→ZMod N) :
    (frequencyShear i j (1:ZMod N))^[n] x=frequencyShear i j (n:ZMod N) x := by
  induction n with
  | zero => ext k; simp [frequencyShear]
  | succ n hn =>
    rw [Function.iterate_succ_apply',hn,frequencyShear_add hij,Nat.cast_succ,add_comm]

theorem centeredFrequency_zero_iff {N : ℕ} [NeZero N] {I : Type*} (x : I→ZMod N) :
    centeredFrequency x=0 ↔ x=0 := by
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  constructor
  · intro h
    ext i
    have h' : ((x i).valMinAbs:ℝ)/(N:ℝ)=0 := congrFun h i
    have eq : (x i).valMinAbs=0 := by exact_mod_cast (div_eq_zero_iff.mp h').resolve_right hN
    exact (ZMod.valMinAbs_eq_zero _).mp eq
  · rintro rfl
    ext i
    simp [centeredFrequency,ZMod.valMinAbs_zero]

theorem centeredFrequency_small_shear_exact {N : ℕ} [NeZero N] {I : Type*} {i j : I}
    (hij : i≠j) {m : ℕ} (r : Fin m) (x : I→ZMod N)
    (hSmall : ∀ k,|centeredFrequency x k|<1/(8*((m:ℝ)+1))) :
    centeredFrequency (frequencyShear i j (3*(r:ℕ)) x) i=centeredFrequency x i ∧
      centeredFrequency (frequencyShear i j (3*(r:ℕ)) x) j=
        centeredFrequency x j+3*(r:ℕ)*centeredFrequency x i := by
  refine ⟨congrArg (fun y : ZMod N=>(y.valMinAbs:ℝ)/(N:ℝ))
    (frequencyShear_fixed hij _ _),?_⟩
  let a : ℤ := (x j).valMinAbs+3*((r:ℕ):ℤ)*(x i).valMinAbs
  let s := frequencyShear i j (3*(r:ℕ)) x j
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcoord : (a:ℝ)/(N:ℝ)=centeredFrequency x j+3*(r:ℕ)*centeredFrequency x i := by
    unfold a centeredFrequency
    push_cast
    ring
  have hr : ((r:ℕ):ℝ)<m := by exact_mod_cast r.isLt
  let c := 1/(8*((m:ℝ)+1))
  have hc : 0<c := by dsimp [c]; positivity
  have ht : |(a:ℝ)/(N:ℝ)|<1/2 := by
    rw [hcoord]
    calc
      _ ≤ |centeredFrequency x j|+|3*((r:ℕ):ℝ)*centeredFrequency x i| := abs_add_le _ _
      _ = |centeredFrequency x j|+3*((r:ℕ):ℝ)*|centeredFrequency x i| := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤3*((r:ℕ):ℝ))]
      _ < c+3*((r:ℕ):ℝ)*c := add_lt_add_of_lt_of_le (hSmall j)
        (mul_le_mul_of_nonneg_left (hSmall i).le (by positivity))
      _ ≤ (4*((m:ℝ)+1))*c := by
        have hh := mul_le_mul_of_nonneg_right (show 1+3*((r:ℕ):ℝ)≤4*((m:ℝ)+1) by
          linarith [show (0:ℝ)≤(m:ℝ) from Nat.cast_nonneg m]) hc.le
        linarith
      _ = 1/2 := by
        unfold c
        field_simp
        ring
  have ha : s.valMinAbs=a := by
    apply (ZMod.valMinAbs_spec _ _).2
    refine ⟨?_,?_⟩
    · unfold s a frequencyShear
      simp [ZMod.coe_valMinAbs]
    · have hb := abs_lt.mp ht
      refine ⟨?_,?_⟩
      · exact_mod_cast (show -(N:ℝ)<(a:ℝ)*2 from by linarith [(lt_div_iff₀ hN).1 hb.1])
      · exact_mod_cast (show (a:ℝ)*2≤(N:ℝ) from by linarith [(div_lt_iff₀ hN).1 hb.2])
  change (s.valMinAbs:ℝ)/(N:ℝ)=_
  rw [ha,hcoord]

end InvariantsUniversality.InvariantChoice.DyadicSpectralGap
end

@[expose] public section
open Set
open scoped Classical ComplexConjugate
noncomputable section
namespace InvariantsUniversality.InvariantChoice.DyadicSpectralGap

def realCirclePhase (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*t : ℝ):ℂ)*Complex.I)

theorem realCirclePhase_re (t : ℝ) : (realCirclePhase t).re=Real.cos (2*Real.pi*t) := by
  unfold realCirclePhase
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]

theorem realCirclePhase_norm (t : ℝ) : ‖realCirclePhase t‖=1 := by
  simp [realCirclePhase,Complex.norm_exp,Complex.mul_re]

theorem realCirclePhase_ne_one {t : ℝ} (hn : t≠0) (hL : -1<t) (hU : t<1) :
    realCirclePhase t≠1 := by
  intro h
  have e : (realCirclePhase t).re=1 := congrArg Complex.re h
  rw [realCirclePhase_re] at e
  have hp := Real.pi_pos
  have p : 0<(2*Real.pi) := by positivity
  have h1 : -(2*Real.pi)<(2*Real.pi)*t := by
    have hh := mul_lt_mul_of_pos_left hL p
    linarith
  have h2 : (2*Real.pi)*t<2*Real.pi := by
    simpa using mul_lt_mul_of_pos_left hU p
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp e
  exact hn ((mul_eq_zero.mp hz).resolve_left p.ne')

theorem realCirclePhase_primitive_gap {ε : ℝ} (hε : 0<ε) (hε' : ε≤1/2) :
    ∃ c : ℝ,0<c ∧ ∀ t, (ε≤|t| ∧ |t|≤1/2)→c≤‖realCirclePhase t-1‖^2 := by
  let S : Set ℝ := {t | ε≤|t| ∧ |t|≤1/2}
  have hc : IsCompact S := by
    have e : S=Icc (-1/2) (1/2) ∩ {t | ε≤|t|} := by
      ext t
      simp only [S,mem_ofPred_eq,mem_inter_iff,mem_Icc,neg_div]
      exact ⟨fun h=>⟨abs_le.mp h.2,h.1⟩,fun h=>⟨h.2,abs_le.mpr h.1⟩⟩
    rw [e]
    exact isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hn : S.Nonempty := by
    refine ⟨ε,?_⟩
    change ε≤|ε| ∧ |ε|≤1/2
    rw [abs_of_pos hε]
    exact ⟨le_rfl,hε'⟩
  have hf : Continuous (fun t=>‖realCirclePhase t-1‖^2) := by
    unfold realCirclePhase
    fun_prop
  obtain ⟨t,ht,hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  refine ⟨‖realCirclePhase t-1‖^2,?_,fun u hu=>hmin hu⟩
  have ht0 : t≠0 := fun h=>by
    have h' := ht.1
    rw [h,abs_zero] at h'
    exact hε.not_ge h'
  have hi := abs_le.mp ht.2
  have hne := realCirclePhase_ne_one ht0 (by linarith [hi.1]) (by linarith [hi.2])
  have hh := norm_pos_iff.2 (sub_ne_zero.mpr hne)
  positivity

def cyclicPhase {N : ℕ} (a : ZMod N) : ℂ :=
  realCirclePhase ((a.val:ℝ)/(N:ℝ))

theorem cyclicPhase_eq_pow {N : ℕ} [NeZero N] (a : ZMod N) :
    cyclicPhase a = (realCirclePhase (1/(N:ℝ)))^a.val := by
  rw [cyclicPhase, realCirclePhase, realCirclePhase, ←Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem cyclicPhase_base_pow {N : ℕ} [NeZero N] :
    (realCirclePhase (1/(N:ℝ)))^N=1 := by
  rw [realCirclePhase,←Complex.exp_nat_mul,←Complex.exp_two_pi_mul_I]
  push_cast
  congr 1
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem cyclicPhase_add {N : ℕ} [NeZero N] (a b : ZMod N) :
    cyclicPhase (a+b)=cyclicPhase a * cyclicPhase b := by
  rw [cyclicPhase_eq_pow,cyclicPhase_eq_pow,cyclicPhase_eq_pow,ZMod.val_add,←pow_add]
  let z := realCirclePhase (1/(N:ℝ))
  have hz : z^N=1 := cyclicPhase_base_pow
  calc
    z^((a.val+b.val)%N) = z^((a.val+b.val)%N)*(z^N)^((a.val+b.val)/N) := by simp [hz]
    _=z^(a.val+b.val) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]

theorem cyclicPhase_norm {N : ℕ} (a : ZMod N) : ‖cyclicPhase a‖=1 := realCirclePhase_norm _

theorem cyclicPhase_zero {N : ℕ} : cyclicPhase (0:ZMod N)=1 := by
  simp [cyclicPhase,realCirclePhase]

theorem cyclicPhase_ne_one {N : ℕ} [NeZero N] {a : ZMod N} (ha : a≠0) : cyclicPhase a≠1 := by
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha' : 0<(a.val:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h=>ha ((ZMod.val_eq_zero a).1 h))
  have hl : (a.val:ℝ)/N<1 := (div_lt_one hN).2 (by exact_mod_cast ZMod.val_lt a)
  exact realCirclePhase_ne_one (div_pos ha' hN).ne' (by linarith [div_pos ha' hN]) hl

theorem cyclic_orthogonality_sum {N : ℕ} [NeZero N] (a : ZMod N) :
    (∑ k : ZMod N,cyclicPhase (a*k))=if a=0 then (N:ℂ) else 0 := by
  by_cases ha : a=0
  · simp [ha,cyclicPhase_zero]
  · rw [ite_eq_right ha]
    let S := ∑ k : ZMod N,cyclicPhase (a*k)
    have e : (∑ k : ZMod N,cyclicPhase (a*(k+1)))=S :=
      Fintype.sum_equiv (Equiv.addRight (1:ZMod N)) _ _ (fun _=>rfl)
    have e' : S*cyclicPhase a=S := by
      calc
        S*cyclicPhase a=(∑ k : ZMod N,cyclicPhase (a*(k+1))) := by
          unfold S
          rw [Finset.sum_mul]
          simp_rw [mul_add,mul_one,cyclicPhase_add]
        _ = S := e
    have hz : S*(cyclicPhase a-1)=0 := by rw [mul_sub,e',mul_one,sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (cyclicPhase_ne_one ha))


variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I]

def frequencyCharacter (ξ x : I→ZMod N) : ℂ :=
  cyclicPhase (∑ i,ξ i*x i)

omit [NeZero N] in
theorem frequencyCharacter_symm (ξ x : I→ZMod N) :
    frequencyCharacter ξ x = frequencyCharacter x ξ := by
  unfold frequencyCharacter
  simp_rw [mul_comm]

theorem frequencyCharacter_add (ξ x y : I→ZMod N) :
    frequencyCharacter ξ (x+y)=frequencyCharacter ξ x*frequencyCharacter ξ y := by
  simp only [frequencyCharacter,Pi.add_apply,mul_add,Finset.sum_add_distrib,cyclicPhase_add]

omit [NeZero N] in
theorem frequencyCharacter_zero (ξ : I→ZMod N) : frequencyCharacter ξ 0=1 := by
  simp [frequencyCharacter,cyclicPhase_zero]

omit [NeZero N] in
theorem frequencyCharacter_norm (ξ x : I→ZMod N) : ‖frequencyCharacter ξ x‖=1 :=
  cyclicPhase_norm _

theorem frequencyCharacter_neg (ξ x : I→ZMod N) :
    frequencyCharacter ξ (-x)=conj (frequencyCharacter ξ x) := by
  have h1 : frequencyCharacter ξ x*frequencyCharacter ξ (-x)=1 := by
    rw [←frequencyCharacter_add,add_neg_cancel,frequencyCharacter_zero]
  have h2 : frequencyCharacter ξ x*conj (frequencyCharacter ξ x)=1 := by
    rw [Complex.mul_conj,←Complex.sq_norm,frequencyCharacter_norm,one_pow,Complex.ofReal_one]
  have hne : frequencyCharacter ξ x≠0 := by
    intro h
    have e := frequencyCharacter_norm ξ x
    rw [h,norm_zero] at e
    exact zero_ne_one e
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

theorem frequencyCharacter_sub (ξ x y : I→ZMod N) :
    frequencyCharacter ξ (x-y)=frequencyCharacter ξ x*conj (frequencyCharacter ξ y) := by
  rw [sub_eq_add_neg,frequencyCharacter_add,frequencyCharacter_neg]

theorem nonzero_frequency_detected {ξ : I→ZMod N} (hξ : ξ≠0) :
    ∃ x : I→ZMod N,frequencyCharacter ξ x≠1 := by
  obtain ⟨i,hi⟩ : ∃ i, ξ i≠0 := by
    by_contra! h
    exact hξ (funext h)
  let e : I→ZMod N := fun j=>if j=i then 1 else 0
  refine ⟨e,?_⟩
  have h : (∑ j,ξ j*e j)=ξ i := by
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ h
      simp [e,h]
    · simp
  rw [frequencyCharacter,h]
  exact cyclicPhase_ne_one hi

theorem finite_frequency_character_orthogonality (ξ : I→ZMod N) :
    (∑ x : I→ZMod N,frequencyCharacter ξ x)=
      if ξ=0 then (Fintype.card (I→ZMod N):ℂ) else 0 := by
  by_cases h : ξ=0
  · subst ξ
    simp [frequencyCharacter_symm,frequencyCharacter_zero]
  · rw [ite_eq_right h]
    obtain ⟨x,hx⟩ := nonzero_frequency_detected h
    let S := ∑ y : I→ZMod N,frequencyCharacter ξ y
    have e : (∑ y : I→ZMod N,frequencyCharacter ξ (y+x))=S :=
      Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _=>rfl)
    have e' : S*frequencyCharacter ξ x=S := by
      calc
        S*frequencyCharacter ξ x=(∑ y : I→ZMod N,frequencyCharacter ξ (y+x)) := by
          unfold S
          rw [Finset.sum_mul]
          simp_rw [frequencyCharacter_add]
        _ = S := e
    have hz : S*(frequencyCharacter ξ x-1)=0 := by rw [mul_sub,e',mul_one,sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hx)

def finiteDFT (f : (I→ZMod N)→ℂ) (ξ : I→ZMod N) : ℂ :=
  ∑ x, f x*frequencyCharacter ξ (-x)

theorem finiteDFT_parseval (f : (I→ZMod N)→ℂ) :
    (∑ ξ,‖finiteDFT f ξ‖^2)=(Fintype.card (I→ZMod N):ℝ)*∑ x,‖f x‖^2 := by
  have hTerm (ξ x y : I→ZMod N) :
      (f x*frequencyCharacter ξ (-x))*conj (f y*frequencyCharacter ξ (-y))=
        (f x*conj (f y))*frequencyCharacter ξ (y-x) := by
    rw [map_mul,←frequencyCharacter_neg,neg_neg,sub_eq_add_neg,frequencyCharacter_add]
    ring
  have hOuter (ξ : I→ZMod N) : finiteDFT f ξ*conj (finiteDFT f ξ)=
      ∑ x,∑ y,(f x*conj (f y))*frequencyCharacter ξ (y-x) := by
    simp only [finiteDFT,map_sum,Finset.sum_mul,Finset.mul_sum,hTerm]
    rw [Finset.sum_comm]
  have hComplex : (∑ ξ,finiteDFT f ξ*conj (finiteDFT f ξ))=
      (Fintype.card (I→ZMod N):ℂ)*∑ x,f x*conj (f x) := by
    simp_rw [hOuter]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (f:=fun ξ y=>(f _*conj (f y))*frequencyCharacter ξ (y-_)),
      ←Finset.mul_sum]
    calc
      _ = ∑ x,∑ y,(f x*conj (f y))*(if y=x then (Fintype.card (I→ZMod N):ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        congr 1
        simp_rw [frequencyCharacter_symm _ (y-x)]
        simp only [finite_frequency_character_orthogonality,sub_eq_zero]
      _ = _ := by
        simp [mul_ite,Finset.mul_sum,mul_comm]
  have h := congrArg Complex.re hComplex
  simp_rw [Complex.mul_conj,←Complex.sq_norm,←Complex.ofReal_sum] at h
  rw [←Complex.ofReal_natCast,←Complex.ofReal_mul] at h
  exact h

theorem finiteDFT_add_shift (f : (I→ZMod N)→ℂ) (ξ a : I→ZMod N) :
    finiteDFT (fun x=>f (x+a)) ξ=frequencyCharacter ξ a*finiteDFT f ξ := by
  unfold finiteDFT
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  change f (x+a)*frequencyCharacter ξ (-x)=
    frequencyCharacter ξ a*(f (x+a)*frequencyCharacter ξ (-(x+a)))
  have h := frequencyCharacter_add ξ a (-(x+a))
  have e : a+(-(x+a))=-x := by abel
  rw [e] at h
  rw [h]
  ring



variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I]

theorem realCirclePhase_add_one (t : ℝ) : realCirclePhase (t+1)=realCirclePhase t := by
  unfold realCirclePhase
  have e : (((2*Real.pi*(t+1):ℝ):ℂ)*Complex.I)=
      (((2*Real.pi*t:ℝ):ℂ)*Complex.I)+2*(Real.pi:ℂ)*Complex.I := by push_cast; ring
  rw [e,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem cyclicPhase_centered {a : ZMod N} :
    cyclicPhase a=realCirclePhase ((a.valMinAbs:ℝ)/(N:ℝ)) := by
  have e := ZMod.val_eq_ite_valMinAbs a
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  unfold cyclicPhase
  by_cases ha : a.val≤N/2
  · have h : (a.val:ℝ)=(a.valMinAbs:ℝ) := by
      exact_mod_cast (show (a.val:ℤ)=a.valMinAbs by simpa [ha] using e)
    rw [h]
  · have h : (a.val:ℝ)=(a.valMinAbs:ℝ)+(N:ℝ) := by
      exact_mod_cast (show (a.val:ℤ)=a.valMinAbs+(N:ℤ) by simpa [ha] using e)
    rw [h,add_div,div_self hN,realCirclePhase_add_one]

omit [NeZero N] in
theorem finiteDot_shear_pairing {i j : I} (c : ZMod N) (x ξ : I→ZMod N) :
    (∑ k,ξ k*frequencyShear i j c x k)=(∑ k,frequencyShear j i c ξ k*x k) := by
  have h₁ (k : I) : ξ k*frequencyShear i j c x k =
      ξ k*x k + if k=j then ξ j*c*x i else 0 := by
    by_cases h : k=j
    · subst k
      simp [frequencyShear]
      ring
    · simp [frequencyShear,h]
  have h₂ (k : I) : frequencyShear j i c ξ k*x k =
      ξ k*x k + if k=i then c*ξ j*x i else 0 := by
    by_cases h : k=i
    · subst k
      simp [frequencyShear]
      ring
    · simp [frequencyShear,h]
  simp_rw [h₁,h₂,Finset.sum_add_distrib]
  simp [mul_comm (ξ j) c]

omit [NeZero N] in
theorem frequencyCharacter_shear_pairing {i j : I}
    (c : ZMod N) (x ξ : I→ZMod N) :
    frequencyCharacter ξ (frequencyShear i j c x)=
      frequencyCharacter (frequencyShear j i c ξ) x := by
  unfold frequencyCharacter
  rw [finiteDot_shear_pairing]

omit [NeZero N] [Fintype I] in
theorem frequencyShear_neg_apply {i j : I} (c : ZMod N) (x : I→ZMod N) :
    frequencyShear i j c (-x)=-(frequencyShear i j c x) := by
  ext k
  by_cases h : k=j
  · subst k
    simp [frequencyShear,neg_add_rev]
    ring
  · simp [frequencyShear,h]

theorem finiteDFT_shear_shift {i j : I} (hij : i≠j) (c : ZMod N)
    (f : (I→ZMod N)→ℂ) (ξ : I→ZMod N) :
    finiteDFT (fun x=>f (frequencyShear i j c x)) ξ=
      finiteDFT f (frequencyShear j i (-c) ξ) := by
  unfold finiteDFT
  apply Fintype.sum_equiv (frequencyShearEquiv hij c)
  intro x
  change f (frequencyShear i j c x)*frequencyCharacter ξ (-x)=
    f (frequencyShear i j c x)*frequencyCharacter (frequencyShear j i (-c) ξ) (-(frequencyShear i j c x))
  have e := frequencyShear_inverse hij.symm (-c) ξ
  rw [neg_neg] at e
  rw [←frequencyShear_neg_apply,frequencyCharacter_shear_pairing,e]

theorem finiteDFT_sub (f g : (I→ZMod N)→ℂ) (ξ : I→ZMod N) :
    finiteDFT (f-g) ξ=finiteDFT f ξ-finiteDFT g ξ := by
  simp [finiteDFT,sub_mul,Finset.sum_sub_distrib]

theorem coordinate_frequency_detects_translation (ξ : I→ZMod N) (i : I) :
    frequencyCharacter ξ (fun k=>if k=i then 1 else 0)=
      realCirclePhase (centeredFrequency ξ i) := by
  unfold frequencyCharacter
  rw [Finset.sum_eq_single i]
  · simp only [ite_true,mul_one]
    exact cyclicPhase_centered
  · intro k _ hk
    simp [hk]
  · simp


theorem squared_mass_change {J : Type*} [Fintype J] (f g : J→ℂ)
    (hf : (∑ j,‖f j‖^2)≤1) (hg : (∑ j,‖g j‖^2)≤1) (A : Finset J) :
    (∑ j∈A,‖f j‖^2)≤(∑ j∈A,‖g j‖^2)+
      2*Real.sqrt (∑ j,‖f j-g j‖^2) := by
  let a (j : J) := ‖f j-g j‖
  let b (j : J) := ‖f j‖+‖g j‖
  have ha (j : J) : 0≤a j := norm_nonneg _
  have hb (j : J) : 0≤b j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hx (j : J) : ‖f j‖^2-‖g j‖^2≤a j*b j := by
    have h := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (abs_norm_sub_norm_le (f j) (g j))) (hb j)
    change (‖f j‖-‖g j‖)*(‖f j‖+‖g j‖)≤a j*b j at h
    nlinarith
  have hA : (∑ j∈A,a j^2)≤∑ j,a j^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  have hB : (∑ j∈A,b j^2)≤4 := calc
    _ ≤ ∑ j,b j^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
    _ ≤ ∑ j,(2*‖f j‖^2+2*‖g j‖^2) := Finset.sum_le_sum (fun j _=>by
      change (‖f j‖+‖g j‖)^2≤_
      nlinarith [sq_nonneg (‖f j‖-‖g j‖)])
    _ ≤ 4 := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]; linarith
  have hCs : (∑ j∈A,a j*b j)^2≤4*(∑ j,a j^2) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq A a b
    exact hc.trans ((mul_le_mul hA hB (Finset.sum_nonneg fun _ _=>sq_nonneg _)
      (Finset.sum_nonneg fun _ _=>sq_nonneg _)).trans_eq (mul_comm _ _))
  have hR : (∑ j∈A,a j*b j)≤2*Real.sqrt (∑ j,a j^2) := by
    have hnn : 0≤∑ j,a j^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hc : (∑ j∈A,a j*b j)^2≤(2*Real.sqrt (∑ j,a j^2))^2 := by
      calc
        _ ≤ 4*∑ j,a j^2 := hCs
        _ = _ := by rw [mul_pow,Real.sq_sqrt hnn]; norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hc
  have hs := Finset.sum_le_sum (s:=A) (fun j _=>hx j)
  rw [Finset.sum_sub_distrib] at hs
  exact sub_le_iff_le_add.mp (hs.trans hR) |>.trans_eq (add_comm _ _)


open MeasureTheory
open scoped ENNReal

variable {A Ω : Type*} [Fintype A] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def spectralCutMass (f : A×Ω→ℂ) (S : Set Ω) : ℝ :=
  ∑ z∈Finset.univ.filter (fun z : A×Ω=>z.2∈S),‖f z‖^2

def spectralProbability (f : A×Ω→ℂ) : Measure Ω :=
  ∑ z : A×Ω, ENNReal.ofReal (‖f z‖^2) • Measure.dirac z.2

theorem spectralProbability_cut (f : A×Ω→ℂ) (S : Set Ω) :
    spectralProbability f S=ENNReal.ofReal (spectralCutMass f S) := by
  let mS := (Set.toFinite S).measurableSet
  rw [spectralProbability,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ mS,smul_eq_mul]
  rw [spectralCutMass,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : z.2∈S <;> simp [h]

theorem spectralProbability_isProbability (f : A×Ω→ℂ)
    (hf : (∑ z,‖f z‖^2)=1) : IsProbabilityMeasure (spectralProbability f) := by
  constructor
  rw [spectralProbability_cut,spectralCutMass]
  simpa using congrArg ENNReal.ofReal hf

theorem spectralProbability_perm_mass (f : A×Ω→ℂ) (e : A≃A) (T : Ω≃Ω) (S : Set Ω) :
    spectralProbability (fun z=>f (e z.1,T z.2)) S=spectralProbability f (T '' S) := by
  rw [spectralProbability_cut,spectralProbability_cut]
  congr 1
  simp only [spectralCutMass,Finset.sum_filter]
  exact Fintype.sum_equiv (e.prodCongr T) _ _ (fun z=>by simp [Prod.map])

theorem spectralProbability_defect
    (f : A×Ω→ℂ) (hf : (∑ z,‖f z‖^2)=1) (e : A≃A) (T : Ω≃Ω) (S : Set Ω) :
    spectralProbability f S≤spectralProbability f (T '' S)+
      ENNReal.ofReal (2*Real.sqrt (∑ z,‖f z-f (e z.1,T z.2)‖^2)) := by
  let g (z : A×Ω) := f (e z.1,T z.2)
  have hg : (∑ z,‖g z‖^2)=1 :=
    (Fintype.sum_equiv (e.prodCongr T) _ _ (fun _=>rfl)).trans hf
  have h := squared_mass_change f g hf.le hg.le (Finset.univ.filter (fun z : A×Ω=>z.2∈S))
  change spectralCutMass f S≤spectralCutMass g S+_ at h
  rw [←spectralProbability_perm_mass f e T S,spectralProbability_cut,spectralProbability_cut]
  change ENNReal.ofReal (spectralCutMass f S)≤ENNReal.ofReal (spectralCutMass g S)+
    ENNReal.ofReal (2*Real.sqrt (∑ z,‖f z-g z‖^2))
  have hG : 0≤spectralCutMass g S := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  rw [←ENNReal.ofReal_add hG (by positivity)]
  exact ENNReal.ofReal_le_ofReal h


section SectorPacking
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
def dominantSector (ξ : Ω→I→ℝ) (U : Set Ω) (i : I) : Set Ω :=
  {x | x∈U ∧ ξ x i≠0 ∧ ∀ k,|ξ x k|≤|ξ x i|}

theorem dominantSector_measurable {ξ : Ω→I→ℝ} (hξ : ∀ i,Measurable (fun x=>ξ x i))
    {U : Set Ω} (hU : MeasurableSet U) (i : I) :
    MeasurableSet (dominantSector ξ U i) := by
  have e : dominantSector ξ U i=
      U ∩ ((fun x=>ξ x i) ⁻¹' {0})ᶜ ∩ ⋂ k,{x | |ξ x k|≤|ξ x i|} := by
    ext x
    simp only [dominantSector,mem_ofPred_eq,mem_inter_iff,mem_compl_iff,mem_preimage,
      mem_singleton_iff,mem_iInter,and_assoc]
  rw [e]
  exact (hU.inter (hξ i (measurableSet_singleton 0)).compl).inter
    (MeasurableSet.iInter (fun k=>measurableSet_le (continuous_abs.measurable.comp (hξ k)) (continuous_abs.measurable.comp (hξ i))))

omit [MeasurableSpace Ω] in
theorem subset_union_dominantSector [Nonempty I] {ξ : Ω→I→ℝ} {U : Set Ω}
    (hξ : ∀ x∈U,ξ x≠0) : U⊆⋃ i,dominantSector ξ U i := by
  intro x hx
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i=>|ξ x i|) Finset.univ_nonempty
  have htop (k : I) : |ξ x k|≤|ξ x i| := hi k (Finset.mem_univ _)
  have hne : ξ x i≠0 := by
    intro hn
    apply hξ x hx
    ext k
    have h := htop k
    rw [hn,abs_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  exact mem_iUnion.mpr ⟨i,hx,hne,htop⟩

omit [Fintype I] [MeasurableSpace Ω] in
theorem shear_sector_ratio {ξ : Ω→I→ℝ} {U : Set Ω} {i j : I} {r : ℕ}
    {x y : Ω} (hx : x∈dominantSector ξ U i)
    (hi : ξ y i=ξ x i) (hj : ξ y j=ξ x j+3*r*ξ x i) :
    ξ y j/ξ y i∈Icc (3*(r:ℝ)-1) (3*(r:ℝ)+1) := by
  have h0 : ξ x i≠0 := hx.2.1
  have h : |ξ x j/ξ x i|≤1 := by
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr h0)).2 (hx.2.2 j)
  have he : ξ y j/ξ y i=ξ x j/ξ x i+3*r := by
    rw [hi,hj,add_div,mul_div_cancel_right₀ _ h0]
  rw [he]
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem shear_ratio_bands_disjoint {r s : ℕ} (hne : r≠s) :
    Disjoint (Icc (3*(r:ℝ)-1) (3*(r:ℝ)+1)) (Icc (3*(s:ℝ)-1) (3*(s:ℝ)+1)) := by
  apply Set.disjoint_left.2
  intro x hX hY
  rcases lt_or_gt_of_ne hne with h|h
  · have le : (r:ℝ)+1≤s := by exact_mod_cast h
    linarith [hX.2,hY.1]
  · have le : (s:ℝ)+1≤r := by exact_mod_cast h
    linarith [hY.2,hX.1]

theorem small_frequency_sector_packing [Nonempty I] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ξ : Ω→I→ℝ) (hξm : ∀ i,Measurable (fun x=>ξ x i))
    (U : Set Ω) (hU : MeasurableSet U) (hξ : ∀ x∈U,ξ x≠0)
    (m : ℕ) (j : I→I) (T : I→Fin m→Ω→Ω) (hT : ∀ i r,MeasurableEmbedding (T i r))
    (hExact : ∀ i r x,x∈U →
      ξ (T i r x) i=ξ x i ∧ ξ (T i r x) (j i)=ξ x (j i)+3*(r:ℕ)*ξ x i)
    (δ : ℝ≥0∞)
    (hApprox : ∀ i r,ν (dominantSector ξ U i)≤ν ((T i r) '' (dominantSector ξ U i))+δ) :
    (m:ℝ≥0∞)*ν U≤ (Fintype.card I:ℝ≥0∞)*(1+(m:ℝ≥0∞)*δ) := by
  let P := dominantSector ξ U
  have cap (i : I) : (m:ℝ≥0∞)*ν (P i)≤1+(m:ℝ≥0∞)*δ := by
    let D (r : Fin m) := T i r '' P i
    have hD (r : Fin m) : MeasurableSet (D r) :=
      (hT i r).measurableSet_image' (dominantSector_measurable hξm hU i)
    have hDisj : Pairwise (fun r s=>Disjoint (D r) (D s)) := by
      intro r s hrs
      apply Set.disjoint_left.2
      rintro x ⟨y,hy,rfl⟩ ⟨z,hz,e⟩
      have hr := hExact i r y hy.1
      have hs := hExact i s z hz.1
      have hR := shear_sector_ratio (j:=j i) hy hr.1 hr.2
      have hS := shear_sector_ratio (j:=j i) hz hs.1 hs.2
      rw [e] at hS
      exact Set.disjoint_left.1 (shear_ratio_bands_disjoint
        (show (r:ℕ)≠(s:ℕ) from fun h=>hrs (Fin.ext h))) hR hS
    have hsum : (∑ r : Fin m,ν (D r))≤1 := by
      have e := measure_iUnion (μ:=ν) hDisj hD
      rw [tsum_fintype] at e
      rw [←e,←measure_univ (μ:=ν)]
      exact measure_mono (subset_univ _)
    have h₁ : (∑ _ : Fin m,ν (P i))≤∑ r : Fin m,(ν (D r)+δ) :=
      Finset.sum_le_sum (fun r _=>hApprox i r)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
    exact h₁.trans (add_le_add hsum le_rfl)
  have hcov : ν U≤∑ i,ν (P i) :=
    (measure_mono (subset_union_dominantSector hξ)).trans (by
      simpa only [tsum_fintype] using (measure_iUnion_le (μ:=ν) P))
  calc
    _ ≤ (m:ℝ≥0∞)*∑ i,ν (P i) := by gcongr
    _ = ∑ i,(m:ℝ≥0∞)*ν (P i) := Finset.mul_sum _ _ _
    _ ≤ ∑ _ : I,(1+(m:ℝ≥0∞)*δ) := Finset.sum_le_sum (fun i _=>cap i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end SectorPacking
section ModSmallPacking
variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I] [Nontrivial I]
  [MeasurableSpace (I→ZMod N)] [MeasurableSingletonClass (I→ZMod N)]
def smallNonzeroFrequencies (m : ℕ) : Set (I→ZMod N) :=
  {x | x≠0 ∧ ∀ i, |centeredFrequency x i|<1/(8*((m:ℝ)+1))}
theorem measure_image_iterate_defect
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (T : Ω→Ω) (δ : ℝ≥0∞)
    (hT : ∀ E : Set Ω,ν E≤ν (T '' E)+δ) (E : Set Ω) (n : ℕ) :
    ν E≤ν ((T^[n]) '' E)+(n:ℝ≥0∞)*δ := by
  induction n with
  | zero => simp
  | succ n hn =>
    have hh := add_le_add (hT ((T^[n]) '' E)) (le_refl ((n:ℝ≥0∞)*δ))
    refine hn.trans (hh.trans ?_)
    have e : T '' ((T^[n]) '' E)=(T^[n+1]) '' E := by
      rw [←image_comp]
      congr 1
      funext x
      exact (Function.iterate_succ_apply' T n x).symm
    rw [e,Nat.cast_succ,add_mul,one_mul]
    exact (show _ = _ from by ac_rfl).le

theorem small_nonzero_frequency_bound
    (ν : Measure (I→ZMod N)) [IsProbabilityMeasure ν] (m : ℕ) (δ : ℝ≥0∞)
    (hδ : ∀ i j : I,i≠j→∀ E : Set (I→ZMod N),
      ν E≤ν (frequencyShear i j 1 '' E)+δ) :
    (m:ℝ≥0∞)*ν (smallNonzeroFrequencies m)≤
      (Fintype.card I:ℝ≥0∞)*(1+(m:ℝ≥0∞)*((3*(m:ℝ≥0∞))*δ)) := by
  let U : Set (I→ZMod N) := smallNonzeroFrequencies m
  have hChoice (i : I) : ∃ j : I,i≠j := exists_ne i |>.imp (fun _ h=>h.symm)
  choose j hj using hChoice
  let T (i : I) (r : Fin m) := frequencyShear i (j i) ((3*(r:ℕ):ℕ):ZMod N)
  have hEmb (i : I) (r : Fin m) : MeasurableEmbedding (T i r) := by
    refine ⟨(frequencyShearEquiv (hj i) _).injective,fun E _=>?_,fun E _=>?_⟩
    · exact (Set.toFinite _).measurableSet
    · exact (Set.toFinite _).measurableSet
  have hId (i : I) (r : Fin m) (x : I→ZMod N) (hx : x∈U) :
      centeredFrequency (T i r x) i=centeredFrequency x i ∧
      centeredFrequency (T i r x) (j i)=centeredFrequency x (j i)+3*(r:ℕ)*centeredFrequency x i :=
    by simpa [T,Nat.cast_mul] using centeredFrequency_small_shear_exact (hj i) r x hx.2
  have hU : MeasurableSet U := (Set.toFinite U).measurableSet
  have hNZ (x) (hx : x∈U) : centeredFrequency x≠0 :=
    (centeredFrequency_zero_iff x).not.2 hx.1
  have hMeas (i : I) : Measurable (fun x : I→ZMod N=>centeredFrequency x i) :=
    fun E _=>(Set.toFinite _).measurableSet
  have hApprox (i : I) (r : Fin m) :
      ν (dominantSector centeredFrequency U i)≤
      ν (T i r '' dominantSector centeredFrequency U i)+(3*(m:ℝ≥0∞))*δ := by
    let E := dominantSector centeredFrequency U i
    have h := measure_image_iterate_defect ν (frequencyShear i (j i) 1)
      δ (hδ i (j i) (hj i)) E (3*(r:ℕ))
    have eq : (frequencyShear i (j i) (1:ZMod N))^[3*(r:ℕ)]=T i r :=
      funext (frequencyShear_natCast_iteration (hj i) (3*(r:ℕ)))
    rw [eq,Nat.cast_mul,Nat.cast_ofNat] at h
    refine h.trans (add_le_add le_rfl ?_)
    have hr : ((r:ℕ):ℝ≥0∞)≤(m:ℝ≥0∞) := by exact_mod_cast r.isLt.le
    gcongr
  exact small_frequency_sector_packing ν centeredFrequency hMeas U hU hNZ m j T hEmb hId _ hApprox

end ModSmallPacking

theorem centeredFrequency_abs_le_half {N : ℕ} [NeZero N] {I : Type*}
    (x : I→ZMod N) (i : I) : |centeredFrequency x i|≤1/2 := by
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := (x i).valMinAbs_mem_Ioc
  have h₁ : -(N:ℝ)<((x i).valMinAbs:ℝ)*2 := by exact_mod_cast h.1
  have h₂ : ((x i).valMinAbs:ℝ)*2≤(N:ℝ) := by exact_mod_cast h.2
  exact (abs_le).2 ⟨(le_div_iff₀ hN).2 (by linarith), (div_le_iff₀ hN).2 (by linarith)⟩

theorem spectralProbability_bad_coordinate {N : ℕ} [NeZero N] {I A : Type*} [Fintype I] [Fintype A]
    [MeasurableSpace (I→ZMod N)] [MeasurableSingletonClass (I→ZMod N)]
    (f : A×(I→ZMod N)→ℂ) (i : I) {ε c e : ℝ} (hc : 0<c)
    (hphase : ∀ t, (ε≤|t| ∧ |t|≤1/2)→c≤‖realCirclePhase t-1‖^2)
    (hE : (∑ z,‖(realCirclePhase (centeredFrequency z.2 i)-1)*f z‖^2)≤e) :
    spectralProbability f {x | ε≤|centeredFrequency x i|} ≤ ENNReal.ofReal (e/c) := by
  rw [spectralProbability_cut]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hc).2
  let C : Finset (A×(I→ZMod N)) := Finset.univ.filter (fun z=>ε≤|centeredFrequency z.2 i|)
  calc
    _ = ∑ z∈C,‖f z‖^2*c := by
      unfold spectralCutMass C
      rw [Finset.sum_mul]
      rfl
    _ ≤ ∑ z∈C,‖(realCirclePhase (centeredFrequency z.2 i)-1)*f z‖^2 := by
      apply Finset.sum_le_sum
      intro z hz
      have h := hphase (centeredFrequency z.2 i)
        ⟨(Finset.mem_filter.mp hz).2,centeredFrequency_abs_le_half z.2 i⟩
      rw [norm_mul,mul_pow]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    _ ≤ ∑ z,‖(realCirclePhase (centeredFrequency z.2 i)-1)*f z‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
    _ ≤ e := hE

theorem spectralProbability_zero_of_no_origin {N : ℕ} [NeZero N] {I A : Type*} [Fintype I] [Fintype A]
    [MeasurableSpace (I→ZMod N)] [MeasurableSingletonClass (I→ZMod N)]
    (f : A×(I→ZMod N)→ℂ) (h : ∀ a,f (a,0)=0) : spectralProbability f {0}=0 := by
  rw [spectralProbability_cut,spectralCutMass]
  rw [←ENNReal.ofReal_zero]
  congr 1
  apply Finset.sum_eq_zero
  rintro ⟨a,x⟩ H
  have hh := (@Finset.mem_filter _ (fun z : A×(I→ZMod N)=>z.2∈({0}:Set (I→ZMod N)))
    (fun _=>Classical.propDecidable _) Finset.univ (a,x)).mp H
  have e : x=0 := hh.2
  simp [e,h]

theorem spectralProbability_large_small_cube {N : ℕ} [NeZero N] {I A : Type*} [Fintype I] [Fintype A]
    [MeasurableSpace (I→ZMod N)] [MeasurableSingletonClass (I→ZMod N)]
    (f : A×(I→ZMod N)→ℂ) (hf : (∑ z,‖f z‖^2)=1) (hzero : ∀ a,f (a,0)=0)
    (m : ℕ) (s : ℝ≥0∞)
    (h : ∀ i,spectralProbability f {x | 1/(8*((m:ℝ)+1))≤|centeredFrequency x i|}≤s) :
    1≤spectralProbability f (smallNonzeroFrequencies m)+(Fintype.card I:ℝ≥0∞)*s := by
  let ν := spectralProbability f
  let U := smallNonzeroFrequencies (N:=N) (I:=I) m
  let B (i : I) : Set (I→ZMod N) := {x | 1/(8*((m:ℝ)+1))≤|centeredFrequency x i|}
  let _ : IsProbabilityMeasure ν := spectralProbability_isProbability f hf
  have hcover : Uᶜ ⊆ {0} ∪ ⋃ i,B i := by
    intro x hx
    by_cases e : x=0
    · exact Or.inl e
    · right
      apply mem_iUnion.mpr
      by_contra! hN
      apply hx
      refine ⟨e,fun i=>lt_of_not_ge (hN i)⟩
  have hBad : ν Uᶜ≤(Fintype.card I:ℝ≥0∞)*s := by
    calc
      _ ≤ ν ({0}∪⋃ i,B i) := measure_mono hcover
      _ ≤ ν {0}+ν (⋃ i,B i) := measure_union_le _ _
      _ = ν (⋃ i,B i) := by rw [spectralProbability_zero_of_no_origin f hzero,zero_add]
      _ ≤ ∑ i,ν (B i) := by simpa [tsum_fintype] using (measure_iUnion_le (μ:=ν) B)
      _ ≤ ∑ _ : I,s := Finset.sum_le_sum (fun i _=>h i)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hU : MeasurableSet U := (Set.toFinite U).measurableSet
  calc
    1 = ν univ := (measure_univ (μ:=ν)).symm
    _ = ν U+ν Uᶜ := (measure_add_measure_compl (μ:=ν) hU).symm
    _ ≤ _ := add_le_add le_rfl hBad


/-- A uniform obstruction on every finite modulus, measured on the actual
Fourier coefficient array and using no projective-space compactness. -/
theorem normalized_nonzero_spectral_obstruction
    (I : Type*) [Fintype I] [Nontrivial I] :
    ∃ ε : ℝ,0<ε ∧ ∀ (N : ℕ) [NeZero N] (A : Type*) [Fintype A]
      [MeasurableSpace (I→ZMod N)] [MeasurableSingletonClass (I→ZMod N)]
      (f : A×(I→ZMod N)→ℂ), (∑ z,‖f z‖^2)=1→(∀ a,f (a,0)=0)→
      (∀ i,(∑ z,‖(realCirclePhase (centeredFrequency z.2 i)-1)*f z‖^2)≤ε)→
      (∀ i j : I,∀ hij : i≠j,∃ e : A≃A,
        (∑ z,‖f z-f (e z.1,frequencyShearEquiv hij 1 z.2)‖^2)≤ε)→False := by
  let d : ℕ := Fintype.card I
  let m : ℕ := 2*d
  have hd : (0:ℝ)<d := by exact_mod_cast (Fintype.card_pos (α:=I))
  have hm : (0:ℝ)<m := by
    unfold m
    push_cast
    positivity
  let a : ℝ := 1/(8*((m:ℝ)+1))
  have ha : 0<a := by unfold a; positivity
  have ha' : a≤1/2 := by
    unfold a
    apply (div_le_iff₀ (by positivity : 0 < 8*((m:ℝ)+1))).2
    linarith
  obtain ⟨c,hc,hphase⟩ := realCirclePhase_primitive_gap ha ha'
  let t : ℝ := 1/(24*(m:ℝ)^2)
  have ht : 0<t := by unfold t; positivity
  let ε := min (c/(4*(d:ℝ))) (t^2)
  refine ⟨ε,lt_min (by positivity) (by positivity),?_⟩
  intro N _ T _ _ _ f hf hzero htranslate hshear
  let ν := spectralProbability f
  let _ : IsProbabilityMeasure ν := spectralProbability_isProbability f hf
  have hSmall (i : I) : ν {x | a≤|centeredFrequency x i|} ≤ ENNReal.ofReal (1/(4*(d:ℝ))) := by
    have h := spectralProbability_bad_coordinate f i hc hphase (htranslate i)
    exact h.trans (ENNReal.ofReal_le_ofReal (by
      have he : ε≤c/(4*(d:ℝ)) := min_le_left _ _
      apply (div_le_iff₀ hc).2
      calc
        _ ≤ c/(4*(d:ℝ)) := he
        _ = (1/(4*(d:ℝ)))*c := by ring))
  have hlower := spectralProbability_large_small_cube f hf hzero m (ENNReal.ofReal (1/(4*(d:ℝ)))) hSmall
  have hUp (i j : I) (hij : i≠j) (S : Set (I→ZMod N)) :
      ν S≤ν (frequencyShear i j 1 '' S)+ENNReal.ofReal (2*t) := by
    obtain ⟨e,he⟩ := hshear i j hij
    have h := spectralProbability_defect f hf e (frequencyShearEquiv hij 1) S
    refine h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [←Real.sqrt_sq ht.le]
    exact Real.sqrt_le_sqrt (he.trans (min_le_right _ _))
  have hupper := small_nonzero_frequency_bound ν m (ENNReal.ofReal (2*t)) hUp
  have hcast (n : ℕ) : (n:ℝ≥0∞) = ENNReal.ofReal (n:ℝ) := by simp
  have hMassTop : ν (smallNonzeroFrequencies m)<∞ := measure_lt_top _ _
  have hc₁ : (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (1/(4*(d:ℝ)))=ENNReal.ofReal (1/4) := by
    rw [hcast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    change ENNReal.ofReal ((d:ℝ)*(1/(4*(d:ℝ))))=_
    congr 1
    field_simp
  rw [hc₁] at hlower
  have hLow : (3/4:ℝ)≤(ν (smallNonzeroFrequencies m)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hMassTop.ne,ENNReal.ofReal_ne_top⟩) hlower
    rw [ENNReal.toReal_one,ENNReal.toReal_add hMassTop.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/4)] at h
    linarith
  have hRT : (Fintype.card I:ℝ≥0∞)*(1+(m:ℝ≥0∞)*(3*(m:ℝ≥0∞)*ENNReal.ofReal (2*t)))<∞ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.natCast_lt_top _)) ENNReal.ofReal_lt_top)⟩)
  have e := ENNReal.toReal_mono hRT.ne hupper
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.toReal_natCast] at e
  have H : (1:ℝ≥0∞)+(m:ℝ≥0∞)*(3*(m:ℝ≥0∞)*ENNReal.ofReal (2*t))=
      ENNReal.ofReal (1+(m:ℝ)*(3*(m:ℝ)*(2*t))) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_mul (Nat.cast_nonneg m),ENNReal.ofReal_mul (by positivity : 0≤3*(m:ℝ)),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),←hcast m]
    norm_num
  rw [H,ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤1+(m:ℝ)*(3*(m:ℝ)*(2*t)))] at e
  have H' : (m:ℝ)*(3*(m:ℝ)*(2*t))=1/4 := by
    unfold t
    field_simp
    ring
  rw [H'] at e
  change (m:ℝ)*(ν (smallNonzeroFrequencies m)).toReal≤(d:ℝ)*(1+1/4) at e
  have hM : (m:ℝ)=2*(d:ℝ) := by unfold m; push_cast; rfl
  rw [hM] at e
  nlinarith [mul_le_mul_of_nonneg_left hLow hd.le]


section FinitePhysicalGap
variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I] {A : Type*} [Fintype A]

def quotientUnit (i : I) : I→ZMod N := fun k=>if k=i then 1 else 0

def tagFourier (f : A×(I→ZMod N)→ℂ) (z : A×(I→ZMod N)) : ℂ :=
  finiteDFT (fun x=>f (z.1,x)) z.2

def matrixSquare {Q : Type*} [Fintype Q] (f : Q→ℂ) : ℝ :=
  ∑ z,‖f z‖^2

theorem tagFourier_norm (f : A×(I→ZMod N)→ℂ) :
    matrixSquare (tagFourier f)=(Fintype.card (I→ZMod N):ℝ)*matrixSquare f := by
  rw [matrixSquare,matrixSquare,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _=>finiteDFT_parseval (fun x=>f (a,x)))

omit [Fintype A] in
theorem tagFourier_sub (f g : A×(I→ZMod N)→ℂ) :
    tagFourier (f-g)=tagFourier f-tagFourier g := by
  funext z
  exact finiteDFT_sub _ _ _

omit [Fintype A] in
theorem tagFourier_translation (f : A×(I→ZMod N)→ℂ) (i : I) (z : A×(I→ZMod N)) :
    tagFourier (fun y=>f (y.1,y.2+quotientUnit i)) z=
      realCirclePhase (centeredFrequency z.2 i)*tagFourier f z := by
  have h := finiteDFT_add_shift (fun x : I→ZMod N=>f (z.1,x)) z.2 (quotientUnit i)
  rw [show frequencyCharacter z.2 (quotientUnit i)=realCirclePhase (centeredFrequency z.2 i)
    from coordinate_frequency_detects_translation z.2 i] at h
  exact h

omit [Fintype A] in
theorem tagFourier_shear (f : A×(I→ZMod N)→ℂ) {i j : I} (hij : i≠j)
    (e : A≃A) (z : A×(I→ZMod N)) :
    tagFourier (fun y=>f (e y.1,frequencyShear j i (-1) y.2)) z=
      tagFourier f (e z.1,frequencyShearEquiv hij 1 z.2) := by
  have h := finiteDFT_shear_shift hij.symm (-1) (fun x : I→ZMod N=>f (e z.1,x)) z.2
  rw [neg_neg] at h
  exact h

theorem matrixSquare_div_real {Q : Type*} [Fintype Q] (f : Q→ℂ) {s : ℝ} (hs : 0<s) :
    matrixSquare (fun z=>f z/(s:ℂ))=matrixSquare f/s^2 := by
  simp_rw [matrixSquare,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,div_pow]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem quotient_zero_mode_gap (I : Type*) [Fintype I] [Nontrivial I] :
    ∃ c : ℝ,0<c ∧ ∀ (N : ℕ) [NeZero N] (A : Type*) [Fintype A]
      (f : A×(I→ZMod N)→ℂ), (∀ a, (∑ x,f (a,x))=0)→
      0<matrixSquare f→
      ((∃ i : I,c*matrixSquare f <
        matrixSquare (fun z=>f (z.1,z.2+quotientUnit i)-f z)) ∨
      (∀ γ : ∀ i j : I, i≠j→A≃A, ∃ (i j : I) (hij : i≠j),c*matrixSquare f<
        matrixSquare (fun z=>f (γ i j hij z.1,frequencyShear j i (-1) z.2)-f z))) := by
  obtain ⟨c,hc,H⟩ := normalized_nonzero_spectral_obstruction I
  refine ⟨c,hc,?_⟩
  intro N _ T _ f hzero hF
  let _ : MeasurableSpace (I→ZMod N) := ⊤
  let _ : MeasurableSingletonClass (I→ZMod N) := ⟨fun _=>trivial⟩
  by_cases hTranslated : ∃ i : I,c*matrixSquare f <
        matrixSquare (fun z=>f (z.1,z.2+quotientUnit i)-f z)
  · exact Or.inl hTranslated
  · right
    intro γ
    by_contra! hSheared
    let C : ℝ := Fintype.card (I→ZMod N)
    let q : ℝ := Real.sqrt (C*matrixSquare f)
    have hC : 0<C := by unfold C; exact_mod_cast Fintype.card_pos (α:=I→ZMod N)
    have hq : 0<q := Real.sqrt_pos.mpr (mul_pos hC hF)
    have hqSq : q^2=C*matrixSquare f := Real.sq_sqrt (mul_nonneg hC.le hF.le)
    let g (z : T×(I→ZMod N)) := tagFourier f z/(q:ℂ)
    have hg : (∑ z,‖g z‖^2)=1 := by
      change matrixSquare g=1
      rw [matrixSquare_div_real (tagFourier f) hq,tagFourier_norm,hqSq]
      exact div_self (mul_ne_zero hC.ne' hF.ne')
    have hg0 (a : T) : g (a,0)=0 := by
      unfold g tagFourier finiteDFT
      simp only [frequencyCharacter_symm,frequencyCharacter_zero,mul_one]
      rw [hzero a,zero_div]
    have hGt (i : I) :
        (∑ z,‖(realCirclePhase (centeredFrequency z.2 i)-1)*g z‖^2)≤c := by
      let h (z : T×(I→ZMod N)) := f (z.1,z.2+quotientUnit i)-f z
      have eq (z : T×(I→ZMod N)) :
          (realCirclePhase (centeredFrequency z.2 i)-1)*g z=tagFourier h z/(q:ℂ) := by
        have he : h=(fun z : T×(I→ZMod N)=>f (z.1,z.2+quotientUnit i))-f := rfl
        rw [he,tagFourier_sub,Pi.sub_apply,tagFourier_translation]
        unfold g
        ring
      simp_rw [eq]
      change matrixSquare (fun z=>tagFourier h z/(q:ℂ))≤c
      rw [matrixSquare_div_real (tagFourier h) hq,tagFourier_norm,hqSq]
      apply (div_le_iff₀ (mul_pos hC hF)).2
      have ho : matrixSquare h≤c*matrixSquare f :=
        le_of_not_gt (fun ht=>hTranslated ⟨i,ht⟩)
      simpa only [mul_left_comm c] using mul_le_mul_of_nonneg_left ho hC.le
    have hGs (i j : I) (hij : i≠j) : ∃ e : T≃T,
        (∑ z,‖g z-g (e z.1,frequencyShearEquiv hij 1 z.2)‖^2)≤c := by
      let e := γ i j hij
      let h (z : T×(I→ZMod N)) := f (e z.1,frequencyShear j i (-1) z.2)-f z
      refine ⟨e,?_⟩
      have eq (z : T×(I→ZMod N)) :
          g z-g (e z.1,frequencyShearEquiv hij 1 z.2) = -(tagFourier h z/(q:ℂ)) := by
        have he : h=(fun z : T×(I→ZMod N)=>f (e z.1,frequencyShear j i (-1) z.2))-f := rfl
        rw [he,tagFourier_sub,Pi.sub_apply,tagFourier_shear f hij]
        unfold g
        ring
      simp_rw [eq,norm_neg]
      change matrixSquare (fun z=>tagFourier h z/(q:ℂ))≤c
      rw [matrixSquare_div_real (tagFourier h) hq,tagFourier_norm,hqSq]
      apply (div_le_iff₀ (mul_pos hC hF)).2
      have ho : matrixSquare h≤c*matrixSquare f := hSheared i j hij
      simpa only [mul_left_comm c] using mul_le_mul_of_nonneg_left ho hC.le
    exact H N T g hg hg0 hGt hGs

end FinitePhysicalGap


section ModeSplit
variable {A Ω J : Type*} [Fintype A] [Fintype Ω] [Fintype J] [Nonempty Ω]

def blockMean (f : A×Ω→ℂ) (a : A) : ℂ :=
  (∑ x,f (a,x))/(Fintype.card Ω:ℂ)

def centeredBlock (f : A×Ω→ℂ) (z : A×Ω) : ℂ :=
  f z-blockMean f z.1

omit [Fintype A] in
theorem centeredBlock_sum (f : A×Ω→ℂ) (a : A) :
    (∑ x,centeredBlock f (a,x))=0 := by
  simp only [centeredBlock,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold blockMean
  have hC : (Fintype.card Ω:ℂ)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α:=Ω))
  field_simp
  ring

omit [Nonempty Ω] in
theorem normSquare_split_add_constant (g : Ω→ℂ) (z : ℂ) (hg : (∑ x,g x)=0) :
    (∑ x,‖g x+z‖^2)= (∑ x,‖g x‖^2)+(Fintype.card Ω:ℝ)*‖z‖^2 := by
  have e (x : Ω) : ‖g x+z‖^2 =
      ‖g x‖^2+‖z‖^2+(g x).re*(2*z.re)+(g x).im*(2*z.im) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  have hR : (∑ x,(g x).re)=0 := by
    have h := congrArg Complex.re hg
    simpa using h
  have hI : (∑ x,(g x).im)=0 := by
    have h := congrArg Complex.im hg
    simpa using h
  simp_rw [e,Finset.sum_add_distrib,←Finset.sum_mul,hR,hI,zero_mul,add_zero,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]

theorem matrixSquare_mode_split (f : A×Ω→ℂ) :
    matrixSquare f=matrixSquare (centeredBlock f)+(Fintype.card Ω:ℝ)*∑ a,‖blockMean f a‖^2 := by
  rw [matrixSquare,matrixSquare,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [centeredBlock, sub_add_cancel] using
    normSquare_split_add_constant (fun x=>centeredBlock f (a,x)) (blockMean f a) (centeredBlock_sum f a)

def productMove (p : (A≃A)×(Ω≃Ω)) (z : A×Ω) : A×Ω := (p.1 z.1,p.2 z.2)

def blockMoveEnergy (moves : J→(A≃A)×(Ω≃Ω)) (f : A×Ω→ℂ) : ℝ :=
  ∑ j,matrixSquare (fun z=>f (productMove (moves j) z)-f z)

omit [Fintype A] [Nonempty Ω] in
theorem blockMean_move (f : A×Ω→ℂ) (p : (A≃A)×(Ω≃Ω)) (a : A) :
    blockMean (fun z=>f (productMove p z)-f z) a = blockMean f (p.1 a)-blockMean f a := by
  have he : (∑ x : Ω,f (p.1 a,p.2 x)) = (∑ x : Ω,f (p.1 a,x)) :=
    (Fintype.sum_equiv p.2.symm _ _ (fun x=>by simp)).symm
  simp_rw [blockMean,productMove,Finset.sum_sub_distrib,he,sub_div]

omit [Fintype A] [Nonempty Ω] in
theorem centeredBlock_move (f : A×Ω→ℂ) (p : (A≃A)×(Ω≃Ω)) (z : A×Ω) :
    centeredBlock (fun w=>f (productMove p w)-f w) z =
      centeredBlock f (productMove p z)-centeredBlock f z := by
  simp only [centeredBlock]
  rw [blockMean_move]
  simp only [productMove]
  ring

theorem blockMoveEnergy_mode_split (moves : J→(A≃A)×(Ω≃Ω)) (f : A×Ω→ℂ) :
    blockMoveEnergy moves f=blockMoveEnergy moves (centeredBlock f)+
      (Fintype.card Ω:ℝ)*finiteTagEnergy (fun j=>(moves j).1) (blockMean f) := by
  unfold blockMoveEnergy finiteTagEnergy
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [matrixSquare_mode_split (fun z=>f (productMove (moves j) z)-f z),
    show centeredBlock (fun z=>f (productMove (moves j) z)-f z)=
      (fun z=>centeredBlock f (productMove (moves j) z)-centeredBlock f z)
      from funext (centeredBlock_move f (moves j))]
  simp_rw [blockMean_move]

omit [Nonempty Ω] in
theorem blockMoveEnergy_nonneg (moves : J→(A≃A)×(Ω≃Ω)) (f : A×Ω→ℂ) :
    0≤blockMoveEnergy moves f :=
  Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))

end ModeSplit

section ActualFiniteQuotient
variable (I A J : Type*) [Fintype I] [Fintype A] [Fintype J] [Nontrivial I] [Nonempty A]

/-- Exact finite quotient gap, uniform in the modulus. The tag permutations
coming from the actual elementary shears are held fixed as the modulus varies. -/
theorem uniform_finite_quotient_gap (tag : J→A≃A) (shiftIndex : I→J)
    (shearIndex : ∀ i j : I,i≠j→J)
    (hShiftTag : ∀ i,tag (shiftIndex i)=Equiv.refl A)
    (hConn : ∀ a b,Relation.ReflTransGen (finiteTagStep tag) a b) :
    ∃ K : ℝ,0<K ∧ ∀ (N : ℕ) [NeZero N]
      (effect : J→(I→ZMod N)≃(I→ZMod N))
      (_hShift : ∀ i x,effect (shiftIndex i) x=x+quotientUnit i)
      (_hShear : ∀ i j (hij : i≠j) x,effect (shearIndex i j hij) x=frequencyShear j i (-1) x)
      (f : A×(I→ZMod N)→ℂ), (∑ z,f z)=0→
      matrixSquare f≤K*blockMoveEnergy (fun j=>(tag j,effect j)) f := by
  obtain ⟨c,hc,H⟩ := quotient_zero_mode_gap I
  obtain ⟨L,hL,hTL⟩ := finite_tag_zero_mode_gap tag hConn
  let K := max (1/c) L
  refine ⟨K,hL.trans_le (le_max_right _ _),?_⟩
  intro N _ eff hShift hShear f hf
  let M (j : J) := (tag j,eff j)
  let g := centeredBlock f
  have hg : ∀ a,(∑ x,g (a,x))=0 := centeredBlock_sum f
  have hLt : matrixSquare g≤(1/c)*blockMoveEnergy M g := by
    by_cases hg0 : 0<matrixSquare g
    · have hcE : c*matrixSquare g≤blockMoveEnergy M g := by
        have H' := H N A g hg hg0
        have hEdge (j : J) : matrixSquare (fun z=>g (productMove (M j) z)-g z) ≤ blockMoveEnergy M g :=
          Finset.single_le_sum (f:=fun j=>matrixSquare (fun z=>g (productMove (M j) z)-g z))
            (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Finset.mem_univ j)
        rcases H' with ⟨i,hi⟩|h
        · have eq : (fun z : A×(I→ZMod N)=>g (z.1,z.2+quotientUnit i)-g z)=
              (fun z=>g (productMove (M (shiftIndex i)) z)-g z) := by
            funext z
            simp only [productMove,M,hShiftTag,Equiv.refl_apply,hShift]
          rw [eq] at hi
          exact hi.le.trans (hEdge (shiftIndex i))
        · obtain ⟨i,j,hij,hi⟩ := h (fun i j hij=>tag (shearIndex i j hij))
          have eq : (fun z : A×(I→ZMod N)=>g (tag (shearIndex i j hij) z.1,frequencyShear j i (-1) z.2)-g z)=
              (fun z=>g (productMove (M (shearIndex i j hij)) z)-g z) := by
            funext z
            simp only [productMove,M,hShear]
          rw [eq] at hi
          exact hi.le.trans (hEdge (shearIndex i j hij))
      have h := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hcE)
      simpa only [one_div,mul_comm (c⁻¹),←div_eq_mul_inv] using h
    · exact (le_of_not_gt hg0).trans (mul_nonneg (by positivity) (blockMoveEnergy_nonneg M g))
  have hm : (∑ a,blockMean f a)=0 := by
    simp_rw [blockMean,div_eq_mul_inv]
    rw [←Finset.sum_mul,←Fintype.sum_prod_type,hf,zero_mul]
  have hTag := hTL (blockMean f) hm
  rw [blockMoveEnergy_mode_split M f,matrixSquare_mode_split f,mul_add]
  apply add_le_add
  · exact hLt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (blockMoveEnergy_nonneg M g))
  · calc
      _ ≤ (Fintype.card (I→ZMod N):ℝ)*(L*finiteTagEnergy tag (blockMean f)) :=
        mul_le_mul_of_nonneg_left hTag (Nat.cast_nonneg _)
      _ ≤ (Fintype.card (I→ZMod N):ℝ)*(K*finiteTagEnergy tag (blockMean f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (finiteTagEnergy_nonneg tag _)) (Nat.cast_nonneg _)
      _ = _ := by ring

end ActualFiniteQuotient


section BinaryTransitivity
variable {I : Type*} [Fintype I]

abbrev NonzeroBinaryVector (I : Type*) := {x : I→ZMod 2 // x≠0}

def binaryShearStep (x y : I→ZMod 2) : Prop :=
  ∃ (i j : I) (hij : i≠j),frequencyShearEquiv hij (1:ZMod 2) x=y

theorem binary_one_of_ne_zero {x : ZMod 2} (h : x≠0) : x=1 := by
  have h0 : x.val≠0 := fun e=>h ((ZMod.val_eq_zero x).mp e)
  have h2 := ZMod.val_lt x
  have he : x.val=1 := by omega
  apply ZMod.val_injective
  simpa [ZMod.val_one_eq_one_mod] using he

omit [Fintype I] in
theorem binaryShear_involution {i j : I} (hij : i≠j) (x : I→ZMod 2) :
    frequencyShear i j 1 (frequencyShear i j 1 x)=x := by
  rw [frequencyShear_add hij]
  have h : (1:ZMod 2)+1=0 := by decide
  rw [h]
  funext k
  simp [frequencyShear]

omit [Fintype I] in
theorem binaryShear_symmetric {x y : I→ZMod 2} : binaryShearStep x y→binaryShearStep y x := by
  rintro ⟨i,j,hij,rfl⟩
  exact ⟨i,j,hij,binaryShear_involution hij x⟩

omit [Fintype I] in
theorem binaryShear_reflTrans_symmetric {a b : I→ZMod 2}
    (h : Relation.ReflTransGen binaryShearStep a b) : Relation.ReflTransGen binaryShearStep b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hB ih => exact Relation.ReflTransGen.head (binaryShear_symmetric hB) ih

def zeroBinaryCoordinates (x : I→ZMod 2) (S : Finset I) (j : I) : ZMod 2 :=
  if j∈S then 0 else x j

omit [Fintype I] in
theorem binaryShear_zero_finite (x : I→ZMod 2) {i : I} (hi : x i=1) (S : Finset I)
    (hS : i∉S) :
    Relation.ReflTransGen binaryShearStep x (zeroBinaryCoordinates x S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show zeroBinaryCoordinates x ∅=x from funext (fun k=>by simp [zeroBinaryCoordinates])]
  | @insert j S hj ih =>
    have hij : i≠j := fun h=>hS (Finset.mem_insert.mpr (Or.inl h))
    have hiS : i∉S := fun h=>hS (Finset.mem_insert.mpr (Or.inr h))
    have hCur := ih hiS
    by_cases hj0 : x j=0
    · have e : zeroBinaryCoordinates x (insert j S)=zeroBinaryCoordinates x S := by
        funext k
        by_cases hkj : k=j
        · subst k; simp [zeroBinaryCoordinates,hj,hj0]
        · simp [zeroBinaryCoordinates,hkj]
      rwa [e]
    · have hj1 := binary_one_of_ne_zero hj0
      have eq : frequencyShearEquiv hij (1:ZMod 2) (zeroBinaryCoordinates x S) =
          zeroBinaryCoordinates x (insert j S) := by
        funext k
        change frequencyShear i j 1 (zeroBinaryCoordinates x S) k =
          zeroBinaryCoordinates x (insert j S) k
        by_cases hkj : k=j
        · subst k
          simp [frequencyShear,zeroBinaryCoordinates,hiS,hj,hi,hj1]
          decide
        · simp [frequencyShear,zeroBinaryCoordinates,hkj]
      exact hCur.tail ⟨i,j,hij,eq⟩

theorem binaryShear_to_unit (x : I→ZMod 2) {i : I} (hi : x i=1) :
    Relation.ReflTransGen binaryShearStep x (quotientUnit i) := by
  have h := binaryShear_zero_finite x hi (Finset.univ.erase i) (by simp)
  have e : zeroBinaryCoordinates x (Finset.univ.erase i)=quotientUnit i := by
    funext k
    by_cases hk : k=i
    · subst k; simp [zeroBinaryCoordinates,quotientUnit,hi]
    · simp [zeroBinaryCoordinates,quotientUnit,hk]
  rwa [e] at h

omit [Fintype I] in
theorem binaryShear_unit_connect (i j : I) :
    Relation.ReflTransGen binaryShearStep (quotientUnit i) (quotientUnit j) := by
  by_cases hij : i=j
  · subst j
    exact Relation.ReflTransGen.refl
  let y := frequencyShearEquiv hij (1:ZMod 2) (quotientUnit i)
  have e : frequencyShearEquiv (Ne.symm hij) (1:ZMod 2) y=quotientUnit j := by
    funext k
    by_cases hki : k=i
    · subst k
      change frequencyShear j i (1:ZMod 2) (frequencyShear i j 1 (quotientUnit i)) i=_
      simp [frequencyShear,quotientUnit,hij,Ne.symm hij]
      decide
    · by_cases hkj : k=j
      · subst k
        change frequencyShear j i (1:ZMod 2) (frequencyShear i j 1 (quotientUnit i)) j=_
        simp [frequencyShear,quotientUnit,Ne.symm hij]
      · change frequencyShear j i (1:ZMod 2) (frequencyShear i j 1 (quotientUnit i)) k=_
        simp [frequencyShear,quotientUnit,hki,hkj]
  have h₁ : binaryShearStep (quotientUnit i) y := ⟨i,j,hij,rfl⟩
  have h₂ : binaryShearStep y (quotientUnit j) := ⟨j,i,Ne.symm hij,e⟩
  exact (Relation.ReflTransGen.single h₁).tail h₂

theorem binaryShear_nonzero_transitive {x y : I→ZMod 2} (hx : x≠0) (hy : y≠0) :
    Relation.ReflTransGen binaryShearStep x y := by
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j,hj⟩ : ∃ j,y j≠0 := by
    by_contra! h
    exact hy (funext h)
  exact (binaryShear_to_unit x (binary_one_of_ne_zero hi)).trans
    ((binaryShear_unit_connect i j).trans
      (binaryShear_reflTrans_symmetric (binaryShear_to_unit y (binary_one_of_ne_zero hj))))

omit [Fintype I] in
theorem binaryShearEquiv_zero {i j : I} (hij : i≠j) :
    frequencyShearEquiv hij (1:ZMod 2) 0=0 := by
  funext k
  change frequencyShear i j (1:ZMod 2) 0 k=0
  simp [frequencyShear]

def binaryNonzeroShear {i j : I} (hij : i≠j) :
    NonzeroBinaryVector I≃NonzeroBinaryVector I where
  toFun x := ⟨frequencyShearEquiv hij 1 x.1,fun h=>
    x.2 ((frequencyShearEquiv hij 1).injective (h.trans (binaryShearEquiv_zero hij).symm))⟩
  invFun x := ⟨frequencyShearEquiv hij 1 x.1,fun h=>
    x.2 ((frequencyShearEquiv hij 1).injective (h.trans (binaryShearEquiv_zero hij).symm))⟩
  left_inv x := Subtype.ext (binaryShear_involution hij x.1)
  right_inv x := Subtype.ext (binaryShear_involution hij x.1)

def nonzeroBinaryShearStep (x y : NonzeroBinaryVector I) : Prop :=
  ∃ (i j : I) (hij : i≠j),binaryNonzeroShear hij x=y

omit [Fintype I] in
theorem binaryShear_lift_nonzero {x y : I→ZMod 2}
    (h : Relation.ReflTransGen binaryShearStep x y) (hx : x≠0) (hy : y≠0) :
    Relation.ReflTransGen nonzeroBinaryShearStep (⟨x,hx⟩ : NonzeroBinaryVector I) ⟨y,hy⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z w hzw hstep ih =>
    obtain ⟨i,j,hij,e⟩ := hstep
    have hz : z≠0 := by
      intro h0
      apply hy
      rw [←e,h0,binaryShearEquiv_zero hij]
    exact (ih hz).tail ⟨i,j,hij,Subtype.ext e⟩

theorem nonzeroBinaryShear_transitive (x y : NonzeroBinaryVector I) :
    Relation.ReflTransGen nonzeroBinaryShearStep x y :=
  binaryShear_lift_nonzero (binaryShear_nonzero_transitive x.2 y.2) x.2 y.2


theorem productTag_connected {B J P : Type*}
    (tag : J→(B×NonzeroBinaryVector I)≃(B×NonzeroBinaryVector I))
    (prefixMove : P→B≃B)
    (hPrefix : ∀ p,∃ j,tag j=(prefixMove p).prodCongr (Equiv.refl _))
    (hAct : ∀ b b' : B,∃ p,prefixMove p b=b')
    (hShear : ∀ (i j : I) (hij : i≠j),∃ t,tag t=(Equiv.refl _).prodCongr (binaryNonzeroShear hij)) :
    ∀ a b,Relation.ReflTransGen (finiteTagStep tag) a b := by
  rintro ⟨b,x⟩ ⟨b',y⟩
  obtain ⟨p,hp⟩ := hAct b b'
  obtain ⟨j,hj⟩ := hPrefix p
  have h₁ : finiteTagStep tag (b,x) (b',x) := ⟨j,by simp [hj,hp]⟩
  have h₂ := Relation.ReflTransGen.lift (p:=finiteTagStep tag)
    (r:=nonzeroBinaryShearStep) (fun u=>(b',u))
    (fun u w huv=>by
      obtain ⟨i,j,hij,h⟩ := huv
      obtain ⟨t,ht⟩ := hShear i j hij
      exact ⟨t,by simp [ht,h]⟩)
    x y (nonzeroBinaryShear_transitive x y)
  exact (Relation.ReflTransGen.single h₁).trans h₂

abbrev DyadicMoveIndex (I P : Type*) :=
  P ⊕ ((I×Bool) ⊕ ({p : I×I // p.1≠p.2}×Bool))

def dyadicMoveTag {P B : Type*} (prefixMove : P→B≃B) :
    DyadicMoveIndex I P→(B×NonzeroBinaryVector I)≃(B×NonzeroBinaryVector I)
  | .inl p => (prefixMove p).prodCongr (Equiv.refl _)
  | .inr (.inl _) => Equiv.refl _
  | .inr (.inr (⟨_ij,hij⟩,_)) => (Equiv.refl B).prodCongr (binaryNonzeroShear hij)

def dyadicQuotientMove {P : Type*} {N : ℕ} [NeZero N] :
    DyadicMoveIndex I P→(I→ZMod N)≃(I→ZMod N)
  | .inl _ => Equiv.refl _
  | .inr (.inl (i,b)) => Equiv.addRight (if b then quotientUnit i else -quotientUnit i)
  | .inr (.inr (⟨_ij,hij⟩,b)) => frequencyShearEquiv hij (if b then 1 else -1)

theorem actual_dyadic_finite_quotient_gap {B P : Type*} [Fintype B] [Nonempty B] [Fintype P]
    [Nontrivial I]
    (prefixMove : P→B≃B) (hAct : ∀ b b' : B,∃ p,prefixMove p b=b') :
    ∃ K : ℝ,0<K ∧ ∀ (N : ℕ) [NeZero N]
      (f : (B×NonzeroBinaryVector I)×(I→ZMod N)→ℂ), (∑ z,f z)=0→
      matrixSquare f≤K*blockMoveEnergy (fun j : DyadicMoveIndex I P=>
        (dyadicMoveTag prefixMove j,dyadicQuotientMove j)) f := by
  let _ : Nonempty (NonzeroBinaryVector I) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    refine ⟨⟨quotientUnit i,fun h=>?_⟩⟩
    have e := congrFun h i
    simp [quotientUnit] at e
  have hConn := productTag_connected (I:=I) (J:=DyadicMoveIndex I P)
    (dyadicMoveTag prefixMove) prefixMove
    (fun p=>⟨.inl p,rfl⟩) hAct (fun i j hij=>⟨.inr (.inr (⟨(i,j),hij⟩,true)),rfl⟩)
  obtain ⟨K,hK,H⟩ := uniform_finite_quotient_gap I (B×NonzeroBinaryVector I) (DyadicMoveIndex I P)
    (dyadicMoveTag prefixMove) (fun i=>.inr (.inl (i,true)))
    (fun i j hij=>.inr (.inr (⟨(j,i),hij.symm⟩,false))) (fun _=>rfl) hConn
  exact ⟨K,hK,fun N _ f hf=>H N dyadicQuotientMove (fun _ _=>rfl) (fun _ _ _ _=>rfl) f hf⟩

end BinaryTransitivity

end InvariantsUniversality.InvariantChoice.DyadicSpectralGap
end













section
open Set
open scoped Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.DyadicSpectralGap

def dyadicWord (b : ℕ→Bool) (n : ℕ) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin n=>b i))).cast List.length_ofFn

def dyadicResidue (b : ℕ→Bool) (n : ℕ) : ZMod (2^n) := (dyadicWord b n).toNat

theorem dyadicWord_getLsb (b : ℕ→Bool) (n : ℕ) {i : ℕ} (hi : i<n) :
    (dyadicWord b n).getLsbD i=b i := by
  unfold dyadicWord
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  have hi' : i<(List.ofFn (fun i : Fin n=>b i)).length := by simpa using hi
  rw [←List.getElem_eq_getD (h:=hi') false,List.getElem_ofFn]

theorem dyadicResidue_bit (b : ℕ→Bool) (n i : ℕ) :
    (dyadicResidue b n).val.testBit i=(decide (i<n)&&b i) := by
  have hlt : (dyadicWord b n).toNat<2^n := (dyadicWord b n).toFin.isLt
  rw [dyadicResidue,ZMod.val_natCast,Nat.mod_eq_of_lt hlt]
  by_cases hi : i<n
  · rw [show (dyadicWord b n).toNat.testBit i=(dyadicWord b n).getLsbD i from rfl,
      dyadicWord_getLsb b n hi]
    simp [hi]
  · have h := Nat.testBit_mod_two_pow (dyadicWord b n).toNat n i
    simp only [Nat.mod_eq_of_lt hlt,hi,decide_false] at h
    simpa [hi] using h

def dyadicReduce {m n : ℕ} (h : m≤n) : ZMod (2^n)→+*ZMod (2^m) :=
  ZMod.castHom (Nat.pow_dvd_pow 2 h) _

theorem dyadicReduce_val {m n : ℕ} (h : m≤n) (x : ZMod (2^n)) :
    (dyadicReduce h x).val=x.val%(2^m) := by
  have e := ZMod.natCast_zmod_val x
  have hh := congrArg (dyadicReduce h) e
  rw [map_natCast] at hh
  rw [←hh,ZMod.val_natCast]

theorem dyadicResidue_coherent (b : ℕ→Bool) {m n : ℕ} (h : m≤n) :
    dyadicReduce h (dyadicResidue b n)=dyadicResidue b m := by
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro i
  rw [dyadicReduce_val,Nat.testBit_mod_two_pow,dyadicResidue_bit,dyadicResidue_bit]
  by_cases hi : i<m
  · simp [hi,hi.trans_le h]
  · simp [hi]

def dyadicCoherent (r : ∀ n, ZMod (2^n)) : Prop :=
  ∀ m n (h : m≤n),dyadicReduce h (r n)=r m

def decodeDyadic (r : ∀ n, ZMod (2^n)) (i : ℕ) : Bool :=
  (r (i+1)).val.testBit i

theorem decodeDyadic_residue (b : ℕ→Bool) :
    decodeDyadic (dyadicResidue b)=b := by
  funext i
  simp [decodeDyadic,dyadicResidue_bit]

theorem dyadicResidue_decode {r : ∀ n, ZMod (2^n)} (hr : dyadicCoherent r) (n : ℕ) :
    dyadicResidue (decodeDyadic r) n=r n := by
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro i
  rw [dyadicResidue_bit]
  by_cases hi : i<n
  · have e := congrArg ZMod.val (hr (i+1) n (by omega))
    rw [dyadicReduce_val] at e
    have ee := congrArg (fun k : ℕ=>k.testBit i) e
    change ((r n).val % 2^(i+1)).testBit i=(r (i+1)).val.testBit i at ee
    simpa [Nat.testBit_mod_two_pow,hi,decodeDyadic] using ee.symm
  · have hp := Nat.testBit_mod_two_pow (r n).val n i
    simp only [Nat.mod_eq_of_lt (ZMod.val_lt _),hi,decide_false] at hp
    simpa [hi] using hp.symm

theorem dyadicResidue_eq_iff_prefix (b c : ℕ→Bool) (n : ℕ) :
    dyadicResidue b n=dyadicResidue c n ↔ ∀ i<n,b i=c i := by
  constructor
  · intro h i hi
    have e := congrArg (fun z : ZMod (2^n)=>z.val.testBit i) h
    simpa [dyadicResidue_bit,hi] using e
  · intro h
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<n
    · simp [dyadicResidue_bit,hi,h i hi]
    · simp [dyadicResidue_bit,hi]

def dyadicDigitsEquivCoherent : (ℕ→Bool)≃{r : ∀ n, ZMod (2^n) // dyadicCoherent r} where
  toFun b := ⟨dyadicResidue b,fun _ _ h=>dyadicResidue_coherent b h⟩
  invFun r := decodeDyadic r.1
  left_inv := decodeDyadic_residue
  right_inv r := Subtype.ext (funext (dyadicResidue_decode r.2))


theorem dyadicResidue_surjective (n : ℕ) : Function.Surjective (fun b=>dyadicResidue b n) := by
  intro x
  refine ⟨fun i=>x.val.testBit i,?_⟩
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro i
  rw [dyadicResidue_bit]
  conv_rhs => rw [←Nat.mod_eq_of_lt (ZMod.val_lt x),Nat.testBit_mod_two_pow]

theorem dyadicResidue_cylinder (n : ℕ) (x : ZMod (2^n)) :
    (fun b=>dyadicResidue b n) ⁻¹' {x}={b | ∀ i<n,b i=x.val.testBit i} := by
  have ho : dyadicResidue (fun i=>x.val.testBit i) n=x := by
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro i
    rw [dyadicResidue_bit]
    conv_rhs => rw [←Nat.mod_eq_of_lt (ZMod.val_lt x),Nat.testBit_mod_two_pow]
  ext b
  change dyadicResidue b n=x↔(∀ i<n,b i=x.val.testBit i)
  simpa only [ho] using (dyadicResidue_eq_iff_prefix b (fun i=>x.val.testBit i) n)

def dyadicVectorResidue {I : Type*} (n : ℕ) (b : I→ℕ→Bool) : I→ZMod (2^n) :=
  fun i=>dyadicResidue (b i) n

def dyadicLift {I : Type*} (T : ∀ n,(I→ZMod (2^n))→(I→ZMod (2^n)))
    (b : I→ℕ→Bool) (i : I) : ℕ→Bool :=
  decodeDyadic (fun n=>T n (dyadicVectorResidue n b) i)

def CompatibleResidueMoves {I : Type*} (T : ∀ n,(I→ZMod (2^n))→(I→ZMod (2^n))) : Prop :=
  ∀ m n (h : m≤n) x,
    (fun i=>dyadicReduce h (T n x i))=T m (fun i=>dyadicReduce h (x i))

theorem dyadicLift_residue {I : Type*}
    (T : ∀ n,(I→ZMod (2^n))→(I→ZMod (2^n))) (hT : CompatibleResidueMoves T)
    (b : I→ℕ→Bool) (n : ℕ) :
    dyadicVectorResidue n (dyadicLift T b)=T n (dyadicVectorResidue n b) := by
  funext i
  apply dyadicResidue_decode
  intro m n h
  have h' := congrFun (hT m n h (dyadicVectorResidue n b)) i
  simp only [dyadicVectorResidue,dyadicResidue_coherent] at h'
  exact h'

theorem dyadicVectorResidue_ext {I : Type*} {b c : I→ℕ→Bool}
    (h : ∀ n,dyadicVectorResidue n b=dyadicVectorResidue n c) : b=c := by
  funext i k
  exact (dyadicResidue_eq_iff_prefix (b i) (c i) (k+1)).1 (congrFun (h (k+1)) i) k (Nat.lt_succ_self _)

theorem dyadicLift_inverse {I : Type*}
    (T : ∀ n,(I→ZMod (2^n))≃(I→ZMod (2^n)))
    (hT : CompatibleResidueMoves (fun n=>T n)) (hTinv : CompatibleResidueMoves (fun n=>(T n).symm)) :
    Function.LeftInverse (dyadicLift (fun n=>(T n).symm)) (dyadicLift (fun n=>T n)) := by
  intro b
  apply dyadicVectorResidue_ext
  intro n
  rw [dyadicLift_residue _ hTinv,dyadicLift_residue _ hT,Equiv.symm_apply_apply]

end InvariantsUniversality.InvariantChoice.DyadicSpectralGap
end


namespace InvariantsUniversality.InvariantChoice.DyadicSpectralGap

open Set MeasureTheory MeasurableSpace
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston (PrefixObservations haar_cylinder_eq)
open scoped Classical ENNReal
noncomputable section

instance dyadicZModMeasurable (n : ℕ) : MeasurableSpace (ZMod n) := ⊤
instance dyadicZModSingleton (n : ℕ) : MeasurableSingletonClass (ZMod n) := ⟨fun _=>trivial⟩

def finiteUniform (A : Type*) [Fintype A] [MeasurableSpace A] : Measure A :=
  ((Fintype.card A:ℝ≥0∞)⁻¹) • Measure.count

theorem finiteUniform_singleton {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (a : A) :
    finiteUniform A {a}=(Fintype.card A:ℝ≥0∞)⁻¹ := by
  simp [finiteUniform,Measure.smul_apply]

instance finiteUniform_isProbability (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] : IsProbabilityMeasure (finiteUniform A) := by
  constructor
  rw [← show (⋃ a : A,({a}:Set A))=univ by ext a; simp,
    measure_iUnion (fun a b h=>Set.disjoint_singleton.mpr h) (fun _=>measurableSet_singleton _),
    tsum_fintype]
  simp only [finiteUniform_singleton,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_ne_zero (α:=A))) (ENNReal.natCast_ne_top _)

theorem equal_singleton_law_iff_finiteUniform {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ν : Measure A) [IsProbabilityMeasure ν]
    (h : ∀ a b,ν {a}=ν {b}) : ν=finiteUniform A := by
  apply Measure.ext_of_singleton
  intro a
  have e := measure_iUnion (μ:=ν)
    (fun x y hxy=>Set.disjoint_singleton.mpr hxy)
    (fun x : A=>measurableSet_singleton x)
  have u : (⋃ x : A,{x})=univ := by ext x; simp
  rw [u,measure_univ,tsum_fintype] at e
  simp_rw [h _ a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  rw [finiteUniform_singleton]
  have hpos : (Fintype.card A:ℝ≥0∞)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α:=A))
  have ht : (Fintype.card A:ℝ≥0∞)≠∞ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_right_inj hpos ht).1
  calc
    _ = 1 := e.symm
    _ = _ := (ENNReal.mul_inv_cancel hpos ht).symm

theorem finiteUniform_map_perm {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (e : A≃A) : (finiteUniform A).map e=finiteUniform A := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton a),
    show e ⁻¹' {a}={e.symm a} from by
      ext x
      change e x=a↔x=e.symm a
      exact ⟨fun h=>by simpa using congrArg e.symm h,fun h=>by simpa using congrArg e h⟩,
    finiteUniform_singleton,finiteUniform_singleton]

theorem dyadicResidue_measurable (n : ℕ) :
    Measurable (fun b : Cantor=>dyadicResidue b n) := by
  apply measurable_to_countable'
  intro x
  rw [dyadicResidue_cylinder]
  have e : {b : Cantor | ∀ i<n,b i=x.val.testBit i}=
      PiNat.cylinder (fun i=>x.val.testBit i) n := by
    ext b
    simp only [mem_ofPred_eq,PiNat.mem_cylinder_iff]
  rw [e]
  exact (PiNat.isOpen_cylinder (fun _=>Bool) _ _).measurableSet

theorem dyadicResidue_fair_uniform (n : ℕ) :
    fairHaar.map (fun b : Cantor=>dyadicResidue b n)=finiteUniform (ZMod (2^n)) := by
  let _ : IsProbabilityMeasure (fairHaar.map (fun b : Cantor=>dyadicResidue b n)) :=
    ⟨by rw [Measure.map_apply (dyadicResidue_measurable n) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply equal_singleton_law_iff_finiteUniform
  intro x y
  rw [Measure.map_apply (dyadicResidue_measurable n) (measurableSet_singleton x),
    Measure.map_apply (dyadicResidue_measurable n) (measurableSet_singleton y),
    dyadicResidue_cylinder,dyadicResidue_cylinder]
  have e (z : ZMod (2^n)) : {b : Cantor | ∀ i<n,b i=z.val.testBit i}=
      PiNat.cylinder (fun i=>z.val.testBit i) n := by
    ext b
    simp only [mem_ofPred_eq,PiNat.mem_cylinder_iff]
  rw [e,e]
  exact haar_cylinder_eq n _ _

variable {I A : Type*} [Fintype I] [Fintype A] [Nonempty A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

def dyadicVectorHaar (I : Type*) [Fintype I] : Measure (I→Cantor) :=
  Measure.pi (fun _ : I=>fairHaar)

instance dyadicVectorHaar_isProbability (I : Type*) [Fintype I] :
    IsProbabilityMeasure (dyadicVectorHaar I) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : I=>fairHaar)))

omit [Fintype I] in
theorem dyadicVectorResidue_measurable (n : ℕ) :
    Measurable (dyadicVectorResidue (I:=I) n) :=
  Measurable.of_eval (fun i=>(dyadicResidue_measurable n).comp (measurable_pi_apply i))

theorem dyadicVectorHaar_uniform (n : ℕ) :
    (dyadicVectorHaar I).map (dyadicVectorResidue n)=finiteUniform (I→ZMod (2^n)) := by
  have hE : (dyadicVectorHaar I).map (dyadicVectorResidue n)=
      Measure.pi (fun _ : I=>finiteUniform (ZMod (2^n))) := by
    simp_rw [←dyadicResidue_fair_uniform]
    exact Measure.pi_map_pi (fun _=>(dyadicResidue_measurable n).aemeasurable)
  rw [hE]
  apply equal_singleton_law_iff_finiteUniform
  intro x y
  simp only [Measure.pi_singleton,finiteUniform_singleton]

def dyadicOuterLaw (A I : Type*) [Fintype A] [MeasurableSpace A] [Fintype I] :
    Measure (A×(I→Cantor)) :=
  (finiteUniform A).prod (dyadicVectorHaar I)

instance dyadicOuterLaw_isProbability (A I : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype I] :
    IsProbabilityMeasure (dyadicOuterLaw A I) :=
  inferInstanceAs (IsProbabilityMeasure ((finiteUniform A).prod (dyadicVectorHaar I)))

def dyadicRead (n : ℕ) (z : A×(I→Cantor)) : A×(I→ZMod (2^n)) :=
  (z.1,dyadicVectorResidue n z.2)

omit [Fintype I] [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem dyadicRead_measurable (n : ℕ) : Measurable (dyadicRead (A:=A) (I:=I) n) :=
  measurable_fst.prodMk ((dyadicVectorResidue_measurable n).comp measurable_snd)

theorem dyadicOuterLaw_read_uniform (n : ℕ) :
    (dyadicOuterLaw A I).map (dyadicRead n)=finiteUniform (A×(I→ZMod (2^n))) := by
  have eq : (dyadicOuterLaw A I).map (dyadicRead n)=
      (finiteUniform A).prod (finiteUniform (I→ZMod (2^n))) := by
    rw [←dyadicVectorHaar_uniform n,←Measure.map_id (μ:=finiteUniform A)]
    have hp := Measure.map_prod_map (finiteUniform A) (dyadicVectorHaar I)
      measurable_id (dyadicVectorResidue_measurable (I:=I) n)
    exact hp.symm
  rw [eq]
  apply equal_singleton_law_iff_finiteUniform
  rintro ⟨a,x⟩ ⟨b,y⟩
  rw [←Set.singleton_prod_singleton,←Set.singleton_prod_singleton,Measure.prod_prod,
    Measure.prod_prod,finiteUniform_singleton,finiteUniform_singleton,finiteUniform_singleton,
    finiteUniform_singleton]

omit [Fintype I] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem dyadicRead_surjective (n : ℕ) : Function.Surjective (dyadicRead (A:=A) (I:=I) n) := by
  intro z
  choose b hb using (fun i : I=>dyadicResidue_surjective n (z.2 i))
  exact ⟨(z.1,b),Prod.ext rfl (funext hb)⟩

omit [Fintype I] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem dyadicRead_refines {m n : ℕ} (h : m≤n) :
    dyadicRead (A:=A) (I:=I) m=(fun y : A×(I→ZMod (2^n))=>(y.1,fun i=>dyadicReduce h (y.2 i))) ∘ dyadicRead n := by
  funext z
  exact Prod.ext rfl (funext (fun i=>(dyadicResidue_coherent (z.2 i) h).symm))

def dyadicReadObservations (A I : Type*) [Fintype I] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] : PrefixObservations (Ω:=A×(I→Cantor)) where
  code n := A×(I→ZMod (2^n))
  read n := dyadicRead n
  measurable n := by
    intro U hU
    obtain ⟨S,_,rfl⟩ := hU
    exact dyadicRead_measurable n ((Set.toFinite S).measurableSet)
  refine := by
    intro m n h U hU
    obtain ⟨S,_,rfl⟩ := hU
    refine ⟨(fun y : A×(I→ZMod (2^n))=>(y.1,fun i=>dyadicReduce h (y.2 i))) ⁻¹' S,trivial,?_⟩
    rw [dyadicRead_refines h]
    rfl
  full := by
    let K : MeasurableSpace (A×(I→Cantor)) :=
      ⨆ n,(⊤ : MeasurableSpace (A×(I→ZMod (2^n)))).comap (dyadicRead n)
    have hh (n : ℕ) (f : (A×(I→ZMod (2^n)))→Bool) :
        Measurable[K] (f ∘ dyadicRead n) := by
      apply Measurable.mono _ (le_iSup (fun n=>(⊤ : MeasurableSpace (A×(I→ZMod (2^n)))).comap
        (dyadicRead n)) n) le_rfl
      have hf : @Measurable _ Bool (⊤ : MeasurableSpace (A×(I→ZMod (2^n)))) _ f :=
        fun _ _=>trivial
      exact hf.comp (Measurable.of_comap_le le_rfl)
    have hF : Measurable[K] (Prod.fst : A×(I→Cantor)→A) := by
      have h0 : @Measurable _ A (⊤ : MeasurableSpace (A×(I→ZMod (2^0)))) _ Prod.fst :=
        fun _ _=>trivial
      have h1 := h0.comp (Measurable.of_comap_le
        (f:=dyadicRead (A:=A) (I:=I) 0) le_rfl)
      exact h1.mono (le_iSup (fun n=>(⊤ : MeasurableSpace (A×(I→ZMod (2^n)))).comap
        (dyadicRead n)) 0) le_rfl
    have hBit (i : I) (k : ℕ) : Measurable[K] (fun z : A×(I→Cantor)=>z.2 i k) := by
      have h := hh (k+1) (fun z=> (z.2 i).val.testBit k)
      have e : ((fun z : A×(I→ZMod (2^(k+1)))=>(z.2 i).val.testBit k) ∘ dyadicRead (k+1))=
          (fun z : A×(I→Cantor)=>z.2 i k) := by
        funext z
        simp [dyadicRead,dyadicVectorResidue,dyadicResidue_bit]
      rwa [e] at h
    let _ : MeasurableSpace (A×(I→Cantor)) := K
    have hS : Measurable[K] (Prod.snd : A×(I→Cantor)→(I→Cantor)) :=
      Measurable.of_eval (fun i=>Measurable.of_eval (fun k=>hBit i k))
    have hId : @Measurable _ _ K Prod.instMeasurableSpace (id : (A×(I→Cantor))→_) :=
      hF.prodMk hS
    have hLe := hId.comap_le
    rw [MeasurableSpace.comap_id] at hLe
    exact hLe

theorem compatibleResidueMoves_inverse {I : Type*}
    (T : ∀ n,(I→ZMod (2^n))≃(I→ZMod (2^n)))
    (hT : CompatibleResidueMoves (fun n=>T n)) :
    CompatibleResidueMoves (fun n=>(T n).symm) := by
  intro m n h x
  apply (T m).injective
  change T m (fun i=>dyadicReduce h ((T n).symm x i))=T m ((T m).symm (fun i=>dyadicReduce h (x i)))
  have H := hT m n h ((T n).symm x)
  change (fun i=>dyadicReduce h (T n ((T n).symm x) i))=
    T m (fun i=>dyadicReduce h ((T n).symm x i)) at H
  rw [Equiv.apply_symm_apply] at H ⊢
  exact H.symm

def actualDyadicEquiv {I : Type*}
    (T : ∀ n,(I→ZMod (2^n))≃(I→ZMod (2^n)))
    (hT : CompatibleResidueMoves (fun n=>T n)) : (I→Cantor)≃(I→Cantor) where
  toFun := dyadicLift (fun n=>T n)
  invFun := dyadicLift (fun n=>(T n).symm)
  left_inv := dyadicLift_inverse T hT (compatibleResidueMoves_inverse T hT)
  right_inv := by
    have h := dyadicLift_inverse (fun n=>(T n).symm) (compatibleResidueMoves_inverse T hT) hT
    exact h

theorem dyadicLift_measurable {I : Type*} [Fintype I]
    (T : ∀ n,(I→ZMod (2^n))→(I→ZMod (2^n))) :
    Measurable (dyadicLift T) := by
  refine Measurable.of_eval fun i=>Measurable.of_eval fun k=>?_
  exact (measurable_of_countable
    (fun z : I→ZMod (2^(k+1))=>(T (k+1) z i).val.testBit k)).comp (dyadicVectorResidue_measurable (k+1))

def actualDyadicMeasurableEquiv {I : Type*} [Fintype I]
    (T : ∀ n,(I→ZMod (2^n))≃(I→ZMod (2^n)))
    (hT : CompatibleResidueMoves (fun n=>T n)) : (I→Cantor)≃ᵐ(I→Cantor) where
  toEquiv := actualDyadicEquiv T hT
  measurable_toFun := by
    change Measurable (dyadicLift (fun n=>T n))
    exact dyadicLift_measurable _
  measurable_invFun := by
    change Measurable (dyadicLift (fun n=>(T n).symm))
    exact dyadicLift_measurable _

omit [Nonempty A] in
theorem dyadicOuterLaw_ext_by_reads
    {μ ν : Measure (A×(I→Cantor))} [IsFiniteMeasure μ]
    (h : ∀ n,μ.map (dyadicRead n)=ν.map (dyadicRead n)) : μ=ν := by
  let P := dyadicReadObservations A I
  let C : Set (Set (A×(I→Cantor))) := ⋃ n,{s | MeasurableSet[P.filt n] s}
  have hC : IsPiSystem C := by
    intro s hs t ht _
    obtain ⟨n,hn⟩ := mem_iUnion.mp hs
    obtain ⟨m,hm⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨max n m,
      (P.filt.mono (le_max_left n m) _ hn).inter (P.filt.mono (le_max_right n m) _ hm)⟩
  have hA : (inferInstance : MeasurableSpace (A×(I→Cantor)))=generateFrom C := by
    rw [←P.iSup_filt]
    apply le_antisymm
    · apply iSup_le
      intro n s hs
      exact GenerateMeasurable.basic s (mem_iUnion.mpr ⟨n,hs⟩)
    · apply generateFrom_le
      intro s hs
      obtain ⟨n,hn⟩ := mem_iUnion.mp hs
      exact le_iSup (fun n=>P.filt n) n _ hn
  have hUniv : (⋃ _ : ℕ,(univ : Set (A×(I→Cantor))))=univ := by
    ext z
    exact ⟨fun _=>mem_univ _,fun _=>mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _=>univ) hA hC hUniv
    (fun _=>mem_iUnion.mpr ⟨0,show MeasurableSet[P.filt 0] univ from MeasurableSet.univ⟩)
    (fun _=>measure_ne_top _ _)
  intro s hs
  obtain ⟨n,hn⟩ := mem_iUnion.mp hs
  change @MeasurableSet _ ((⊤ : MeasurableSpace (A×(I→ZMod (2^n)))).comap (dyadicRead n)) s at hn
  obtain ⟨S,_,rfl⟩ := hn
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have e := congrArg (fun z : Measure (A×(I→ZMod (2^n)))=>z S) (h n)
  rwa [Measure.map_apply (dyadicRead_measurable n) hS,Measure.map_apply (dyadicRead_measurable n) hS] at e

theorem dyadicOuterLaw_measurableEquiv_preserving
    (p : A≃A) (T : ∀ n,(I→ZMod (2^n))≃(I→ZMod (2^n)))
    (hT : CompatibleResidueMoves (fun n=>T n)) :
    MeasurePreserving ((p.prodCongr (actualDyadicEquiv T hT)) : (A×(I→Cantor))→_)
      (dyadicOuterLaw A I) (dyadicOuterLaw A I) := by
  let g : (A×(I→Cantor))→(A×(I→Cantor)) := p.prodCongr (actualDyadicEquiv T hT)
  have hg : Measurable g :=
    (measurable_of_countable p).prodMap (actualDyadicMeasurableEquiv T hT).measurable
  refine ⟨hg,?_⟩
  apply dyadicOuterLaw_ext_by_reads
  intro n
  have e : dyadicRead (A:=A) (I:=I) n ∘ g=(p.prodCongr (T n)) ∘ dyadicRead n := by
    funext z
    exact Prod.ext rfl (dyadicLift_residue _ hT z.2 n)
  rw [Measure.map_map (dyadicRead_measurable n) hg,e,←Measure.map_map (measurable_of_countable _)
    (dyadicRead_measurable n),dyadicOuterLaw_read_uniform,finiteUniform_map_perm]

end
end InvariantsUniversality.InvariantChoice.DyadicSpectralGap




open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal Topology
noncomputable section
namespace InvariantsUniversality.Chapter4.Eggleston.PrefixObservations

variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : PrefixObservations (Ω:=Ω)) (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem average_eq_condexp (h : Ω→ℝ) (hh : Integrable h μ)
    (pos : ∀ n x,μ.real (P.cell n x)≠0) (n : ℕ) :
    P.average μ h n = (μ[h | P.filt n]) := by
  funext x
  exact (P.average_condExp_eq μ h hh n x (pos n x)).symm

theorem average_memLp_two (h : Ω→ℝ) (hh : MemLp h 2 μ)
    (pos : ∀ n x,μ.real (P.cell n x)≠0) (n : ℕ) :
    MemLp (P.average μ h n) 2 μ := by
  rw [P.average_eq_condexp μ h (hh.integrable one_le_two) pos n]
  exact hh.condExp one_le_two

omit [IsProbabilityMeasure μ] in
theorem average_equivariant (e : Ω≃ᵐΩ) (he : MeasurePreserving e μ μ)
    (q : ∀ n,P.code n≃P.code n) (hq : ∀ n x,P.read n (e x)=q n (P.read n x))
    (h : Ω→ℝ) (n : ℕ) (x : Ω) :
    P.average μ h n (e x)=P.average μ (h ∘ e) n x := by
  have ht : P.cell n (e x)=e '' P.cell n x := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
      change P.read n (e.symm y)=P.read n x
      apply (q n).injective
      rw [←hq, e.apply_symm_apply,←hq]
      exact hy
    · rintro ⟨z,hz,rfl⟩
      change P.read n (e z)=P.read n (e x)
      rw [hq,hq]
      exact congrArg (q n) hz
  have hm : μ.real (P.cell n (e x))=μ.real (P.cell n x) := by
    rw [ht,measureReal_def,measureReal_def]
    congr 1
    rw [←he.map_eq,Measure.map_apply he.measurable
      (e.measurableEmbedding.measurableSet_image' (P.cell_measurable n x)),
      e.injective.preimage_image]
    rw [he.map_eq]
  unfold average
  rw [hm,ht,he.setIntegral_image_emb e.measurableEmbedding]
  rfl

theorem average_energy_le (e : Ω≃ᵐΩ) (he : MeasurePreserving e μ μ)
    (q : ∀ n,P.code n≃P.code n) (hq : ∀ n x,P.read n (e x)=q n (P.read n x))
    (h : Ω→ℝ) (hh : MemLp h 2 μ) (pos : ∀ n x,μ.real (P.cell n x)≠0) (n : ℕ) :
    (∫ x,(P.average μ h n (e x)-P.average μ h n x)^2 ∂μ) ≤
      ∫ x,(h (e x)-h x)^2 ∂μ := by
  let g : Ω→ℝ := h ∘ e - h
  have hh' := hh.comp_measurePreserving he
  have hg : MemLp g 2 μ := hh'.sub hh
  have hh1 := hh.integrable one_le_two
  have hh2 := hh'.integrable one_le_two
  have heq : ∀ x,P.average μ h n (e x)-P.average μ h n x=P.average μ g n x := by
    intro x
    rw [P.average_equivariant μ e he q hq]
    unfold average
    simp only [g,Pi.sub_apply]
    rw [←sub_div, integral_sub hh2.integrableOn hh1.integrableOn]
  simp_rw [heq]
  rw [P.average_eq_condexp μ g (hg.integrable one_le_two) pos n]
  have hi := hg.integrable_sq
  have hj := InvariantsUniversality.InvariantChoice.PredictionChange.square_conditional_Jensen
    (P.filt.le n) hg
  have hintegr := (hg.condExp one_le_two : MemLp (μ[g | P.filt n]) 2 μ).integrable_sq
  calc
    _ ≤ (∫ x, μ[g^2 | P.filt n] x ∂μ) := integral_mono_ae hintegr integrable_condExp hj
    _ = _ := integral_condExp (P.filt.le n)

theorem average_fatou_le (h : Ω→ℝ) (hh : MemLp h 2 μ) (mh : Measurable h)
    (pos : ∀ n x,μ.real (P.cell n x)≠0) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ n,(∫ x,(P.average μ h n x)^2 ∂μ)≤C) :
    (∫ x,(h x)^2 ∂μ)≤C := by
  let a : ℕ→Ω→ENNReal := fun n x=>ENNReal.ofReal ((P.average μ h n x)^2)
  have ha (n) : Measurable (a n) := by
    change Measurable (fun x=>ENNReal.ofReal ((P.average μ h n x)^2))
    rw [P.average_eq_condexp μ h (hh.integrable one_le_two) pos n]
    exact ((stronglyMeasurable_condExp.measurable.mono (P.filt.le n) le_rfl).pow_const 2).ennreal_ofReal
  have hpoint : (fun x=>ENNReal.ofReal ((h x)^2))=ᵐ[μ] (fun x=>liminf (fun n=>a n x) atTop) := by
    filter_upwards [P.tendsto_average_ae μ h (hh.integrable one_le_two) mh pos] with x hx
    exact (ENNReal.tendsto_ofReal (hx.pow 2)).liminf_eq.symm
  have hNum (n) : (∫⁻ x,a n x ∂μ)≤ENNReal.ofReal C := by
    change (∫⁻ x,ENNReal.ofReal ((P.average μ h n x)^2) ∂μ)≤ENNReal.ofReal C
    rw [←ofReal_integral_eq_lintegral_ofReal (P.average_memLp_two μ h hh pos n).integrable_sq
      (ae_of_all _ (fun _=>sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_integral_eq_lintegral_ofReal hh.integrable_sq (ae_of_all _ (fun _=>sq_nonneg _)),
    lintegral_congr_ae hpoint]
  exact (lintegral_liminf_le ha).trans (liminf_le_of_frequently_le' (Filter.Frequently.of_forall hNum))

theorem centered_gap_of_prefixes {J : Type*} [Fintype J]
    (e : J→Ω≃ᵐΩ) (he : ∀ j,MeasurePreserving (e j) μ μ)
    (q : ∀ (_j : J) n,P.code n≃P.code n) (hq : ∀ j n x,P.read n (e j x)=q j n (P.read n x))
    (pos : ∀ n x,μ.real (P.cell n x)≠0) (K : ℝ) (hK : 0≤K)
    (hLevel : ∀ n (a : P.code n→ℝ), (∫ x,a (P.read n x) ∂μ)=0 →
      (∫ x,(a (P.read n x))^2 ∂μ)≤
        K*∑ j,∫ x,(a (P.read n (e j x))-a (P.read n x))^2 ∂μ) :
    ∀ h : Ω→ℝ,MemLp h 2 μ→(∫ x,(h x-(∫ y,h y ∂μ))^2 ∂μ)≤
      K*∑ j,∫ x,(h (e j x)-h x)^2 ∂μ := by
  intro f hf
  let u := hf.aestronglyMeasurable.mk f
  have mu : Measurable u := hf.aestronglyMeasurable.measurable_mk
  have eu : f=ᵐ[μ] u := hf.aestronglyMeasurable.ae_eq_mk
  have hU : MemLp u 2 μ := (memLp_congr_ae eu).mp hf
  let h := fun x=>u x-(∫ y,u y ∂μ)
  have mh : Measurable h := mu.sub measurable_const
  have hh : MemLp h 2 μ := hU.sub (memLp_const _)
  have hm : (∫ x,h x ∂μ)=0 := by
    simp [h,integral_sub (hU.integrable one_le_two) (integrable_const _)]
  let C := K*∑ j,∫ x,(h (e j x)-h x)^2 ∂μ
  have hC : 0≤C := mul_nonneg hK (Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _)))
  have hb (n : ℕ) : (∫ x,(P.average μ h n x)^2 ∂μ)≤C := by
    let a : P.code n→ℝ := fun z=>
      (∫ x in (P.read n) ⁻¹' {z},h x ∂μ)/μ.real ((P.read n) ⁻¹' {z})
    have ha (x) : a (P.read n x)=P.average μ h n x := rfl
    have hma : (∫ x,a (P.read n x) ∂μ)=0 := by
      simp_rw [ha]
      rw [P.average_eq_condexp μ h (hh.integrable one_le_two) pos n,integral_condExp (P.filt.le n),hm]
    have hl := hLevel n a hma
    simp_rw [ha] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun j _=>P.average_energy_le μ (e j) (he j) (q j) (hq j) h hh pos n)) hK)
  have hf' := P.average_fatou_le μ h hh mh pos C hC hb
  have H : (∫ y,f y ∂μ)=(∫ y,u y ∂μ) := integral_congr_ae eu
  have hleft : (∫ x,(f x-(∫ y,f y ∂μ))^2 ∂μ)=(∫ x,(h x)^2 ∂μ) := by
    rw [H]
    apply integral_congr_ae
    filter_upwards [eu] with x hx
    simp [h,hx]
  rw [hleft]
  refine hf'.trans ?_
  apply le_of_eq
  unfold C
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [eu,(he j).quasiMeasurePreserving.ae_eq_comp eu] with x hx hj
  have hj' : f (e j x)=u (e j x) := hj
  simp [h,hx,hj']

end InvariantsUniversality.Chapter4.Eggleston.PrefixObservations



open Set MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.DyadicSpectralGap

open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.SpectralStraightening (ScalarSpectralGap)

theorem compatibleDyadicQuotient {I P : Type*} (j : DyadicMoveIndex I P) :
    CompatibleResidueMoves (fun n=>dyadicQuotientMove (N:=2^n) j) := by
  intro m n h x
  rcases j with p|⟨i,b⟩|⟨⟨⟨i,j⟩,hij⟩,b⟩
  · rfl
  · funext k
    cases b <;> by_cases hk : k=i <;>
      simp [dyadicQuotientMove,Equiv.addRight,quotientUnit,hk,map_add,map_neg]
  · funext k
    cases b <;> by_cases hk : k=j <;>
      simp [dyadicQuotientMove,frequencyShearEquiv,frequencyShear,hk,map_add,map_neg]



/-- The digit model is the full Borel inverse limit, not a proper conull carrier. -/
def dyadicDigitsMeasurableEquivCoherent :
    Cantor≃ᵐ{r : ∀ n, ZMod (2^n) // dyadicCoherent r} where
  toEquiv := dyadicDigitsEquivCoherent
  measurable_toFun := (Measurable.of_eval fun n=>dyadicResidue_measurable n).subtype_mk
  measurable_invFun := by
    refine Measurable.of_eval fun k=>?_
    change Measurable (fun r : {r : ∀ n,ZMod (2^n) // dyadicCoherent r}=>r.1 (k+1) |>.val.testBit k)
    exact (measurable_of_countable (fun z : ZMod (2^(k+1))=>z.val.testBit k)).comp
      ((measurable_pi_apply (k+1)).comp measurable_subtype_coe)

/-- Addition by an arbitrary element of the inverse limit, not just by an integer. -/
theorem compatibleDyadicTranslation {I : Type*} (t : I→Cantor) :
    CompatibleResidueMoves (fun n=>Equiv.addRight (dyadicVectorResidue n t)) := by
  intro m n h x
  funext i
  change dyadicReduce h (x i+dyadicResidue (t i) n)=
    dyadicReduce h (x i)+dyadicResidue (t i) m
  rw [map_add,dyadicResidue_coherent _ h]

def dyadicVectorTranslation {I : Type*} (t : I→Cantor) : (I→Cantor)≃(I→Cantor) :=
  actualDyadicEquiv (fun n=>Equiv.addRight (dyadicVectorResidue n t)) (compatibleDyadicTranslation t)

theorem dyadicVectorTranslation_residue {I : Type*} (t x : I→Cantor) (n : ℕ) :
    dyadicVectorResidue n (dyadicVectorTranslation t x)=
      dyadicVectorResidue n x+dyadicVectorResidue n t :=
  dyadicLift_residue _ (compatibleDyadicTranslation t) x n

theorem dyadicVectorHaar_translation {I : Type*} [Fintype I] (t : I→Cantor) :
    MeasurePreserving (dyadicVectorTranslation t) (dyadicVectorHaar I) (dyadicVectorHaar I) := by
  let _ : MeasurableSpace Unit := ⊤
  let _ : MeasurableSingletonClass Unit := ⟨fun _=>trivial⟩
  let u := dyadicVectorTranslation t
  have hp := dyadicOuterLaw_measurableEquiv_preserving (Equiv.refl Unit)
    (fun n=>Equiv.addRight (dyadicVectorResidue n t)) (compatibleDyadicTranslation t)
  have hu : Measurable u :=
    (actualDyadicMeasurableEquiv _ (compatibleDyadicTranslation t)).measurable
  refine ⟨hu,?_⟩
  have he := congrArg (fun ν : Measure (Unit×(I→Cantor))=>ν.map Prod.snd) hp.map_eq
  change ((dyadicOuterLaw Unit I).map
      (fun x : Unit×(I→Cantor)=>(x.1,u x.2))).map Prod.snd=
    (dyadicOuterLaw Unit I).map Prod.snd at he
  have hpair : Measurable (fun x : Unit×(I→Cantor)=>(x.1,u x.2)) :=
    measurable_fst.prodMk (hu.comp measurable_snd)
  rw [Measure.map_map measurable_snd hpair] at he
  change (dyadicOuterLaw Unit I).map (u ∘ Prod.snd)=(dyadicOuterLaw Unit I).map Prod.snd at he
  rw [←Measure.map_map hu measurable_snd,dyadicOuterLaw,Measure.map_snd_prod] at he
  simpa using he

variable {I P B : Type*} [Fintype I] [Fintype B] [Nonempty B]
  [MeasurableSpace B] [MeasurableSingletonClass B]

abbrev ActualDyadicSpace (B I : Type*) := (B×NonzeroBinaryVector I)×(I→Cantor)

def actualDyadicMove (prefixMove : P→B≃B) (j : DyadicMoveIndex I P) :
    ActualDyadicSpace B I≃ᵐActualDyadicSpace B I where
  toEquiv := (dyadicMoveTag prefixMove j).prodCongr
      (actualDyadicEquiv (fun n=>dyadicQuotientMove (N:=2^n) j) (compatibleDyadicQuotient j))
  measurable_toFun := (measurable_of_countable (dyadicMoveTag prefixMove j)).prodMap
    (actualDyadicMeasurableEquiv _ (compatibleDyadicQuotient j)).measurable
  measurable_invFun := (measurable_of_countable (dyadicMoveTag prefixMove j).symm).prodMap
    (actualDyadicMeasurableEquiv _ (compatibleDyadicQuotient j)).symm.measurable

def dyadicActualQuotientMove (prefixMove : P→B≃B) (j : DyadicMoveIndex I P) (n : ℕ) :
    ((B×NonzeroBinaryVector I)×(I→ZMod (2^n)))≃((B×NonzeroBinaryVector I)×(I→ZMod (2^n))) :=
  (dyadicMoveTag prefixMove j).prodCongr (dyadicQuotientMove j)

omit [Nonempty B] in
theorem actualDyadicMove_read (prefixMove : P→B≃B) (j : DyadicMoveIndex I P) (n : ℕ)
    (x : ActualDyadicSpace B I) :
    dyadicRead n (actualDyadicMove prefixMove j x)=
      dyadicActualQuotientMove prefixMove j n (dyadicRead n x) :=
  Prod.ext rfl (dyadicLift_residue _ (compatibleDyadicQuotient j) x.2 n)

theorem nonemptyNonzeroBinaryVector (I : Type*) [Nonempty I] :
    Nonempty (NonzeroBinaryVector I) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  refine ⟨⟨quotientUnit i,fun h=>?_⟩⟩
  have e := congrFun h i
  simp [quotientUnit] at e

theorem actualDyadicMove_preserving [Nonempty I] (prefixMove : P→B≃B) (j : DyadicMoveIndex I P) :
    MeasurePreserving (actualDyadicMove prefixMove j)
      (dyadicOuterLaw (B×NonzeroBinaryVector I) I) (dyadicOuterLaw (B×NonzeroBinaryVector I) I) := by
  let _ := nonemptyNonzeroBinaryVector I
  exact dyadicOuterLaw_measurableEquiv_preserving (dyadicMoveTag prefixMove j)
    (fun n=>dyadicQuotientMove (N:=2^n) j) (compatibleDyadicQuotient j)

section FiniteRealReads
variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

abbrev DyadicCode (A I : Type*) (n : ℕ) := A×(I→ZMod (2^n))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem dyadicCode_mass_pos (n : ℕ) :
    0<(((Fintype.card (DyadicCode A I n):ENNReal)⁻¹).toReal) := by
  have h : 0<Fintype.card (DyadicCode A I n) := Fintype.card_pos
  rw [ENNReal.toReal_pos_iff]
  exact ⟨ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _),ENNReal.inv_lt_top.2 (by exact_mod_cast h)⟩

theorem dyadicRead_cell_mass (n : ℕ) (x : A×(I→Cantor)) :
    (dyadicOuterLaw A I).real ((dyadicReadObservations A I).cell n x)=
      (((Fintype.card (DyadicCode A I n):ENNReal)⁻¹).toReal) := by
  have e := congrArg (fun μ : Measure (DyadicCode A I n)=>μ {dyadicRead n x})
    (dyadicOuterLaw_read_uniform (A:=A) (I:=I) n)
  rw [Measure.map_apply (dyadicRead_measurable n) (measurableSet_singleton _),
    finiteUniform_singleton] at e
  exact congrArg ENNReal.toReal e

theorem dyadicRead_integral_sum (n : ℕ) (a : DyadicCode A I n→ℝ) :
    (∫ x,a (dyadicRead n x) ∂dyadicOuterLaw A I)=
      (((Fintype.card (DyadicCode A I n):ENNReal)⁻¹).toReal)*∑ z,a z := by
  rw [←integral_map (dyadicRead_measurable n).aemeasurable
    (measurable_of_countable a).aestronglyMeasurable,dyadicOuterLaw_read_uniform]
  rw [integral_fintype]
  · simp only [measureReal_def,finiteUniform_singleton,smul_eq_mul,Finset.mul_sum]
  · exact Integrable.of_finite

end FiniteRealReads

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem actual_finite_gap_real [Fintype P] [Nontrivial I]
    (prefixMove : P→B≃B) (hAct : ∀ b b' : B,∃ p,prefixMove p b=b') :
    ∃ K : ℝ,0<K ∧ ∀ n (a : DyadicCode (B×NonzeroBinaryVector I) I n→ℝ), (∑ z,a z)=0 →
      (∑ z,(a z)^2)≤K*∑ j : DyadicMoveIndex I P,∑ z,
        (a (dyadicActualQuotientMove prefixMove j n z)-a z)^2 := by
  obtain ⟨K,hK,H⟩ := actual_dyadic_finite_quotient_gap (I:=I) prefixMove hAct
  refine ⟨K,hK,?_⟩
  intro n a ha
  let f : DyadicCode (B×NonzeroBinaryVector I) I n→ℂ := fun z=>(a z:ℂ)
  have hf : (∑ z,f z)=0 := by
    change (∑ z,(a z:ℂ))=0
    rw [←Complex.ofReal_sum,ha,Complex.ofReal_zero]
  have hh := H (2^n) f hf
  have em (j : DyadicMoveIndex I P) (z : DyadicCode (B×NonzeroBinaryVector I) I n) :
      dyadicActualQuotientMove prefixMove j n z=
        (dyadicMoveTag prefixMove j z.1,dyadicQuotientMove j z.2) := rfl
  simp only [em]
  simpa only [blockMoveEnergy,matrixSquare,f,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    productMove] using hh

open InvariantsUniversality.Chapter4.Eggleston (PrefixObservations)

theorem actual_dyadic_gap_indexed [Fintype P] [Nontrivial I]
    (prefixMove : P→B≃B) (hAct : ∀ b b' : B,∃ p,prefixMove p b=b') :
    ∃ K : ℝ,0<K ∧ ∀ h : ActualDyadicSpace B I→ℝ,
      MemLp h 2 (dyadicOuterLaw (B×NonzeroBinaryVector I) I) →
      (∫ x,(h x-(∫ y,h y ∂dyadicOuterLaw (B×NonzeroBinaryVector I) I))^2
        ∂dyadicOuterLaw (B×NonzeroBinaryVector I) I)≤
      K*∑ j : DyadicMoveIndex I P, ∫ x,(h (actualDyadicMove prefixMove j x)-h x)^2
        ∂dyadicOuterLaw (B×NonzeroBinaryVector I) I := by
  let A := B×NonzeroBinaryVector I
  let _ := nonemptyNonzeroBinaryVector I
  let μ := dyadicOuterLaw A I
  let R := dyadicReadObservations A I
  obtain ⟨K,hK,H⟩ := actual_finite_gap_real (I:=I) prefixMove hAct
  refine ⟨K,hK,?_⟩
  apply R.centered_gap_of_prefixes μ (actualDyadicMove prefixMove)
    (actualDyadicMove_preserving prefixMove) (dyadicActualQuotientMove prefixMove)
    (actualDyadicMove_read prefixMove)
    (fun n x=>ne_of_gt ((dyadicRead_cell_mass n x).symm ▸ dyadicCode_mass_pos (A:=A) (I:=I) n)) K hK.le
  intro n a ha
  change DyadicCode A I n→ℝ at a
  let w := (((Fintype.card (DyadicCode A I n):ENNReal)⁻¹).toReal)
  have hw : 0<w := dyadicCode_mass_pos (A:=A) (I:=I) n
  change (∫ x,a (dyadicRead n x) ∂μ)=0 at ha
  have ha' : w*(∑ z,a z)=0 := (dyadicRead_integral_sum n a).symm.trans ha
  have hZ : (∑ z,a z)=0 := (mul_eq_zero.mp ha').resolve_left hw.ne'
  have hs := H n a hZ
  change (∫ x,(a (dyadicRead n x))^2 ∂μ)≤K*∑ j : DyadicMoveIndex I P,
    ∫ x,(a (dyadicRead n (actualDyadicMove prefixMove j x))-a (dyadicRead n x))^2 ∂μ
  rw [show (∫ x,(a (dyadicRead n x))^2 ∂μ)=w*∑ z,(a z)^2 from
    dyadicRead_integral_sum n (fun z=>(a z)^2)]
  have edge (j : DyadicMoveIndex I P) :
      (∫ x,(a (dyadicRead n (actualDyadicMove prefixMove j x))-a (dyadicRead n x))^2 ∂μ)=
      w*∑ z,(a (dyadicActualQuotientMove prefixMove j n z)-a z)^2 := by
    refine (integral_congr_ae (ae_of_all μ (fun x=>?_))).trans
      (dyadicRead_integral_sum n (fun z=>(a (dyadicActualQuotientMove prefixMove j n z)-a z)^2))
    rw [actualDyadicMove_read prefixMove j n x]
  simp_rw [edge]
  rw [←Finset.mul_sum,mul_left_comm K w]
  exact mul_le_mul_of_nonneg_left hs hw.le

def actualDyadicGenerators [Fintype P] (prefixMove : P→B≃B) :
    Finset (ActualDyadicSpace B I→ActualDyadicSpace B I) :=
  Finset.univ.image (fun j : DyadicMoveIndex I P=>⇑(actualDyadicMove prefixMove j))

theorem printed_dyadic_haar_spectral_gap_10_A_3 [Fintype P] [Nontrivial I]
    (prefixMove : P→B≃B) (hAct : ∀ b b' : B,∃ p,prefixMove p b=b') :
    ∃ K : ℝ,0<K ∧ ScalarSpectralGap (dyadicOuterLaw (B×NonzeroBinaryVector I) I)
      (actualDyadicGenerators prefixMove) K := by
  obtain ⟨K,hK,H⟩ := actual_dyadic_gap_indexed (I:=I) prefixMove hAct
  refine ⟨K*(1+Fintype.card (DyadicMoveIndex I P)),mul_pos hK (by positivity),?_⟩
  intro h hh
  refine (H h hh).trans ?_
  let μ := dyadicOuterLaw (B×NonzeroBinaryVector I) I
  let E := fun (s : ActualDyadicSpace B I→ActualDyadicSpace B I)=>∫ x,(h (s x)-h x)^2 ∂μ
  change K*∑ j : DyadicMoveIndex I P,E (actualDyadicMove prefixMove j)≤
    (K*(1+Fintype.card (DyadicMoveIndex I P)))*∑ s∈actualDyadicGenerators prefixMove,E s
  have hE (s) : 0≤E s := integral_nonneg (fun _=>sq_nonneg _)
  have hg (j : DyadicMoveIndex I P) : E (actualDyadicMove prefixMove j)≤
      ∑ s∈actualDyadicGenerators prefixMove,E s := by
    apply Finset.single_le_sum (fun f _=>hE f)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  calc
    _ ≤ K*(∑ _j : DyadicMoveIndex I P,∑ s∈actualDyadicGenerators prefixMove,E s) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _=>hg j)) hK.le
    _ = K*(Fintype.card (DyadicMoveIndex I P)*∑ s∈actualDyadicGenerators prefixMove,E s) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      have hp := Finset.sum_nonneg (fun f _=>hE f) (s:=actualDyadicGenerators prefixMove)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hp) hK.le


omit [Fintype I] [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem dyadicMoveTag_shear_mod_two (prefixMove : P→B≃B) (i j : I) (hij : i≠j) (b : Bool)
    (x : B×NonzeroBinaryVector I) :
    ((dyadicMoveTag prefixMove (.inr (.inr (⟨(i,j),hij⟩,b))) x).2 : I→ZMod 2)=
      dyadicQuotientMove (N:=2) (.inr (.inr (⟨(i,j),hij⟩,b)) : DyadicMoveIndex I P) x.2.1 := by
  cases b
  · have h : (-1:ZMod 2)=1 := by decide
    change frequencyShearEquiv hij 1 x.2.1=frequencyShearEquiv hij (-1) x.2.1
    rw [h]
  · rfl

end InvariantsUniversality.InvariantChoice.DyadicSpectralGap

#print axioms InvariantsUniversality.InvariantChoice.DyadicSpectralGap.printed_dyadic_haar_spectral_gap_10_A_3
#print axioms InvariantsUniversality.InvariantChoice.DyadicSpectralGap.dyadicVectorHaar_translation
#print axioms InvariantsUniversality.InvariantChoice.DyadicSpectralGap.dyadicMoveTag_shear_mod_two
#print axioms InvariantsUniversality.InvariantChoice.DyadicSpectralGap.dyadicDigitsMeasurableEquivCoherent
