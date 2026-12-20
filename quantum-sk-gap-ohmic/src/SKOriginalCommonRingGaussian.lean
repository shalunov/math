module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import SKSeparablePhysicalKernel
public import Mathlib.Logic.Equiv.Fin.Rotate
public import SKOriginalMarkedSpinPath
public import SKOriginalCalendarClosedTrace

@[expose] public section


-- SOURCE SEGMENT SKCalendarFiniteFubini


noncomputable section
open Set Filter Finset MeasureTheory

namespace SK.PhysicalRenewal.Mehl
variable {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)] {n : ℕ}

/-- Integrating the last concrete endpoint in a finite physical spatial
calendar, with no reindexing of the earlier endpoint clocks. -/
theorem physical_integral_fin_snoc (F : (Fin (n+1)→X)→ℝ) (hF : Integrable F) :
    (∫ v,F v) = ∫ y : X,∫ x : Fin n→X,F (Fin.snoc x y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) (Fin.last n)).symm
  have hE : MeasurePreserving e ((volume : Measure X).prod (volume : Measure (Fin n→X)))
      (volume : Measure (Fin (n+1)→X)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => X) (Fin.last n)).symm
  have he (p : X×(Fin n→X)) : e p=Fin.snoc p.2 p.1 := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_last',Equiv.coe_fn_mk]
  have hP : Integrable (F ∘ e) ((volume : Measure X).prod (volume : Measure (Fin n→X))) :=
    (hE.integrable_comp_emb e.measurableEmbedding).mpr hF
  calc
    _ = ∫ p,F (e p) ∂((volume : Measure X).prod (volume : Measure (Fin n→X))) :=
      (hE.integral_comp' F).symm
    _ = ∫ y : X,∫ x : Fin n→X,F (Fin.snoc x y) := by
      change (∫ p,(F ∘ e) p ∂((volume : Measure X).prod (volume : Measure (Fin n→X))))=_
      rw [integral_prod _ hP]
      simp_rw [Function.comp_apply,he]

/-- Integrating the literal first endpoint and the retained tail of a
physical finite ensemble. This gives the closed circle basepoint split. -/
theorem physical_integral_fin_cons (F : (Fin (n+1)→X)→ℝ) (hF : Integrable F) :
    (∫ v,F v) = ∫ y : X,∫ x : Fin n→X,F (Fin.cons y x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm
  have hE : MeasurePreserving e ((volume : Measure X).prod (volume : Measure (Fin n→X)))
      (volume : Measure (Fin (n+1)→X)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm
  have he (p : X×(Fin n→X)) : e p=Fin.cons p.1 p.2 := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero',Equiv.coe_fn_mk]
  have hP : Integrable (F ∘ e) ((volume : Measure X).prod (volume : Measure (Fin n→X))) :=
    (hE.integrable_comp_emb e.measurableEmbedding).mpr hF
  calc
    _ = ∫ p,F (e p) ∂((volume : Measure X).prod (volume : Measure (Fin n→X))) :=
      (hE.integral_comp' F).symm
    _ = ∫ y : X,∫ x : Fin n→X,F (Fin.cons y x) := by
      change (∫ p,(F ∘ e) p ∂((volume : Measure X).prod (volume : Measure (Fin n→X))))=_
      rw [integral_prod _ hP]
      simp_rw [Function.comp_apply,he]

#print axioms physical_integral_fin_snoc
#print axioms physical_integral_fin_cons
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKPhysicalKernelAssocPointwise


noncomputable section
open Set Filter MeasureTheory

namespace SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable {w : X→ℝ} (hw : ∀x,0≤w x) (hm : Measurable w) (hl : MemLp w 2 μ)

/-- Associativity at every retained physical coordinate, not just
equality of the corresponding Hilbert operators modulo null sets. -/
theorem physical_comp_value_assoc (k l r : BoundedPhysicalKernel w) (x y : X) :
    (comp hw hm hl k (comp hw hm hl l r)).value x y =
      (comp hw hm hl (comp hw hm hl k l) r).value x y := by
  let F (p : X×X) := k.value x p.1*l.value p.1 p.2*r.value p.2 y
  let C := k.bound*l.bound*r.bound*w x*w y
  have hmeas : Measurable F :=
    ((k.jointly.comp (measurable_const.prodMk measurable_fst)).mul l.jointly).mul
      (r.jointly.comp (measurable_snd.prodMk measurable_const))
  have hws := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hl
  have hG : Integrable (fun p : X×X=>C*(w p.1^2*w p.2^2)) (μ.prod μ) :=
    (hws.mul_prod hws).const_mul _
  have hF : Integrable F (μ.prod μ) := by
    apply hG.mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      unfold F C
      rw [abs_mul,abs_mul]
      calc
        _ ≤ (k.bound*w x*w p.1)*(l.bound*w p.1*w p.2)*(r.bound*w p.2*w y) := by
          apply mul_le_mul
          · exact mul_le_mul (k.dom x p.1) (l.dom p.1 p.2) (abs_nonneg _)
              (mul_nonneg (mul_nonneg k.nonneg (hw x)) (hw p.1))
          · exact r.dom _ _
          · positivity
          · exact mul_nonneg (mul_nonneg (mul_nonneg k.nonneg (hw x)) (hw p.1))
              (mul_nonneg (mul_nonneg l.nonneg (hw p.1)) (hw p.2))
        _ = _ := by ring
  change (∫ a,k.value x a*(∫ b,l.value a b*r.value b y ∂μ) ∂μ)=
    (∫ b,(∫ a,k.value x a*l.value a b ∂μ)*r.value b y ∂μ)
  simp_rw [←integral_const_mul,←integral_mul_const,←mul_assoc]
  exact integral_integral_swap hF

/-- The genuine closed two-slab trace is the diagonal integral of their
physical coordinate convolution, with no conditional trace cyclicity. -/
theorem physical_closed_pair_eq_composed_diagonal (k l : BoundedPhysicalKernel w) :
    (∫ x,∫ y,k.value y x*l.value x y ∂μ ∂μ) =
      ∫ y,(comp hw hm hl k l).value y y ∂μ := by
  let F (p : X×X) := k.value p.2 p.1*l.value p.1 p.2
  have hmeas : Measurable F := (k.jointly.comp measurable_swap).mul l.jointly
  have hws := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hl
  have hG : Integrable (fun p : X×X=>(k.bound*l.bound)*(w p.1^2*w p.2^2)) (μ.prod μ) :=
    (hws.mul_prod hws).const_mul _
  have hF : Integrable F (μ.prod μ) := by
    apply hG.mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      unfold F
      rw [abs_mul]
      calc
        _ ≤ (k.bound*w p.2*w p.1)*(l.bound*w p.1*w p.2) :=
          mul_le_mul (k.dom _ _) (l.dom _ _) (abs_nonneg _)
            (mul_nonneg (mul_nonneg k.nonneg (hw _)) (hw _))
        _ = _ := by ring
  exact integral_integral_swap hF

#print axioms physical_comp_value_assoc
#print axioms physical_closed_pair_eq_composed_diagonal
end SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel

-- SOURCE SEGMENT SKLiteralCalendarConvolution


noncomputable section
open Set Filter Finset MeasureTheory

namespace SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel
variable {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
variable {w : X→ℝ} (hw : ∀ x,0≤w x) (hm : Measurable w)
    (hL : MemLp w 2 (volume : Measure X))

def chain (κ : ℕ→BoundedPhysicalKernel w) : ℕ→BoundedPhysicalKernel w
  | 0 => κ 0
  | n+1 => comp hw hm hL (κ (n+1)) (chain κ n)

def literalOpenVertices (z : Fin n→X) (out input : X) : Fin (n+2)→X :=
  Fin.cons input (Fin.snoc z out)

/-- Finite product over the actual elapsed physical endpoint list. The
left argument of each interval kernel is its output, the right its input. -/
def literalOpenSample (κ : ℕ→BoundedPhysicalKernel w) (n : ℕ)
    (z : Fin n→X) (out input : X) : ℝ :=
  ∏ i : Fin (n+1), (κ i).value (literalOpenVertices z out input i.succ)
    (literalOpenVertices z out input i.castSucc)

omit [MeasureSpace X] [SigmaFinite (volume : Measure X)] in
private theorem literalOpenVertices_snoc_prefix (z : Fin n→X) (out input mid : X)
    (i : Fin (n+2)) :
    literalOpenVertices (Fin.snoc z mid) out input i.castSucc=literalOpenVertices z mid input i := by
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · simp only [literalOpenVertices,Fin.castSucc_succ,Fin.cons_succ,Fin.snoc_castSucc]

omit [SigmaFinite (volume : Measure X)] in
theorem literalOpenSample_snoc (κ : ℕ→BoundedPhysicalKernel w) (n : ℕ)
    (z : Fin n→X) (out input mid : X) :
    literalOpenSample κ (n+1) (Fin.snoc z mid) out input =
      (κ (n+1)).value out mid*literalOpenSample κ n z mid input := by
  unfold literalOpenSample
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.succ_castSucc,literalOpenVertices_snoc_prefix]
  rw [mul_comm]
  congr 1
  simp only [Fin.succ_last,literalOpenVertices,Fin.cons_last,Fin.snoc_last,Fin.val_last]

omit [SigmaFinite (volume : Measure X)] in
private theorem literalOpenVertices_measurable (n : ℕ) (i : Fin (n+2)) :
    Measurable (fun p : (Fin n→X)×(X×X) => literalOpenVertices p.1 p.2.1 p.2.2 i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact measurable_snd.snd
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · simpa only [literalOpenVertices,Fin.cons_succ,Fin.snoc_last] using
        (measurable_snd.fst : Measurable (fun p : (Fin n→X)×(X×X)=>p.2.1))
    · have hK := (measurable_pi_apply (X:=fun (_ : Fin n) => X) k).comp
          (measurable_fst : Measurable (fun p : (Fin n→X)×(X×X) => p.1))
      change Measurable (fun p : (Fin n→X)×(X×X) => p.1 k) at hK
      simpa only [literalOpenVertices,Fin.cons_succ,Fin.snoc_castSucc] using hK

omit [SigmaFinite (volume : Measure X)] in
private theorem literalOpenSample_measurable (κ : ℕ→BoundedPhysicalKernel w)
    (n : ℕ) (x y : X) : Measurable (fun z => literalOpenSample κ n z x y) := by
  unfold literalOpenSample
  apply Finset.measurable_prod
  intro i _
  have hl := literalOpenVertices_measurable (X:=X) n i.succ
  have hr := literalOpenVertices_measurable (X:=X) n i.castSucc
  have harg : Measurable (fun z : Fin n→X => (z,(x,y))) :=
    measurable_id.prodMk measurable_const
  have hcomp := ((κ i).jointly.comp (hl.prodMk hr)).comp harg
  change Measurable (fun z : Fin n→X => (κ i).value
    (literalOpenVertices z x y i.succ) (literalOpenVertices z x y i.castSucc)) at hcomp
  exact hcomp

omit [SigmaFinite (volume : Measure X)] in
private theorem literalOpenSample_zero (κ : ℕ→BoundedPhysicalKernel w)
    (z : Fin 0→X) (x y : X) : literalOpenSample κ 0 z x y=(κ 0).value x y := by
  simp [literalOpenSample,literalOpenVertices,Fin.snoc_zero]

omit [SigmaFinite (volume : Measure X)] in
include hw in
private theorem literalOpenSample_dom (κ : ℕ→BoundedPhysicalKernel w)
    (n : ℕ) (z : Fin n→X) (x y : X) :
    |literalOpenSample κ n z x y| ≤
      ((∏ i∈range (n+1),(κ i).bound)*w x*w y) * ∏ i,w (z i)^2 := by
  induction n generalizing x y with
  | zero =>
    simpa [literalOpenSample_zero] using (κ 0).dom x y
  | succ n hn =>
    have hh := hn (Fin.init z) (z (Fin.last n)) y
    conv_lhs =>
      rw [←Fin.snoc_init_self (q:=z),literalOpenSample_snoc,abs_mul]
    refine (mul_le_mul ((κ (n+1)).dom x (z (Fin.last n))) hh (abs_nonneg _)
      (mul_nonneg (mul_nonneg (κ (n+1)).nonneg (hw x)) (hw _))).trans_eq ?_
    rw [Finset.prod_range_succ (fun i => (κ i).bound) (n+1),Fin.prod_univ_castSucc]
    unfold Fin.init
    ring

include hw hm hL in
private theorem literalOpenSample_integrable (κ : ℕ→BoundedPhysicalKernel w)
    (n : ℕ) (x y : X) : Integrable (fun z => literalOpenSample κ n z x y) := by
  have hws := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hL
  have hP : Integrable (fun z : Fin n→X => ∏ i,w (z i)^2) :=
    Integrable.fintype_prod (μ:=fun _ : Fin n => (volume : Measure X)) (fun _ => hws)
  apply (hP.const_mul ((∏ i∈range (n+1),(κ i).bound)*w x*w y)).mono'
    (literalOpenSample_measurable κ n x y).aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    rw [Real.norm_eq_abs]
    exact literalOpenSample_dom hw κ n z x y)

/-- Exact spatial convolution equals the integral over its genuine
finite list of interior physical endpoint coordinates. -/
theorem physical_chain_eq_literal_interiors (κ : ℕ→BoundedPhysicalKernel w)
    (n : ℕ) (x y : X) :
    (chain hw hm hL κ n).value x y=∫ z : Fin n→X,literalOpenSample κ n z x y := by
  induction n generalizing x y with
  | zero =>
    have hV : (volume : Measure (Fin 0→X)).real Set.univ=1 := by
      rw [measureReal_def,volume_pi,Measure.pi_empty_univ,ENNReal.toReal_one]
    simp [chain,literalOpenSample_zero,hV]
  | succ n hn =>
    calc
      _ = ∫ mid,(κ (n+1)).value x mid*(∫ z : Fin n→X,literalOpenSample κ n z mid y) := by
        change (∫ mid,(κ (n+1)).value x mid*(chain hw hm hL κ n).value mid y)=_
        simp_rw [hn]
      _ = _ := by
        rw [physical_integral_fin_snoc _ (literalOpenSample_integrable hw hm hL κ (n+1) x y)]
        apply integral_congr_ae
        refine ae_of_all _ (fun mid => ?_)
        change ((κ (n+1)).value x mid*(∫ z : Fin n→X,literalOpenSample κ n z mid y))=
          ∫ z : Fin n→X,literalOpenSample κ (n+1) (Fin.snoc z mid) x y
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun z => (literalOpenSample_snoc κ n z x y mid).symm)

omit [MeasureSpace X] [SigmaFinite (volume : Measure X)] in
private theorem literalClosedVertices_prefix (z : Fin n→X) (y : X) (i : Fin (n+1)) :
    literalOpenVertices z y y i.castSucc=(@Fin.cons n (fun _ => X) y z) i := by
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · simp only [literalOpenVertices,Fin.castSucc_succ,Fin.cons_succ,Fin.snoc_castSucc]

omit [SigmaFinite (volume : Measure X)] in
private theorem literalOpenSample_closed (κ : ℕ→BoundedPhysicalKernel w)
    (n : ℕ) (z : Fin n→X) (y : X) :
    literalOpenSample κ n z y y =
      ∏ i : Fin (n+1),(κ i).value (((@Fin.cons n (fun _ => X) y z)) (finRotate (n+1) i)) (((@Fin.cons n (fun _ => X) y z)) i) := by
  unfold literalOpenSample
  apply Finset.prod_congr rfl
  intro i _
  rw [literalClosedVertices_prefix]
  congr 1
  by_cases hi : i=Fin.last n
  · subst i
    simp only [Fin.succ_last,finRotate_last,literalOpenVertices,Fin.cons_last,Fin.snoc_last,Fin.cons_zero]
  · have hj : (finRotate (n+1) i).castSucc=i.succ := by
      apply Fin.ext
      exact coe_finRotate_of_ne_last hi
    rw [←hj,literalClosedVertices_prefix]

theorem physical_chain_closed_literal_cycle (κ : ℕ→BoundedPhysicalKernel w)
    (n : ℕ) :
    (∫ x,(chain hw hm hL κ n).value x x) =
      ∫ z : Fin (n+1)→X,∏ i : Fin (n+1),(κ i).value (z (finRotate (n+1) i)) (z i) := by
  let F (z : Fin (n+1)→X) := ∏ i : Fin (n+1),(κ i).value (z (finRotate (n+1) i)) (z i)
  have hF : Measurable F := by
    unfold F
    apply Finset.measurable_prod
    intro i _
    have hi : Measurable (fun z : Fin (n+1)→X => (z (finRotate (n+1) i),z i)) :=
      (measurable_pi_apply (finRotate (n+1) i)).prodMk (measurable_pi_apply i)
    exact (κ i).jointly.comp hi
  have hws := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hL
  have hG : Integrable (fun z : Fin (n+1)→X => ∏ i,w (z i)^2) :=
    Integrable.fintype_prod (μ:=fun _ : Fin (n+1) => (volume : Measure X)) (fun _ => hws)
  have hI : Integrable F := by
    apply (hG.const_mul (∏ i : Fin (n+1),(κ i).bound)).mono' hF.aestronglyMeasurable
    refine ae_of_all _ (fun z => ?_)
    rw [Real.norm_eq_abs]
    unfold F
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ i : Fin (n+1),(κ i).bound*w (z (finRotate (n+1) i))*w (z i) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => (κ i).dom _ _)
      _ = _ := by
        simp_rw [Finset.prod_mul_distrib]
        have hp := Equiv.prod_comp (finRotate (n+1)) (fun i => w (z i))
        change (∏ i, w (z (finRotate (n+1) i)))=(∏ i,w (z i)) at hp
        rw [hp,Finset.prod_pow,pow_two]
        ring
  have hJ := physical_integral_fin_cons F hI
  rw [hJ]
  simp_rw [physical_chain_eq_literal_interiors hw hm hL κ n,literalOpenSample_closed]
  rfl

#print axioms physical_chain_eq_literal_interiors
#print axioms physical_chain_closed_literal_cycle
end SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel

-- SOURCE SEGMENT SKLiteralCalendarConcatenate


noncomputable section
open Set Filter Finset MeasureTheory

namespace SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel
variable {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
variable {w : X→ℝ} (hw : ∀x,0≤w x) (hm : Measurable w)
    (hL : MemLp w 2 (volume : Measure X))

private theorem physical_chain_prefix (κ kq : ℕ→BoundedPhysicalKernel w) (n k : ℕ) (hk : k≤n) :
    chain hw hm hL (twoSlabLengths κ kq n) k = chain hw hm hL κ k := by
  induction k with
  | zero => simp [chain,twoSlabLengths]
  | succ k ih =>
    have hkn : k≤n := by omega
    simp only [chain,twoSlabLengths,if_pos hk,ih hkn]

/-- Two closed spatial slabs combine into the literal concatenated
calendar, at every pair of outer positions. -/
theorem physical_chain_concatenate (κ kq : ℕ→BoundedPhysicalKernel w) (n m : ℕ) (x y : X) :
    (chain hw hm hL (twoSlabLengths κ kq n) (n+1+m)).value x y =
      (comp hw hm hL (chain hw hm hL kq m) (chain hw hm hL κ n)).value x y := by
  induction m generalizing x y with
  | zero =>
    have hn : ¬n+1≤n := by omega
    change (chain hw hm hL (twoSlabLengths κ kq n) (n+1)).value x y=_
    rw [chain,chain,twoSlabLengths,if_neg hn,Nat.sub_self,
      physical_chain_prefix hw hm hL κ kq n n le_rfl]
  | succ m hm' =>
    have hn : ¬n+1+m+1≤n := by omega
    have hsub : n+1+m+1-(n+1)=m+1 := by omega
    change (chain hw hm hL (twoSlabLengths κ kq n) (n+1+m+1)).value x y=_
    rw [chain,twoSlabLengths,if_neg hn,hsub]
    calc
      _ = (comp hw hm hL (kq (m+1)) (comp hw hm hL (chain hw hm hL kq m) (chain hw hm hL κ n))).value x y := by
        change (∫ z,(kq (m+1)).value x z*
          (chain hw hm hL (twoSlabLengths κ kq n) (n+1+m)).value z y)=_
        simp_rw [hm']
        rfl
      _ = _ := by rw [physical_comp_value_assoc hw hm hL,←chain]

/-- The actual two-slab closed kernel expression is exactly the
integral of the product on its complete, literal finite circle. -/
theorem physical_twoSlab_closed_literal_cycle (κ kq : ℕ→BoundedPhysicalKernel w) (n m : ℕ) :
    (∫ x,∫ y,(chain hw hm hL kq m).value y x*(chain hw hm hL κ n).value x y) =
      ∫ z : Fin (n+1+m+1)→X,∏ i : Fin (n+1+m+1),
        (twoSlabLengths κ kq n i).value (z (finRotate (n+1+m+1) i)) (z i) := by
  rw [physical_closed_pair_eq_composed_diagonal hw hm hL]
  simp_rw [←physical_chain_concatenate hw hm hL κ kq n m]
  exact physical_chain_closed_literal_cycle hw hm hL _ _

#print axioms physical_chain_concatenate
#print axioms physical_twoSlab_closed_literal_cycle
end SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel

-- SOURCE SEGMENT SKPhysicalCalendarModeFactor


noncomputable section
open Set Filter Finset MeasureTheory

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

/-- Exact scalar time-ordered spatial kernel across arbitrary known
piecewise constant forces, with the endpoint orientation of the original
physical Hilbert word. -/
def scalarDrivenCalendarWord (Ω : ℝ) (d f : ℕ→ℝ) :
    (n : ℕ)→ℝ→ℝ→ℝ
  | 0,x,y => drivenKernel Ω (d 0) (f 0) x y
  | n+1,x,y => ∫ z,drivenKernel Ω (d (n+1)) (f (n+1)) x z * scalarDrivenCalendarWord Ω d f n z y

/-- Exact Cartesian factorization of the actual spatial calendar word.
This is a factorization of the physical Gaussian modes only: the same
single spin path continues to drive each mode. -/
theorem actual_physical_calendar_modes {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (s : Bool) (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ)
    (ha : ∀j,0<a j) (n : ℕ)
    (hcut : ∀ j i,i≤n→a j≤diagRate (Ω j) (d i)/8)
    (x y : J→ℝ) :
    (physicalCalendarKernel hΩ g s d a ha n hcut).value x y =
      ∏ j,scalarDrivenCalendarWord (Ω j) (fun k => d k)
        (fun k => physicalSpinForce Ω g (spinAfter s k) j) n (x j) (y j) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n hn =>
    let P (z : J→ℝ) := (physicalCalendarKernel hΩ g s d a ha n
      (fun j i hi => hcut j i (hi.trans (Nat.le_succ n)))).value z y
    have hP (z : J→ℝ) : P z =
      ∏ j,scalarDrivenCalendarWord (Ω j) (fun k => d k)
        (fun k => physicalSpinForce Ω g (spinAfter s k) j) n (z j) (y j) :=
      hn _ z y
    change (∫ z,finiteDrivenKernel Ω (physicalSpinForce Ω g (spinAfter s (n+1))) (d (n+1)) x z * P z)=_
    simp_rw [hP,finiteDrivenKernel,←Finset.prod_mul_distrib]
    let R (j : J) (z : ℝ) :=
      drivenKernel (Ω j) (d (n+1)) (physicalSpinForce Ω g (spinAfter s (n+1)) j) (x j) z *
      scalarDrivenCalendarWord (Ω j) (fun k=>d k)
        (fun k => physicalSpinForce Ω g (spinAfter s k) j) n z (y j)
    change (∫ z : J→ℝ,∏ j,R j (z j))=∏ j,∫ z,R j z
    exact integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _ => ℝ) R

/-- The true two-slab Cartesian closed weight is a product of exact
one-mode closed weights, on one shared physical spin calendar. -/
theorem actual_physical_closed_slab_modes {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (s q : Bool) (d e : ℕ→{t : ℝ // 0<t})
    (a : J→ℝ) (ha : ∀j,0<a j) (n m : ℕ)
    (hd : ∀ j i,i≤n→a j≤diagRate (Ω j) (d i)/8)
    (he : ∀ j i,i≤m→a j≤diagRate (Ω j) (e i)/8) :
    (∫ x,∫ y,(physicalCalendarKernel hΩ g q e a ha m he).value y x *
      (physicalCalendarKernel hΩ g s d a ha n hd).value x y) =
      ∏ j, ∫ x,∫ y,
        scalarDrivenCalendarWord (Ω j) (fun k=>e k)
          (fun k => physicalSpinForce Ω g (spinAfter q k) j) m y x *
        scalarDrivenCalendarWord (Ω j) (fun k=>d k)
          (fun k => physicalSpinForce Ω g (spinAfter s k) j) n x y := by
  simp_rw [actual_physical_calendar_modes hΩ g q e a ha m he,
    actual_physical_calendar_modes hΩ g s d a ha n hd,←Finset.prod_mul_distrib]
  let A (j : J) (x y : ℝ) :=
    scalarDrivenCalendarWord (Ω j) (fun k=>e k)
      (fun k => physicalSpinForce Ω g (spinAfter q k) j) m y x *
    scalarDrivenCalendarWord (Ω j) (fun k=>d k)
      (fun k => physicalSpinForce Ω g (spinAfter s k) j) n x y
  change (∫ x : J→ℝ,∫ y : J→ℝ,∏ j,A j (x j) (y j)) =
    ∏ j,∫ x,∫ y,A j x y
  have hA (x : J→ℝ) : (∫ y : J→ℝ,∏ j,A j (x j) (y j))=∏ j,∫ y,A j (x j) y :=
    integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _ => ℝ)
      (fun j y => A j (x j) y)
  simp_rw [hA]
  exact integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _ => ℝ)
    (fun j x => ∫ y,A j x y)

#print axioms actual_physical_calendar_modes
#print axioms actual_physical_closed_slab_modes
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKScalarGaussianClosedRingMatch


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal

namespace SK.PhysicalRenewal.Mehl
open BoundedPhysicalKernel

def scalarCalendarWeight (a x : ℝ) := Real.exp (-a*x^2)

private theorem scalarCalendarWeight_nonneg (a x : ℝ) : 0≤scalarCalendarWeight a x :=
  (Real.exp_pos _).le

private theorem scalarCalendarWeight_meas (a : ℝ) : Measurable (scalarCalendarWeight a) := by
  unfold scalarCalendarWeight
  fun_prop

private theorem scalarCalendarWeight_memLp {a : ℝ} (ha : 0<a) :
    MemLp (scalarCalendarWeight a) 2 volume := by
  apply (memLp_two_iff_integrable_sq (scalarCalendarWeight_meas a).aestronglyMeasurable).mpr
  have h (x : ℝ) : scalarCalendarWeight a x^2=Real.exp (-(a+a)*x^2) := by
    unfold scalarCalendarWeight
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  exact integrable_exp_neg_mul_sq (add_pos ha ha)

private def scalarBoundedDrivenKernel {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f a : ℝ)
    (ha : a≤diagRate Ω t/8) : BoundedPhysicalKernel (scalarCalendarWeight a) where
  value := drivenKernel Ω t f
  jointly := by unfold drivenKernel kernel exponent; fun_prop
  bound := drivenCycleGaussianPrefactor Ω t f
  nonneg := drivenCycleGaussianPrefactor_nonneg f
  dom := by
    intro x y
    have hpos : 0≤drivenKernel Ω t f x y := by
      unfold drivenKernel
      exact mul_nonneg (Real.exp_pos _).le (kernel_pos hΩ ht _ _).le
    rw [abs_of_nonneg hpos]
    refine (driven_mehler_two_sided_weight hΩ ht f x y).trans ?_
    have hE (z : ℝ) : Real.exp (-(diagRate Ω t/8)*z^2)≤scalarCalendarWeight a z :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg z))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hE x) (drivenCycleGaussianPrefactor_nonneg f))
      (hE y) (Real.exp_pos _).le
      (mul_nonneg (drivenCycleGaussianPrefactor_nonneg f) (Real.exp_pos _).le)

private def zeroBoundedPhysical (w : ℝ→ℝ) : BoundedPhysicalKernel w where
  value := fun _ _ => 0
  jointly := measurable_const
  bound := 0
  nonneg := le_rfl
  dom := by simp

private def scalarCalendarBounded (Ω : ℝ) (hΩ : 0<Ω) (d : ℕ→{r : ℝ // 0<r})
    (f : ℕ→ℝ) (a : ℝ) (n : ℕ) (ha : ∀ i,i≤n→a≤diagRate Ω (d i)/8) :
    ℕ→BoundedPhysicalKernel (scalarCalendarWeight a) :=
  fun i => if hi : i≤n then scalarBoundedDrivenKernel hΩ (d i).property (f i) a (ha i hi)
    else zeroBoundedPhysical _

private theorem scalarCalendarBounded_value {Ω : ℝ} (hΩ : 0<Ω) (d : ℕ→{r : ℝ // 0<r})
    (f : ℕ→ℝ) (a : ℝ) (n : ℕ) (ha : ∀ i,i≤n→a≤diagRate Ω (d i)/8)
    (i : ℕ) (hi : i≤n) (x y : ℝ) :
    (scalarCalendarBounded Ω hΩ d f a n ha i).value x y=drivenKernel Ω (d i) (f i) x y := by
  simp only [scalarCalendarBounded,dif_pos hi,scalarBoundedDrivenKernel]

private theorem scalarCalendarBounded_chain {Ω : ℝ} (hΩ : 0<Ω) (d : ℕ→{r : ℝ // 0<r})
    (f : ℕ→ℝ) {a : ℝ} (ha0 : 0<a) (n : ℕ) (ha : ∀ i,i≤n→a≤diagRate Ω (d i)/8)
    (k : ℕ) (hk : k≤n) (x y : ℝ) :
    (chain (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha0)
      (scalarCalendarBounded Ω hΩ d f a n ha) k).value x y =
        scalarDrivenCalendarWord Ω (fun i=>d i) f k x y := by
  induction k generalizing x y with
  | zero => exact scalarCalendarBounded_value hΩ d f a n ha 0 (Nat.zero_le n) x y
  | succ k ih =>
    change (∫ z,(scalarCalendarBounded Ω hΩ d f a n ha (k+1)).value x z *
      (chain (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha0)
        (scalarCalendarBounded Ω hΩ d f a n ha) k).value z y)=_
    simp_rw [scalarCalendarBounded_value hΩ d f a n ha (k+1) hk,ih (by omega)]
    rfl

private theorem scalar_calendar_common_weight {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{r : ℝ // 0<r}) (n : ℕ) : ∃ a : ℝ,0<a ∧ ∀ k,k≤n→a≤diagRate Ω (d k)/8 := by
  obtain ⟨a,ha,hc⟩ := finite_calendar_common_weight (J:=Unit) (Ω:=fun _=>Ω) (fun _ => hΩ) d n
  exact ⟨a (),ha (),hc ()⟩

private theorem drivenKernel_symm_at {Ω t f : ℝ} (x y : ℝ) :
    drivenKernel Ω t f x y=drivenKernel Ω t f y x := by
  unfold drivenKernel
  rw [kernel_symm]

/-- Literal one-mode two-slab integral equals the actual cyclic product
of all its driven Mehler factors. No Markov or continuum normalization
has been substituted in the physical kernel definition. -/
theorem scalar_twoSlab_closed_ring {Ω : ℝ} (hΩ : 0<Ω)
    (d e : ℕ→{r : ℝ // 0<r}) (f g : ℕ→ℝ) (n m : ℕ) :
    (∫ x,∫ y,scalarDrivenCalendarWord Ω (fun i=>e i) g m y x*
      scalarDrivenCalendarWord Ω (fun i=>d i) f n x y) =
      ∫ x : Fin (n+1+m+1)→ℝ,∏ i : Fin (n+1+m+1),
        drivenKernel Ω (twoSlabLengths (fun k => (d k:ℝ)) (fun k => (e k:ℝ)) n i)
          (twoSlabLengths f g n i) (x i) (x (finRotate (n+1+m+1) i)) := by
  obtain ⟨ad,haD,hD⟩ := scalar_calendar_common_weight hΩ d n
  obtain ⟨ae,haE,hE⟩ := scalar_calendar_common_weight hΩ e m
  let a := min ad ae
  have ha : 0<a := lt_min haD haE
  have hd (i : ℕ) (hi : i≤n) : a≤diagRate Ω (d i)/8 := (min_le_left _ _).trans (hD i hi)
  have he (i : ℕ) (hi : i≤m) : a≤diagRate Ω (e i)/8 := (min_le_right _ _).trans (hE i hi)
  let K := scalarCalendarBounded Ω hΩ d f a n hd
  let L := scalarCalendarBounded Ω hΩ e g a m he
  have hcycle := physical_twoSlab_closed_literal_cycle (w:=scalarCalendarWeight a)
    (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha) K L n m
  have hK (x y : ℝ) :
      (chain (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha) K n).value x y =
        scalarDrivenCalendarWord Ω (fun i=>d i) f n x y :=
    scalarCalendarBounded_chain hΩ d f ha n hd n le_rfl x y
  have hL (x y : ℝ) :
      (chain (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha) L m).value x y =
        scalarDrivenCalendarWord Ω (fun i=>e i) g m x y :=
    scalarCalendarBounded_chain hΩ e g ha m he m le_rfl x y
  simp_rw [hK,hL] at hcycle
  rw [hcycle]
  apply integral_congr_ae
  refine ae_of_all _ fun x => Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i.val≤n
  · simp only [twoSlabLengths,if_pos hi,K,scalarCalendarBounded_value hΩ d f a n hd i hi]
    exact drivenKernel_symm_at _ _
  · have hki : i.val-(n+1)≤m := by have := i.isLt; omega
    simp only [twoSlabLengths,if_neg hi,L,scalarCalendarBounded_value hΩ e g a m he _ hki]
    exact drivenKernel_symm_at _ _

/-- Exact scalar unforced circle integral, independent of subdivisions
and retaining the true βΩ/2 normalization. -/
theorem scalar_unforced_calendar_ring {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{r : ℝ // 0<r}) (n : ℕ) :
    (∫ x : Fin (n+1)→ℝ,∏ i : Fin (n+1),kernel Ω (d i) (x i) (x (finRotate (n+1) i))) =
      (2*Real.sinh (Ω*orderedClockSum (fun j=>d j) n/2))⁻¹ := by
  obtain ⟨a,ha,hcut⟩ := scalar_calendar_common_weight hΩ d n
  let K := scalarCalendarBounded Ω hΩ d (fun _ => 0) a n hcut
  have hcircle := physical_chain_closed_literal_cycle (w:=scalarCalendarWeight a)
    (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha) K n
  have hK (x y : ℝ) :
      (chain (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha) K n).value x y =
        scalarDrivenCalendarWord Ω (fun i=>d i) (fun _ => 0) n x y :=
    scalarCalendarBounded_chain hΩ d (fun _ => 0) ha n hcut n le_rfl x y
  have h0 (t x y : ℝ) : drivenKernel Ω t 0 x y=kernel Ω t x y := by
    simp [drivenKernel,center]
  have hPi (x : Fin (n+1)→ℝ) :
      (∏ i : Fin (n+1),(K i.val).value (x (finRotate (n+1) i)) (x i)) =
        ∏ i : Fin (n+1),kernel Ω (d i) (x i) (x (finRotate (n+1) i)) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [show (K i.val).value (x (finRotate (n+1) i)) (x i)=
        drivenKernel Ω (d i) 0 (x (finRotate (n+1) i)) (x i)
      from scalarCalendarBounded_value hΩ d (fun _ => 0) a n hcut i (Nat.lt_succ_iff.mp i.isLt) _ _]
    rw [h0,kernel_symm]
  simp_rw [hK,hPi] at hcircle
  rw [←hcircle]
  have hpos (k : ℕ) : 0<orderedClockSum (fun j=>d j) k := by
    unfold orderedClockSum
    apply Finset.sum_pos (fun i _ => (d i).property)
    exact ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hWord (k : ℕ) (x y : ℝ) :
      scalarDrivenCalendarWord Ω (fun i=>d i) (fun _=>0) k x y =
        drivenKernel Ω (orderedClockSum (fun j=>d j) k) 0 x y := by
    induction k generalizing x y with
    | zero => simp [scalarDrivenCalendarWord,orderedClockSum]
    | succ k hk =>
      rw [scalarDrivenCalendarWord]
      simp_rw [hk]
      rw [drivenKernel_convolution hΩ (d (k+1)).property (hpos k)]
      congr 1
      unfold orderedClockSum
      rw [Finset.sum_range_succ (fun i => (d i:ℝ)) (k+1)]
      ring
  simp_rw [hWord]
  rw [driven_diag_trace hΩ (hpos n)]
  simp

/-- Exact scalar one-slab diagonal calendar product, preserving the same
finite circular sequence of forces and physical time gaps. -/
theorem scalar_oneSlab_closed_ring {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{r : ℝ // 0<r}) (f : ℕ→ℝ) (n : ℕ) :
    (∫ x,scalarDrivenCalendarWord Ω (fun i=>d i) f n x x) =
      ∫ x : Fin (n+1)→ℝ,∏ i : Fin (n+1),
        drivenKernel Ω (d i) (f i) (x i) (x (finRotate (n+1) i)) := by
  obtain ⟨a,ha,hcut⟩ := scalar_calendar_common_weight hΩ d n
  let K := scalarCalendarBounded Ω hΩ d f a n hcut
  have hcycle := physical_chain_closed_literal_cycle (w:=scalarCalendarWeight a)
    (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha) K n
  have hK (x y : ℝ) :
      (chain (scalarCalendarWeight_nonneg a) (scalarCalendarWeight_meas a) (scalarCalendarWeight_memLp ha) K n).value x y =
        scalarDrivenCalendarWord Ω (fun i=>d i) f n x y :=
    scalarCalendarBounded_chain hΩ d f ha n hcut n le_rfl x y
  simp_rw [hK] at hcycle
  rw [hcycle]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => Finset.prod_congr rfl (fun i _ => ?_))
  unfold K
  rw [scalarCalendarBounded_value hΩ d f a n hcut i (Nat.lt_succ_iff.mp i.isLt),drivenKernel_symm_at]

/-- The exact continuous source action of the actual measured scalar
circle is relative to the true unforced physical Gibbs oscillator. -/
theorem scalar_oneSlab_continuous_influence {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{r : ℝ // 0<r}) (f : ℕ→ℝ) (n : ℕ) :
    let dt (i : Fin (n+1)) := (d i:ℝ)
    let ft (i : Fin (n+1)) := f i
    Real.exp ((∑ i,∑ j,ft i*ft j*actualContinuousGreenBlock Ω dt i j)/2)*
      (2*Real.sinh (Ω*orderedClockSum (fun i=>d i) n/2))⁻¹ =
        ∫ x,scalarDrivenCalendarWord Ω (fun i=>d i) f n x x := by
  intro dt ft
  rw [scalar_oneSlab_closed_ring hΩ d f n]
  have H := actual_calendar_continuous_force_tilt hΩ dt ft (fun i => (d i).property) (fun _ => 1)
  simp only [one_mul] at H
  rw [scalar_unforced_calendar_ring hΩ d n] at H
  exact H.symm

/-- The same exact continuous source action for two measured slabs.
The joined clock is the true periodic elapsed time and the same
piecewise force, with no Markov reset at the measurement junction. -/
theorem scalar_twoSlab_continuous_influence {Ω : ℝ} (hΩ : 0<Ω)
    (d e : ℕ→{r : ℝ // 0<r}) (f g : ℕ→ℝ) (n m : ℕ) :
    let dt (i : Fin (n+1+m+1)) :=
      twoSlabLengths (fun j => (d j:ℝ)) (fun j => (e j:ℝ)) n i
    let ft (i : Fin (n+1+m+1)) := twoSlabLengths f g n i
    (∫ x,∫ y,scalarDrivenCalendarWord Ω (fun i=>e i) g m y x*
      scalarDrivenCalendarWord Ω (fun i=>d i) f n x y) =
      Real.exp ((∑ i,∑ j,ft i*ft j*actualContinuousGreenBlock Ω dt i j)/2)*
        (2*Real.sinh (Ω*(orderedClockSum (fun i=>d i) n+orderedClockSum (fun i=>e i) m)/2))⁻¹ := by
  intro dt ft
  rw [scalar_twoSlab_closed_ring hΩ d e f g n m]
  let d' := twoSlabLengths d e n
  have hd' : ∀ i : Fin (n+1+m+1),0<dt i := by
    intro i
    unfold dt twoSlabLengths
    split
    · exact (d i).property
    · exact (e (i.val-(n+1))).property
  have hE (i : ℕ) : (d' i:ℝ)=twoSlabLengths (fun j=>(d j:ℝ)) (fun j=>(e j:ℝ)) n i := by
    unfold d' twoSlabLengths
    split <;> rfl
  have H := actual_calendar_continuous_force_tilt hΩ dt ft hd' (fun _ => 1)
  simp only [one_mul] at H
  have hBase :
      (∫ x : Fin (n+1+m+1)→ℝ,∏ i : Fin (n+1+m+1),kernel Ω (dt i) (x i) (x (finRotate (n+1+m+1) i))) =
        (2*Real.sinh (Ω*(orderedClockSum (fun i=>d i) n+orderedClockSum (fun i=>e i) m)/2))⁻¹ := by
    unfold dt
    simp_rw [←hE]
    rw [scalar_unforced_calendar_ring hΩ d' (n+1+m)]
    simp_rw [hE,twoSlab_clockSum]
  rw [hBase] at H
  exact H

#print axioms scalar_twoSlab_closed_ring
#print axioms scalar_unforced_calendar_ring
#print axioms scalar_oneSlab_continuous_influence
#print axioms scalar_twoSlab_continuous_influence
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalFiniteModeCalendarInfluence

noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

/-- The unforced physical oscillator normalizing factor, before restoring
the matched normal-ordering energy scalar. -/
def freeSpatialOscillatorFactor (Ω : J→ℝ) (β : ℝ) : ℝ :=
  ∏ l,(2*Real.sinh (Ω l*β/2))⁻¹

theorem freeSpatialOscillatorFactor_pos {Ω : J→ℝ} (hΩ : ∀l,0<Ω l) {β : ℝ}
    (hβ : 0<β) : 0<freeSpatialOscillatorFactor Ω β := by
  exact Finset.prod_pos (fun l _ => inv_pos.mpr
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by have := hΩ l; positivity))))

/-- Exact summed physical action before rewriting each continuous
unit-mass Green contribution as the common winding bath. -/
def physicalModesCalendarAction {n : ℕ} (Ω g : J→ℝ)
    (d : Fin (n+1)→ℝ) (s : Fin (n+1)→Bool) : ℝ :=
  ∑ l,(∑ i,∑ j,physicalSpinForce Ω g (s i) l*physicalSpinForce Ω g (s j) l*
    actualContinuousGreenBlock (Ω l) d i j)/2

/-- All physical bath modes see exactly the same successive spin
values and durations in the unmarked trace. -/
theorem actual_physical_closed_calendar_influence {Ω : J→ℝ} (hΩ : ∀ l,0<Ω l)
    (g : J→ℝ) (s : Bool) (d : ℕ→{r : ℝ // 0<r}) (a : J→ℝ) (ha : ∀ l,0<a l)
    (n : ℕ) (hd : ∀ l i,i≤n→a l≤diagRate (Ω l) (d i)/8) :
    (∫ x,(physicalCalendarKernel hΩ g s d a ha n hd).value x x) =
      Real.exp (physicalModesCalendarAction Ω g (fun i : Fin (n+1) => (d i:ℝ)) (fun i => spinAfter s i))*
        freeSpatialOscillatorFactor Ω (orderedClockSum (fun i => d i) n) := by
  let F (l : J) (x : ℝ) :=
    scalarDrivenCalendarWord (Ω l) (fun i=>d i)
      (fun i=>physicalSpinForce Ω g (spinAfter s i) l) n x x
  simp_rw [actual_physical_calendar_modes hΩ g s d a ha n hd]
  change (∫ x : J→ℝ,∏ l,F l (x l))=_
  rw [integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _ => ℝ) F]
  unfold F
  have h (l : J) := scalar_oneSlab_continuous_influence (hΩ l) d
    (fun i => physicalSpinForce Ω g (spinAfter s i) l) n
  simp_rw [← h]
  rw [Finset.prod_mul_distrib,←Real.exp_sum]
  rfl

/-- The two measured slabs use the same continuous accumulated bath
action on the concatenated physical clock. No reset is inserted at the
junction, and the independent oscillator factor still uses the full
total time. -/
theorem actual_physical_twoSlab_calendar_influence {Ω : J→ℝ} (hΩ : ∀ l,0<Ω l)
    (g : J→ℝ) (s q : Bool) (d e : ℕ→{r : ℝ // 0<r}) (a : J→ℝ)
    (ha : ∀ l,0<a l) (n m : ℕ)
    (hd : ∀ l i,i≤n→a l≤diagRate (Ω l) (d i)/8)
    (he : ∀ l i,i≤m→a l≤diagRate (Ω l) (e i)/8) :
    let dt (i : Fin (n+1+m+1)) := twoSlabLengths (fun k=>(d k:ℝ)) (fun k=>(e k:ℝ)) n i
    let st (i : Fin (n+1+m+1)) := twoSlabLengths (spinAfter s) (spinAfter q) n i
    (∫ x,∫ y,(physicalCalendarKernel hΩ g q e a ha m he).value y x*
      (physicalCalendarKernel hΩ g s d a ha n hd).value x y) =
      Real.exp (physicalModesCalendarAction Ω g dt st)*
        freeSpatialOscillatorFactor Ω (orderedClockSum (fun i=>d i) n+orderedClockSum (fun i=>e i) m) := by
  intro dt st
  rw [actual_physical_closed_slab_modes hΩ g s q d e a ha n m hd he]
  have h (l : J) := scalar_twoSlab_continuous_influence (hΩ l) d e
    (fun i => physicalSpinForce Ω g (spinAfter s i) l)
    (fun i => physicalSpinForce Ω g (spinAfter q i) l) n m
  simp_rw [h]
  have hforce (l : J) (i : Fin (n+1+m+1)) :
      twoSlabLengths (fun k => physicalSpinForce Ω g (spinAfter s k) l)
        (fun k => physicalSpinForce Ω g (spinAfter q k) l) n i=physicalSpinForce Ω g (st i) l := by
    unfold st twoSlabLengths
    split <;> rfl
  simp_rw [hforce,Finset.prod_mul_distrib,←Real.exp_sum]
  rfl

#print axioms actual_physical_closed_calendar_influence
#print axioms actual_physical_twoSlab_calendar_influence

end SK.PhysicalRenewal.Mehl
