module
public import CompactBooleanFactorDivision
public import PrintedProductSwitches
import all PrintedProductSwitches
public import PrimeCompactProductPermutation
import all PrimeCompactProductPermutation
public import PrintedExtremeProducts
import all PrintedExtremeProducts

public section
namespace InvariantsUniversality.MeasureGeometry.GeometricDivision
open Set Function
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.ExtremeProducts
open InvariantsUniversality.MeasureGeometry.ProductSwitches
open scoped Classical

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
  {K : Set V} {hK : Convex ℝ K} [CompactSpace K] {o : K}

abbrev L := AffineLProj (OscAffine hK o)

def factorIncl (P : L (hK := hK) (o := o)) (v : projectionFactor P) : K := ⟨v.val,by
  obtain ⟨x,hx⟩ := v.property
  exact hx ▸ (projectionFactorRaw P x).property⟩

def factorTake (P : L (hK := hK) (o := o)) (x : K) : projectionFactor P :=
  partitionCoordinates (fun _ : Unit => P) x ()

theorem factorIncl_raw (P : L (hK := hK) (o := o)) (x : K) :
    factorIncl P (factorTake P x)=projectionFactorRaw P x := by
  apply Subtype.ext
  rfl

theorem factorIncl_continuous (P : L (hK := hK) (o := o)) : Continuous (factorIncl P) :=
  continuous_subtype_val.subtype_mk _

theorem factorRaw_nested {P S : L (hK := hK) (o := o)} (h : P≤S) (x : K) :
    projectionFactorRaw P (projectionFactorRaw S x)=projectionFactorRaw P x := by
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  repeat rw [projectionFactorRaw_read]
  have hc : Lapply S (Lapply P f)=Lapply P (Lapply S f) :=
    DFunLike.congr_fun (S.property.commute P.property).eq f
  rw [hc,(Lapply_le_iff P S).1 h]

theorem factorRaw_fixed (S : L (hK := hK) (o := o)) (x : projectionFactor S) :
    projectionFactorRaw S (factorIncl S x)=factorIncl S x := by
  obtain ⟨y,hy⟩ := x.property
  have h : factorIncl S x=projectionFactorRaw S y := Subtype.ext hy.symm
  rw [h,factorRaw_nested le_rfl]

theorem factorRaw_compl (S : L (hK := hK) (o := o)) (x : projectionFactor S) :
    projectionFactorRaw Sᶜ (factorIncl S x)=projectionFactorRaw Sᶜ o := by
  obtain ⟨y,hy⟩ := x.property
  have h : factorIncl S x=projectionFactorRaw S y := Subtype.ext hy.symm
  rw [h,projectionFactorRaw]
  exact projectionFactorRaw_unchanged S Sᶜ (projection_meet_zero_mul inf_compl_eq_bot) y o

section PartialPartition
variable {ι : Type*}

def partialPartitionHomeo (P : ι→L (hK := hK) (o := o)) (S : L (hK := hK) (o := o))
    (hP : ∀ i j,i≠j → P i⊓P j=⊥) (hS : (⨆ i,P i)=S) :
    projectionFactor S ≃ₜ (∀ i,projectionFactor (P i)) := by
  let F := partitionCoordinates P ∘ factorIncl S
  have hc : Continuous F := (partitionCoordinates_continuous P).comp (factorIncl_continuous S)
  have hp (i : ι) : P i≤S := (le_iSup P i).trans hS.le
  have hs : Surjective F := by
    intro x
    obtain ⟨w,hw⟩ := partitionCoordinates_surj P hP x
    refine ⟨factorTake S w,?_⟩
    change partitionCoordinates P (projectionFactorRaw S w)=x
    rw [←hw]
    funext i
    exact Subtype.ext (congrArg (fun z : K => z.val) (factorRaw_nested (hp i) w))
  let P' (i : Option ι) := i.elim Sᶜ P
  have hj : IsLUB (range P') (⊤ : L (hK := hK) (o := o)) := by
    refine ⟨fun _ _ => le_top,fun y hy => ?_⟩
    have hy₀ : Sᶜ≤y := hy ⟨none,rfl⟩
    have hy₁ : S≤y := hS ▸ iSup_le (fun i => hy ⟨some i,rfl⟩)
    rw [←sup_compl_eq_top (x := S)]
    exact sup_le hy₁ hy₀
  have hi : Injective F := by
    intro x y h
    have hh : partitionCoordinates P' (factorIncl S x)=partitionCoordinates P' (factorIncl S y) := by
      funext i
      cases i with
      | none =>
        apply Subtype.ext
        change (projectionFactorRaw Sᶜ (factorIncl S x)).val= (projectionFactorRaw Sᶜ (factorIncl S y)).val
        rw [factorRaw_compl,factorRaw_compl]
      | some i => exact congrFun h i
    exact Subtype.ext (congrArg (fun z : K => z.val) (partitionCoordinates_inj P' hj hh))
  let e := Equiv.ofBijective F ⟨hi,hs⟩
  letI : CompactSpace ↥(projectionFactor S) := isCompact_iff_compactSpace.mp (projectionFactor_compact S)
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hc

theorem partialPartitionHomeo_affine (P : ι→L (hK := hK) (o := o)) (S : L (hK := hK) (o := o))
    (hP : ∀ i j,i≠j → P i⊓P j=⊥) (hS : (⨆ i,P i)=S) :
    IsAffineProductOn (projectionFactor_convex S) (partialPartitionHomeo P S hP hS).toEquiv := by
  intro x y a b ha hb hab i
  change (projectionFactorRaw (P i) (convexMiddle hK (factorIncl S x) (factorIncl S y) a b ha hb hab)).val=_
  rw [projectionFactorRaw_affine]
  rfl
end PartialPartition
section AffineEquiv
variable {W U : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  {A : Set V} {B : Set W} {C : Set U}

def AffineHomeoOn (hA : Convex ℝ A) (hB : Convex ℝ B) (e : A≃ₜB) : Prop :=
  ∀ (x y : A) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
    e (convexMiddle hA x y a b ha hb hab)=convexMiddle hB (e x) (e y) a b ha hb hab

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] in
theorem AffineHomeoOn.symm {hA : Convex ℝ A} {hB : Convex ℝ B} {e : A≃ₜB}
    (h : AffineHomeoOn hA hB e) : AffineHomeoOn hB hA e.symm := by
  intro x y a b ha hb hab
  apply e.injective
  rw [Homeomorph.apply_symm_apply,h,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] in
theorem AffineHomeoOn.trans {hA : Convex ℝ A} {hB : Convex ℝ B} {hC : Convex ℝ C}
    {e : A≃ₜB} {f : B≃ₜC} (he : AffineHomeoOn hA hB e) (hf : AffineHomeoOn hB hC f) :
    AffineHomeoOn hA hC (e.trans f) := by
  intro x y a b ha hb hab
  change f (e (convexMiddle hA x y a b ha hb hab))=_
  rw [he,hf]
  rfl

def AffineHomeomorphic (hA : Convex ℝ A) (hB : Convex ℝ B) : Prop :=
  ∃ e : A≃ₜB,AffineHomeoOn hA hB e

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] in
theorem AffineHomeomorphic.refl (hA : Convex ℝ A) : AffineHomeomorphic hA hA :=
  ⟨Homeomorph.refl A,fun _ _ _ _ _ _ _ => rfl⟩

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] in
theorem AffineHomeomorphic.symm {hA : Convex ℝ A} {hB : Convex ℝ B}
    (h : AffineHomeomorphic hA hB) : AffineHomeomorphic hB hA :=
  ⟨h.choose.symm,h.choose_spec.symm⟩

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] in
theorem AffineHomeomorphic.trans {hA : Convex ℝ A} {hB : Convex ℝ B} {hC : Convex ℝ C}
    (h : AffineHomeomorphic hA hB) (g : AffineHomeomorphic hB hC) : AffineHomeomorphic hA hC :=
  ⟨h.choose.trans g.choose,h.choose_spec.trans g.choose_spec⟩
end AffineEquiv

def geometricSame (P Q : L (hK := hK) (o := o)) : Prop :=
  AffineHomeomorphic (projectionFactor_convex P) (projectionFactor_convex Q)

theorem geometricSame_equiv : Equivalence (geometricSame (hK := hK) (o := o)) :=
  ⟨fun _ => AffineHomeomorphic.refl _,AffineHomeomorphic.symm,AffineHomeomorphic.trans⟩

set_option maxHeartbeats 1000000 in
theorem geometricSame_paste {ι : Type*} (P Q : ι→L (hK := hK) (o := o))
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (hQ : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (h : ∀ i,geometricSame (P i) (Q i)) : geometricSame (⨆ i,P i) (⨆ i,Q i) := by
  choose f hf using h
  let A := partialPartitionHomeo P (⨆ i,P i) (fun _ _ hij => le_antisymm (disjoint_iff_inf_le.1 (hP hij)) bot_le) rfl
  let B := partialPartitionHomeo Q (⨆ i,Q i) (fun _ _ hij => le_antisymm (disjoint_iff_inf_le.1 (hQ hij)) bot_le) rfl
  let C := Homeomorph.piCongrRight f
  let E := A.trans (C.trans B.symm)
  have ha := partialPartitionHomeo_affine P (⨆ i,P i)
    (fun _ _ hij => le_antisymm (disjoint_iff_inf_le.1 (hP hij)) bot_le) rfl
  have hb := partialPartitionHomeo_affine Q (⨆ i,Q i)
    (fun _ _ hij => le_antisymm (disjoint_iff_inf_le.1 (hQ hij)) bot_le) rfl
  refine ⟨E,?_⟩
  intro x y a b ha0 hb0 hab
  apply B.injective
  funext i
  apply Subtype.ext
  have hh (z) : B (E z) i=f i (A z i) := by
    change B (B.symm (C (A z))) i=_
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [hh,show (B (convexMiddle (projectionFactor_convex (⨆ i,Q i)) (E x) (E y) a b ha0 hb0 hab) i).val=
      a • (B (E x) i).val+b • (B (E y) i).val from hb (E x) (E y) a b ha0 hb0 hab i,hh,hh]
  have ha' : A (convexMiddle (projectionFactor_convex (⨆ i,P i)) x y a b ha0 hb0 hab) i=
      convexMiddle (projectionFactor_convex (P i)) (A x i) (A y i) a b ha0 hb0 hab := by
    apply Subtype.ext
    exact ha x y a b ha0 hb0 hab i
  rw [ha',hf]
  rfl

section LocalSwitch
variable (S : L (hK := hK) (o := o))

abbrev parentSwitch := lProjectionToSwitch S
abbrev factorConv := projectionFactor_convex S
abbrev factorOrigin := factorTake S o

theorem factorTake_continuous : Continuous (factorTake S) :=
  (continuous_subtype_val.comp (projectionFactorRaw_continuous S)).subtype_mk _

theorem factorIncl_affine (x y : projectionFactor S) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    factorIncl S (convexMiddle (factorConv S) x y a b ha hb hab)=
    convexMiddle hK (factorIncl S x) (factorIncl S y) a b ha hb hab := by
  apply Subtype.ext
  rfl

theorem factorTake_affine (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    factorTake S (convexMiddle hK x y a b ha hb hab)=
    convexMiddle (factorConv S) (factorTake S x) (factorTake S y) a b ha hb hab := by
  apply Subtype.ext
  change (projectionFactorRaw S (convexMiddle hK x y a b ha hb hab)).val=_
  rw [projectionFactorRaw_affine]
  rfl

theorem factorTake_fixed (x : projectionFactor S) : factorTake S (factorIncl S x)=x := by
  apply Subtype.ext
  exact congrArg (fun x : K => x.val) (factorRaw_fixed S x)

theorem factorIncl_injective : Injective (factorIncl S) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : K => x.val) h)

theorem factorTake_parent (x y : K) : factorTake S ((parentSwitch S).swap (x,y))=factorTake S x := by
  apply Subtype.ext
  exact congrArg (fun x : K => x.val) (projectionFactorRaw_carries S x y)

theorem parent_ignores_incl_take (x y : K) :
    (parentSwitch S).swap (factorIncl S (factorTake S x),y)=(parentSwitch S).swap (x,y) := by
  rw [factorIncl_raw]
  have h := (parentSwitch S).rectangle x o y y
  rw [(parentSwitch S).diagonal] at h
  exact h

theorem projectionRaw_commutes_switch (t : L (hK := hK) (o := o)) (x y : K) :
    projectionFactorRaw S ((lProjectionToSwitch t).swap (x,y))=
      (lProjectionToSwitch t).swap (projectionFactorRaw S x,projectionFactorRaw S y) := by
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  change f.eval (projectionFactorRaw S (projectionSwap t (x,y)))=
    f.eval (projectionSwap t (projectionFactorRaw S x,projectionFactorRaw S y))
  rw [projectionFactorRaw_read,projectionSwap_read,projectionSwap_read,
    projectionFactorRaw_read,projectionFactorRaw_read]
  have hc : Lapply t (Lapply S f)=Lapply S (Lapply t f) :=
    DFunLike.congr_fun (t.property.commute S.property).eq f
  rw [hc]
  have e : Lapply S (f-Lapply t f)=Lapply S f-Lapply S (Lapply t f) := map_sub S.val _ _
  rw [e]

def restrictSwapAux (t : L (hK := hK) (o := o)) (x y : projectionFactor S) : projectionFactor S :=
  factorTake S ((lProjectionToSwitch t).swap (factorIncl S x,factorIncl S y))

theorem restrictSwapAux_read (t : L (hK := hK) (o := o)) (x y : projectionFactor S) :
    factorIncl S (restrictSwapAux S t x y)=(lProjectionToSwitch t).swap (factorIncl S x,factorIncl S y) := by
  rw [restrictSwapAux,factorIncl_raw,projectionRaw_commutes_switch,factorRaw_fixed,factorRaw_fixed]

def restrictSwitch (t : L (hK := hK) (o := o)) : BinarySwitch (factorConv S) where
  swap z := restrictSwapAux S t z.1 z.2
  continuous := (factorTake_continuous S).comp ((lProjectionToSwitch t).continuous.comp
    (((factorIncl_continuous S).comp continuous_fst).prodMk
      ((factorIncl_continuous S).comp continuous_snd)))
  joint_affine := by
    intro x y a b ha hb hab
    apply factorIncl_injective S
    change factorIncl S (restrictSwapAux S t
      (convexMiddle (factorConv S) x.1 y.1 a b ha hb hab)
      (convexMiddle (factorConv S) x.2 y.2 a b ha hb hab))=_
    rw [factorIncl_affine,restrictSwapAux_read,factorIncl_affine,factorIncl_affine,
      restrictSwapAux_read,restrictSwapAux_read]
    exact (lProjectionToSwitch t).joint_affine (factorIncl S x.1,factorIncl S x.2)
      (factorIncl S y.1,factorIncl S y.2) a b ha hb hab
  diagonal := by
    intro x
    apply factorIncl_injective S
    rw [restrictSwapAux_read,(lProjectionToSwitch t).diagonal]
  rectangle := by
    intro x y z w
    apply factorIncl_injective S
    simp only [restrictSwapAux_read,(lProjectionToSwitch t).rectangle]

def extendSwitch (v : BinarySwitch (factorConv S)) : BinarySwitch hK where
  swap z := (parentSwitch S).swap (factorIncl S (v.swap (factorTake S z.1,factorTake S z.2)),z.2)
  continuous := (parentSwitch S).continuous.comp
    (((factorIncl_continuous S).comp (v.continuous.comp
      (((factorTake_continuous S).comp continuous_fst).prodMk
       ((factorTake_continuous S).comp continuous_snd)))).prodMk continuous_snd)
  joint_affine := by
    intro x y a b ha hb hab
    simp only [factorTake_affine]
    let xx := (factorTake S x.1,factorTake S x.2)
    let yy := (factorTake S y.1,factorTake S y.2)
    have hv := v.joint_affine xx yy a b ha hb hab
    rw [hv,factorIncl_affine]
    exact (parentSwitch S).joint_affine (factorIncl S (v.swap xx),x.2)
      (factorIncl S (v.swap yy),y.2) a b ha hb hab
  diagonal := by
    intro x
    rw [v.diagonal,parent_ignores_incl_take,(parentSwitch S).diagonal]
  rectangle := by
    intro x y z w
    simp only [factorTake_parent,factorTake_fixed,v.rectangle]
    let a₁ := factorIncl S (v.swap (factorTake S x,factorTake S w))
    let a₂ := factorIncl S (v.swap (factorTake S z,factorTake S w))
    simpa only [(parentSwitch S).diagonal] using (parentSwitch S).rectangle a₁ a₁ a₂ w

theorem extendSwitch_read (v : BinarySwitch (factorConv S)) (x y : K) :
    factorTake S ((extendSwitch S v).swap (x,y))=v.swap (factorTake S x,factorTake S y) := by
  simp only [extendSwitch,factorTake_parent,factorTake_fixed]

theorem extendSwitch_le (v : BinarySwitch (factorConv S)) :
    let _ := switchCompleteBoolean hK o
    extendSwitch S v≤parentSwitch S := by
  let _ := switchCompleteBoolean hK o
  apply (switch_order_geometry hK o _ _).2
  intro x y
  simp only [extendSwitch,factorTake_parent]

theorem lProjectionToSwitch_order (P Q : L (hK := hK) (o := o)) :
    let _ := switchCompleteBoolean hK o
    lProjectionToSwitch P≤lProjectionToSwitch Q ↔ P≤Q := by
  let _ := switchCompleteBoolean hK o
  let eq := switchProjectionOrderIso hK o
  exact eq.symm.le_iff_le

theorem restrict_extend_inverse (v : BinarySwitch (factorConv S)) :
    restrictSwitch S ((extendSwitch S v).toLprojection o)=v := by
  apply BinarySwitch.ext
  funext z
  change restrictSwapAux S ((extendSwitch S v).toLprojection o) z.1 z.2=v.swap z
  simp only [restrictSwapAux,BinarySwitch.left_inverse,extendSwitch_read,factorTake_fixed]
  
theorem extend_restrict_inverse {t : L (hK := hK) (o := o)} (ht : t≤S) :
    extendSwitch S (restrictSwitch S t)=lProjectionToSwitch t := by
  let _ := switchCompleteBoolean hK o
  apply BinarySwitch.ext
  funext z
  change (parentSwitch S).swap (factorIncl S (restrictSwapAux S t (factorTake S z.1) (factorTake S z.2)),z.2)=
    (lProjectionToSwitch t).swap z
  rw [restrictSwapAux_read,factorIncl_raw,factorIncl_raw,←projectionRaw_commutes_switch]
  change (parentSwitch S).swap (factorIncl S (factorTake S ((lProjectionToSwitch t).swap z)),z.2)=_
  rw [parent_ignores_incl_take]
  have h : (parentSwitch S)⊓(lProjectionToSwitch t)=lProjectionToSwitch t :=
    inf_eq_right.mpr ((lProjectionToSwitch_order t S).2 ht)
  rw [← switch_meet_geometry,h]

theorem factorCompact : CompactSpace ↥(projectionFactor S) :=
  isCompact_iff_compactSpace.mp (projectionFactor_compact S)

@[instance_reducible] def factorSwitchOrder : CompleteBooleanAlgebra (BinarySwitch (factorConv S)) := by
  letI := factorCompact S
  exact switchCompleteBoolean _ (factorOrigin S)

def extendToInterval (v : BinarySwitch (factorConv S)) : Iic S :=
  ⟨(extendSwitch S v).toLprojection o,by
    let _ := switchCompleteBoolean hK o
    have h := (switchProjectionOrderIso hK o).monotone (extendSwitch_le S v)
    change (extendSwitch S v).toLprojection o ≤ (lProjectionToSwitch S).toLprojection o at h
    rwa [lProjectionToSwitch_right_inverse] at h⟩

def extendSwitchIso :
    letI := factorSwitchOrder S
    BinarySwitch (factorConv S) ≃o Iic S := by
  letI := factorCompact S
  letI := factorSwitchOrder S
  letI := switchCompleteBoolean hK o
  refine {
    toFun := extendToInterval S
    invFun := fun t => restrictSwitch S t.val
    left_inv := restrict_extend_inverse S
    right_inv := ?_
    map_rel_iff' := ?_ }
  · intro t
    apply Subtype.ext
    change (extendSwitch S (restrictSwitch S t.val)).toLprojection o=t.val
    rw [extend_restrict_inverse S t.property,lProjectionToSwitch_right_inverse]
  · intro v w
    change (extendSwitch S v).toLprojection o≤(extendSwitch S w).toLprojection o ↔ v≤w
    change switchProjectionOrderIso hK o (extendSwitch S v)≤
      switchProjectionOrderIso hK o (extendSwitch S w) ↔ v≤w
    rw [OrderIso.le_iff_le]
    have hw₁ : extendSwitch S v≤extendSwitch S w ↔ ∀ x y,
        (extendSwitch S v).swap ((extendSwitch S w).swap (x,y),y)=(extendSwitch S v).swap (x,y) :=
      switch_order_geometry hK o (extendSwitch S v) (extendSwitch S w)
    have hw₂ : v≤w ↔ ∀ x y,v.swap (w.swap (x,y),y)=v.swap (x,y) :=
      switch_order_geometry (factorConv S) (factorOrigin S) v w
    rw [hw₁,hw₂]
    constructor
    · intro hw x y
      have h := congrArg (factorTake S) (hw (factorIncl S x) (factorIncl S y))
      simpa only [extendSwitch_read,factorTake_fixed] using h
    · intro hw x y
      change (parentSwitch S).swap (factorIncl S
        (v.swap (factorTake S ((extendSwitch S w).swap (x,y)),factorTake S y)),y)=
        (parentSwitch S).swap (factorIncl S (v.swap (factorTake S x,factorTake S y)),y)
      rw [extendSwitch_read,hw]

theorem factorIncl_origin : factorIncl S (factorOrigin S)=o := by
  rw [factorIncl_raw]
  exact (parentSwitch S).diagonal o

theorem restrictFactorRaw_eq (t : L (hK := hK) (o := o)) (x : projectionFactor S) :
    letI := factorCompact S
    (projectionFactorRaw ((restrictSwitch S t).toLprojection (factorOrigin S)) x).val=
      (projectionFactorRaw t (factorIncl S x)).val := by
  letI := factorCompact S
  have he := congrArg (fun a : BinarySwitch (factorConv S) => a.swap (x,factorOrigin S))
    ((restrictSwitch S t).left_inverse (o := factorOrigin S))
  change projectionFactorRaw ((restrictSwitch S t).toLprojection (factorOrigin S)) x =
    restrictSwapAux S t x (factorOrigin S) at he
  rw [he]
  have h := restrictSwapAux_read S t x (factorOrigin S)
  rw [factorIncl_origin] at h
  exact congrArg (fun x : K => x.val) h

theorem restrictFactor_set {t : L (hK := hK) (o := o)} (ht : t≤S) :
    letI := factorCompact S
    projectionFactor ((restrictSwitch S t).toLprojection (factorOrigin S))=projectionFactor t := by
  letI := factorCompact S
  ext v
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨factorIncl S x,(restrictFactorRaw_eq S t x).symm.trans hx⟩
  · rintro ⟨x,hx⟩
    refine ⟨factorTake S x,?_⟩
    change (projectionFactorRaw ((restrictSwitch S t).toLprojection (factorOrigin S)) (factorTake S x)).val=v
    rw [restrictFactorRaw_eq,factorIncl_raw,factorRaw_nested ht]
    exact hx

end LocalSwitch
section Conjugate
variable {A B : Set V} {hA : Convex ℝ A} {hB : Convex ℝ B}

def conjugateSwitch (e : A≃ₜB) (he : AffineHomeoOn hA hB e) (s : BinarySwitch hA) :
    BinarySwitch hB where
  swap z := e (s.swap (e.symm z.1,e.symm z.2))
  continuous := e.continuous.comp (s.continuous.comp
    ((e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd)))
  joint_affine := by
    intro x y a b ha hb hab
    change e (s.swap (e.symm (convexMiddle hB x.1 y.1 a b ha hb hab),
      e.symm (convexMiddle hB x.2 y.2 a b ha hb hab)))=_
    rw [he.symm,he.symm,s.joint_affine (e.symm x.1,e.symm x.2) (e.symm y.1,e.symm y.2),he]
  diagonal := by
    intro x
    rw [s.diagonal,Homeomorph.apply_symm_apply]
  rectangle := by
    intro x y z w
    simp only [Homeomorph.symm_apply_apply,s.rectangle]

variable [CompactSpace A] [CompactSpace B] (c : A) (d : B)

set_option maxHeartbeats 1000000 in
def switchConjugacy (e : A≃ₜB) (he : AffineHomeoOn hA hB e) :
    letI := switchCompleteBoolean hA c
    letI := switchCompleteBoolean hB d
    BinarySwitch hA ≃o BinarySwitch hB := by
  letI := switchCompleteBoolean hA c
  letI := switchCompleteBoolean hB d
  refine {
    toFun := conjugateSwitch e he
    invFun := conjugateSwitch e.symm he.symm
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }
  · intro s
    apply BinarySwitch.ext
    funext z
    change e.symm (e (s.swap (e.symm (e z.1),e.symm (e z.2))))=_
    simp only [Homeomorph.symm_apply_apply]
  · intro s
    apply BinarySwitch.ext
    funext z
    change e (e.symm (s.swap (e (e.symm z.1),e (e.symm z.2))))=_
    simp only [Homeomorph.apply_symm_apply]
  · intro s t
    change conjugateSwitch e he s≤conjugateSwitch e he t ↔ s≤t
    have h₁ : conjugateSwitch e he s≤conjugateSwitch e he t ↔ ∀ x y,
        (conjugateSwitch e he s).swap ((conjugateSwitch e he t).swap (x,y),y)=(conjugateSwitch e he s).swap (x,y) :=
      switch_order_geometry hB d (conjugateSwitch e he s) (conjugateSwitch e he t)
    have h₂ : s≤t ↔ ∀ x y,s.swap (t.swap (x,y),y)=s.swap (x,y) := switch_order_geometry hA c s t
    rw [h₁,h₂]
    constructor
    · intro h x y
      have h' := e.injective (h (e x) (e y))
      simpa only [conjugateSwitch,Homeomorph.symm_apply_apply] using h'
    · intro h x y
      change e (s.swap (e.symm (e (t.swap (e.symm x,e.symm y))),e.symm y))=
        e (s.swap (e.symm x,e.symm y))
      rw [Homeomorph.symm_apply_apply,h]

def projectionConjugacy (e : A≃ₜB) (he : AffineHomeoOn hA hB e) :
    L (hK := hA) (o := c) ≃o L (hK := hB) (o := d) := by
  letI := switchCompleteBoolean hA c
  letI := switchCompleteBoolean hB d
  exact (switchProjectionOrderIso hA c).symm.trans
    ((switchConjugacy c d e he).trans (switchProjectionOrderIso hB d))

theorem switch_first_fibre (s : BinarySwitch hA) (x y c d : A) :
    s.swap (x,c)=s.swap (y,c) ↔ s.swap (x,d)=s.swap (y,d) := by
  constructor <;> intro h
  · have h' := congrArg (fun z => s.swap (z,s.swap (d,d))) h
    rwa [s.rectangle,s.rectangle] at h'
  · have h' := congrArg (fun z => s.swap (z,s.swap (c,c))) h
    rwa [s.rectangle,s.rectangle] at h'

theorem conjugateRaw_read (e : A≃ₜB) (he : AffineHomeoOn hA hB e) (P : L (hK := hA) (o := c)) (x : A) :
    projectionFactorRaw (projectionConjugacy c d e he P) (e x)=
      e ((lProjectionToSwitch P).swap (x,e.symm d)) := by
  let t := conjugateSwitch e he (lProjectionToSwitch P)
  have u : projectionConjugacy c d e he P=t.toLprojection d := rfl
  rw [u]
  have hv := congrArg (fun s : BinarySwitch hB => s.swap (e x,d)) (t.left_inverse (o := d))
  change projectionFactorRaw (t.toLprojection d) (e x)=e ((lProjectionToSwitch P).swap (e.symm (e x),e.symm d)) at hv
  simpa only [Homeomorph.symm_apply_apply] using hv

theorem factorTake_surj (P : L (hK := hA) (o := c)) : Surjective (factorTake P) :=
  fun y => ⟨factorIncl P y,factorTake_fixed P y⟩

set_option maxHeartbeats 1000000 in
theorem projectionConjugacy_same (e : A≃ₜB) (he : AffineHomeoOn hA hB e) (P : L (hK := hA) (o := c)) :
    AffineHomeomorphic (projectionFactor_convex P)
      (projectionFactor_convex (projectionConjugacy c d e he P)) := by
  let Q := projectionConjugacy c d e he P
  let p := factorTake P
  let q := factorTake Q ∘ e
  have hp : Continuous p := factorTake_continuous P
  have hq : Continuous q := (factorTake_continuous Q).comp e.continuous
  have hf (x y : A) : p x=p y ↔ q x=q y := by
    rw [← (factorIncl_injective P).eq_iff,← (factorIncl_injective Q).eq_iff]
    change factorIncl P (factorTake P x)=factorIncl P (factorTake P y) ↔
      factorIncl Q (factorTake Q (e x))=factorIncl Q (factorTake Q (e y))
    simp only [factorIncl_raw]
    rw [conjugateRaw_read,conjugateRaw_read,e.injective.eq_iff]
    exact switch_first_fibre (lProjectionToSwitch P) x y c (e.symm d)
  obtain ⟨H,_,hH,_⟩ := affine_factor_unique (hK := hA) (projectionFactor_convex P)
    (projectionFactor_convex Q) p q hp hq (factorTake_surj c P) ((factorTake_surj d Q).comp e.surjective) hf
    (factorTake_affine P) (fun x y a b ha hb hab => by
      change factorTake Q (e (convexMiddle hA x y a b ha hb hab))=
        convexMiddle (projectionFactor_convex Q) (factorTake Q (e x)) (factorTake Q (e y)) a b ha hb hab
      rw [he,factorTake_affine])
  exact ⟨H,hH⟩

end Conjugate

section CutInstance
theorem affineHomeomorphic_congr {A A' B B' : Set V}
    (hA : Convex ℝ A) (hA' : Convex ℝ A') (hB : Convex ℝ B) (hB' : Convex ℝ B')
    (eA : A=A') (eB : B=B') (e : AffineHomeomorphic hA hB) : AffineHomeomorphic hA' hB' := by
  subst A'
  subst B'
  exact e

set_option maxHeartbeats 1000000 in
theorem geometricSame_cut {P Q : L (hK := hK) (o := o)} (h : geometricSame P Q) :
    ∃ E : Iic P≃o Iic Q,∀ t,geometricSame t.val (E t).val := by
  letI := factorCompact P
  letI := factorCompact Q
  letI := factorSwitchOrder P
  letI := factorSwitchOrder Q
  obtain ⟨e,he⟩ := h
  let C := switchConjugacy (factorOrigin P) (factorOrigin Q) e he
  let E := (extendSwitchIso P).symm.trans (C.trans (extendSwitchIso Q))
  refine ⟨E,fun t => ?_⟩
  let p := (restrictSwitch P t.val).toLprojection (factorOrigin P)
  have hp := projectionConjugacy_same (factorOrigin P) (factorOrigin Q) e he p
  have he₁ : projectionFactor p=projectionFactor t.val := restrictFactor_set P t.property
  have eC : C (restrictSwitch P t.val)=restrictSwitch Q (E t).val := by
    have hh := (extendSwitchIso Q).symm_apply_apply (C (restrictSwitch P t.val))
    exact hh.symm
  have hh : projectionConjugacy (factorOrigin P) (factorOrigin Q) e he p =
      (restrictSwitch Q (E t).val).toLprojection (factorOrigin Q) := by
    change (C (lProjectionToSwitch p)).toLprojection (factorOrigin Q)=_
    rw [show lProjectionToSwitch p=restrictSwitch P t.val from
      (restrictSwitch P t.val).left_inverse (o := factorOrigin P),eC]
  rw [hh] at hp
  exact affineHomeomorphic_congr _ _ _ _ he₁ (restrictFactor_set Q (E t).property) hp

end CutInstance
def geometricTypes : FiniteDivision.FactorTypes (L (hK := hK) (o := o)) where
  Same := geometricSame
  equiv := geometricSame_equiv
  paste := geometricSame_paste
  cut := geometricSame_cut

section WordBank
variable {X : Type*} [LE X] {I : Type*} [Countable I]

def evaluateWord (G : I→X≃oX) : List (I×Bool) → X≃oX
  | [] => OrderIso.refl X
  | (i,b)::w => (evaluateWord G w).trans (if b then G i else (G i).symm)

theorem word_append (G : I→X≃oX) (p q : List (I×Bool)) :
    evaluateWord G (p++q)=(evaluateWord G q).trans (evaluateWord G p) := by
  induction p with
  | nil => ext z; rfl
  | cons a l ih =>
    rcases a with ⟨i,b⟩
    ext z
    change (if b then G i else (G i).symm) (evaluateWord G (l++q) z)=
      evaluateWord G ((i,b)::l) (evaluateWord G q z)
    rw [ih]
    rfl

def inverseWord (w : List (I×Bool)) : List (I×Bool) :=
  w.reverse.map (fun (i,b) => (i,!b))

theorem word_inverse (G : I→X≃oX) (w : List (I×Bool)) :
    evaluateWord G (inverseWord w)=(evaluateWord G w).symm := by
  induction w with
  | nil => ext z; rfl
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    simp only [inverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,evaluateWord]
    rw [word_append]
    change (evaluateWord G [(i,!b)]).trans (evaluateWord G (inverseWord w))=_
    rw [ih]
    cases b <;> ext z <;> rfl

theorem word_preserves (R : X→X→Prop) (hR : Equivalence R) (G : I→X≃oX)
    (h : ∀ i x,R x (G i x)) (w : List (I×Bool)) (x : X) :
    R x (evaluateWord G w x) := by
  induction w with
  | nil => exact hR.refl _
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    let y := evaluateWord G w x
    change R x ((if b then G i else (G i).symm) y)
    apply hR.trans ih
    cases b
    · change R y ((G i).symm y)
      have hh := hR.symm (h i ((G i).symm y))
      rwa [OrderIso.apply_symm_apply] at hh
    · exact h i y

end WordBank

section Coordinates
open InvariantsUniversality.MeasureGeometry.PrimeCancellation
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
  {A : Set W} {I : Type*}

def slotSwitch (E : K≃ₜ(I→A))
    (he : IsAffineProductOn (Kf := fun _ : I => A) hK E.toEquiv) (i : I) :
    BinarySwitch hK := coordinateSwitch hK E he i

def slotProjection (E : K≃ₜ(I→A))
    (he : IsAffineProductOn (Kf := fun _ : I => A) hK E.toEquiv) (i : I) :
    L (hK := hK) (o := o) := (slotSwitch E he i).toLprojection o

theorem slot_read (E : K≃ₜ(I→A)) (he : IsAffineProductOn (Kf := fun _ : I => A) hK E.toEquiv)
    (i : I) (x y : K) :
    E ((slotSwitch E he i).swap (x,y))=Function.update (E y) i (E x i) := by
  exact E.apply_symm_apply _

theorem bot_swap (x y : K) : projectionSwap (⊥ : L (hK := hK) (o := o)) (x,y)=y := by
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  rw [projectionSwap_read]
  have hb : Lapply (⊥ : L (hK := hK) (o := o)) f=0 := rfl
  rw [hb,eval_zero,sub_zero,zero_add]

theorem top_swap (x y : K) : projectionSwap (⊤ : L (hK := hK) (o := o)) (x,y)=x := by
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  rw [projectionSwap_read]
  have hb : Lapply (⊤ : L (hK := hK) (o := o)) f=f := rfl
  rw [hb,sub_self,eval_zero,add_zero]

theorem slots_disjoint (E : K≃ₜ(I→A)) (he : IsAffineProductOn (Kf := fun _ : I => A) hK E.toEquiv) :
    Pairwise (fun i j => Disjoint (slotProjection (o := o) E he i) (slotProjection E he j)) := by
  letI := switchCompleteBoolean hK o
  let F := switchProjectionOrderIso hK o
  intro i j hij
  have h : slotSwitch E he i⊓slotSwitch E he j=F.symm ⊥ := by
    apply BinarySwitch.ext
    funext z
    have h' := switch_meet_geometry hK o (slotSwitch E he i) (slotSwitch E he j) z.1 z.2
    rw [h']
    change (slotSwitch E he i).swap ((slotSwitch E he j).swap (z.1,z.2),z.2)=projectionSwap ⊥ (z.1,z.2)
    rw [bot_swap]
    apply E.injective
    rw [slot_read,slot_read,Function.update_of_ne hij,Function.update_eq_self]
  have h' := congrArg F h
  rw [OrderIso.map_inf,OrderIso.apply_symm_apply] at h'
  exact disjoint_iff_inf_le.2 h'.le

theorem slots_cover (E : K≃ₜ(I→A)) (he : IsAffineProductOn (Kf := fun _ : I => A) hK E.toEquiv) :
    (⨆ i,slotProjection (o := o) E he i)=⊤ := by
  letI := switchCompleteBoolean hK o
  let F := switchProjectionOrderIso hK o
  let S := ⨆ i,slotProjection (o := o) E he i
  have hs (i : I) : slotSwitch E he i≤F.symm S :=
    F.le_symm_apply.2 (le_iSup (slotProjection (o := o) E he) i)
  have ht (x y : K) : (F.symm S).swap (x,y)=x := by
    apply E.injective
    funext i
    have H := (switch_order_geometry hK o (slotSwitch E he i) (F.symm S)).1 (hs i) x y
    have H' := congrArg (fun z => E z i) H
    change E ((slotSwitch E he i).swap ((F.symm S).swap (x,y),y)) i=
      E ((slotSwitch E he i).swap (x,y)) i at H'
    simpa only [slot_read,Function.update_self] using H'
  have htop : F.symm S=F.symm ⊤ := by
    apply BinarySwitch.ext
    funext z
    exact (ht z.1 z.2).trans (top_swap z.1 z.2).symm
  exact F.symm.injective htop

theorem slotProjection_factor (hA : Convex ℝ A)
    (E : K≃ₜ(I→A)) (he : IsAffineProductOn (Kf := fun _ : I => A) hK E.toEquiv) (i : I) :
    AffineHomeomorphic (projectionFactor_convex (slotProjection (o := o) E he i)) hA := by
  let P := slotProjection (o := o) E he i
  let p := factorTake P
  let q := fun x : K => E x i
  have hf (x : K) : E (factorIncl P (p x))=Function.update (E o) i (q x) := by
    change E (factorIncl P (factorTake P x))=_
    rw [factorIncl_raw]
    have H := congrArg (fun t : BinarySwitch hK => t.swap (x,o)) ((slotSwitch E he i).left_inverse (o := o))
    change projectionFactorRaw P x=(slotSwitch E he i).swap (x,o) at H
    rw [H,slot_read]
  have heq (x y : K) : p x=p y ↔ q x=q y := by
    constructor
    · intro h
      have H := congrArg (fun z => E (factorIncl P z) i) h
      change E (factorIncl P (p x)) i=E (factorIncl P (p y)) i at H
      simpa only [hf,Function.update_self] using H
    · intro h
      apply factorIncl_injective P
      apply E.injective
      rw [hf,hf,h]
  have hqa : Surjective q := by
    intro a
    refine ⟨E.symm (Function.update (E o) i a),?_⟩
    change E (E.symm (Function.update (E o) i a)) i=a
    simp only [Homeomorph.apply_symm_apply,Function.update_self]
  obtain ⟨H,_,hH,_⟩ := affine_factor_unique (hK := hK) (projectionFactor_convex P) hA p q
    (factorTake_continuous P) ((continuous_apply i).comp E.continuous)
    (factorTake_surj o P) hqa heq (factorTake_affine P) (fun x y a b ha hb hab => by
      apply Subtype.ext
      exact he x y a b ha hb hab i)
  exact ⟨H,hH⟩

def permuteSlots (E : K≃ₜ(I→A)) (p : I≃I) : K≃ₜK :=
  E.trans ((Homeomorph.piCongrLeft (Y := fun _ : I => A) p).trans E.symm)

theorem permuteSlots_read (E : K≃ₜ(I→A)) (p : I≃I) (x : K) (i : I) :
    E (permuteSlots E p x) (p i)=E x i := by
  change E (E.symm ((Homeomorph.piCongrLeft (Y := fun _ : I => A) p) (E x))) (p i)=_
  rw [Homeomorph.apply_symm_apply,Homeomorph.piCongrLeft_apply_apply]

theorem permuteSlots_affine (E : K≃ₜ(I→A))
    (he : IsAffineProductOn (Kf := fun _ : I => A) hK E.toEquiv) (p : I≃I) :
    AffineHomeoOn hK hK (permuteSlots E p) := by
  intro x y a b ha hb hab
  apply E.injective
  funext j
  obtain ⟨i,rfl⟩ := p.surjective j
  rw [permuteSlots_read]
  apply Subtype.ext
  have hd := he (permuteSlots E p x) (permuteSlots E p y) a b ha hb hab (p i)
  change (E (convexMiddle hK (permuteSlots E p x) (permuteSlots E p y) a b ha hb hab) (p i)).val=
    a • (E (permuteSlots E p x) (p i)).val+b • (E (permuteSlots E p y) (p i)).val at hd
  rw [hd,permuteSlots_read,permuteSlots_read]
  exact he x y a b ha hb hab i

theorem permuteSlots_symm_read (E : K≃ₜ(I→A)) (p : I≃I) (x : K) (i : I) :
    E ((permuteSlots E p).symm x) i=E x (p i) := by
  have h := permuteSlots_read E p ((permuteSlots E p).symm x) i
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
theorem permuteSlots_projection (E : K≃ₜ(I→A))
    (he : IsAffineProductOn (Kf := fun _ : I => A) hK E.toEquiv) (p : I≃I) (i : I) :
    projectionConjugacy o o (permuteSlots E p) (permuteSlots_affine E he p) (slotProjection E he i)=
      slotProjection E he (p i) := by
  let T := permuteSlots E p
  let hT := permuteSlots_affine E he p
  change (conjugateSwitch T hT (lProjectionToSwitch ((slotSwitch E he i).toLprojection o))).toLprojection o=
    (slotSwitch E he (p i)).toLprojection o
  rw [(slotSwitch E he i).left_inverse]
  congr 1
  apply BinarySwitch.ext
  funext z
  apply E.injective
  funext j
  obtain ⟨k,rfl⟩ := p.surjective j
  change E (T ((slotSwitch E he i).swap (T.symm z.1,T.symm z.2))) (p k)=
    E ((slotSwitch E he (p i)).swap z) (p k)
  rw [permuteSlots_read,slot_read,slot_read]
  by_cases h : k=i
  · subst k
    rw [Function.update_self,Function.update_self,permuteSlots_symm_read]
  · rw [Function.update_of_ne h,Function.update_of_ne (p.injective.ne h),permuteSlots_symm_read]

end Coordinates
section PowerEndpoint
open InvariantsUniversality.MeasureGeometry.PrimeCancellation
variable {W U : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [T2Space U] {A : Set W} {B : Set U}

set_option maxHeartbeats 1500000 in
theorem match_same_length_presentations
    (hA : Convex ℝ A) (hB : Convex ℝ B) (o : K) (m : ℕ)
    (E : K≃ₜ(Fin (m+1)→A)) (F : K≃ₜ(Fin (m+1)→B))
    (he : IsAffineProductOn (Kf := fun _ : Fin (m+1) => A) hK E.toEquiv)
    (hf : IsAffineProductOn (Kf := fun _ : Fin (m+1) => B) hK F.toEquiv) :
    AffineHomeomorphic hA hB := by
  let P := slotProjection (o := o) E he
  let Q := slotProjection (o := o) F hf
  let X := L (hK := hK) (o := o)
  let I := Fin (m+1) ⊕ Fin (m+1)
  let G (i : I) : X≃oX := match i with
    | Sum.inl i => projectionConjugacy o o (permuteSlots E (Equiv.swap 0 i))
        (permuteSlots_affine E he (Equiv.swap 0 i))
    | Sum.inr i => projectionConjugacy o o (permuteSlots F (Equiv.swap 0 i))
        (permuteSlots_affine F hf (Equiv.swap 0 i))
  obtain ⟨w,hw⟩ := exists_surjective_nat (List (I×Bool))
  let g (n : ℕ) := evaluateWord G (w n)
  have hm (n j : ℕ) : ∃ k,∀ x,g n (g j x)=g k x := by
    obtain ⟨k,hk⟩ := hw (w n++w j)
    refine ⟨k,fun x => ?_⟩
    change _=evaluateWord G (w k) x
    rw [hk,word_append]
    rfl
  have hi : ∃ n,∀ x,g n x=x := by
    obtain ⟨n,hn⟩ := hw []
    refine ⟨n,fun x => ?_⟩
    change evaluateWord G (w n) x=x
    rw [hn]
    rfl
  have hv (n : ℕ) : ∃ k,∀ x,g k x=(g n).symm x := by
    obtain ⟨k,hk⟩ := hw (inverseWord (w n))
    refine ⟨k,fun x => ?_⟩
    change evaluateWord G (w k) x=_
    rw [hk,word_inverse]
  have hg (i : I) (x : X) : geometricSame x (G i x) := by
    cases i with
    | inl i => exact projectionConjugacy_same o o _ (permuteSlots_affine E he (Equiv.swap 0 i)) x
    | inr i => exact projectionConjugacy_same o o _ (permuteSlots_affine F hf (Equiv.swap 0 i)) x
  have hd (n : ℕ) (x : X) : geometricSame x (g n x) :=
    word_preserves geometricSame geometricSame_equiv G hg (w n) x
  have hp (i : Fin (m+1)) : ∃ n,g n (P 0)=P i := by
    obtain ⟨n,hn⟩ := hw [(Sum.inl i,true)]
    refine ⟨n,?_⟩
    change evaluateWord G (w n) (P 0)=_
    rw [hn]
    change projectionConjugacy o o (permuteSlots E (Equiv.swap 0 i))
      (permuteSlots_affine E he (Equiv.swap 0 i)) (slotProjection E he 0)=_
    rw [permuteSlots_projection,Equiv.swap_apply_left]
  have hq (i : Fin (m+1)) : ∃ n,g n (Q 0)=Q i := by
    obtain ⟨n,hn⟩ := hw [(Sum.inr i,true)]
    refine ⟨n,?_⟩
    change evaluateWord G (w n) (Q 0)=_
    rw [hn]
    change projectionConjugacy o o (permuteSlots F (Equiv.swap 0 i))
      (permuteSlots_affine F hf (Equiv.swap 0 i)) (slotProjection F hf 0)=_
    rw [permuteSlots_projection,Equiv.swap_apply_left]
  have h := geometricTypes.finite_division P Q (slots_cover E he) (slots_cover F hf)
    (slots_disjoint E he) (slots_disjoint F hf) g hm hi hv hd hp hq
  have hL : AffineHomeomorphic (projectionFactor_convex (P 0)) hA :=
    slotProjection_factor (o := o) hA E he 0
  have hR : AffineHomeomorphic (projectionFactor_convex (Q 0)) hB :=
    slotProjection_factor (o := o) hB F hf 0
  have hM : AffineHomeomorphic (projectionFactor_convex (P 0)) (projectionFactor_convex (Q 0)) := h
  exact AffineHomeomorphic.trans (AffineHomeomorphic.symm hL) (AffineHomeomorphic.trans hM hR)

set_option maxHeartbeats 1500000 in
/-- Exact finite positive power cancellation (13.A.2(iii)).
No decomposition into prime factors is assumed. -/
theorem compact_finite_power_cancel [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    [LocallyConvexSpace ℝ W] (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAc : IsCompact A) (hAn : A.Nonempty) (n : ℕ) (hn : 0<n)
    (T : (Fin n→A)≃ₜ(Fin n→B))
    (hT : IsAffineTupleEquiv (fun _ : Fin n => hA) T.toEquiv) :
    AffineHomeomorphic hA hB := by
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
  | succ m =>
    let K' := univ.pi (fun _ : Fin (m+1) => A)
    let o' : K' := ⟨fun _ => hAn.choose,mem_univ_pi.2 (fun _ => hAn.choose_spec)⟩
    have hK' : Convex ℝ K' := convex_pi (fun _ _ => hA)
    letI : CompactSpace ↥K' := isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => hAc)
    let E := fullPiHomeo (fun _ : Fin (m+1) => A)
    let D := E.trans T
    have he : IsAffineProductOn hK' E.toEquiv := fun _ _ _ _ _ _ _ _ => rfl
    have hd : IsAffineProductOn hK' D.toEquiv := fun x y a b ha hb hab j =>
      hT (E x) (E y) a b ha hb hab j
    exact match_same_length_presentations hA hB o' m E D he hd

end PowerEndpoint
#print axioms compact_finite_power_cancel
#print axioms slots_cover
#print axioms permuteSlots_projection
#print axioms geometricTypes
#print axioms geometricSame_cut
#print axioms projectionConjugacy_same
#print axioms extend_restrict_inverse

#print axioms partialPartitionHomeo_affine
#print axioms geometricSame_paste
end
end InvariantsUniversality.MeasureGeometry.GeometricDivision
