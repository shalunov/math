module
public import CompactPowerCancellation
import all CompactPowerCancellation
public import Mathlib.Analysis.Convex.KreinMilman

public section
namespace InvariantsUniversality.MeasureGeometry.GeometricDivision
open Set Function
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.ProductSwitches
open InvariantsUniversality.MeasureGeometry.PrimeCancellation
open InvariantsUniversality.MeasureGeometry.ExtremeProducts
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section TransportPrime
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {A : Set V} {B : Set W} {hA : Convex ℝ A} {hB : Convex ℝ B}

def pullSwitch (e : A≃ₜB) (he : AffineHomeoOn hA hB e) (s : BinarySwitch hB) :
    BinarySwitch hA where
  swap z := e.symm (s.swap (e z.1,e z.2))
  continuous := e.symm.continuous.comp (s.continuous.comp
    ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
  joint_affine := by
    intro x y a b ha hb hab
    change e.symm (s.swap (e (convexMiddle hA x.1 y.1 a b ha hb hab),
      e (convexMiddle hA x.2 y.2 a b ha hb hab)))=_
    rw [he,he,s.joint_affine (e x.1,e x.2) (e y.1,e y.2),he.symm]
  diagonal := by intro x; rw [s.diagonal,Homeomorph.symm_apply_apply]
  rectangle := by intro x y z w; simp only [Homeomorph.apply_symm_apply,s.rectangle]

theorem transport_prime (e : A≃ₜB) (he : AffineHomeoOn hA hB e)
    (o : A) (b : B) (hp : IsAffinePrime hA o) : IsAffinePrime hB b := by
  have h := prime_origin_irrel hp (e.symm b)
  letI := h.1
  refine ⟨e.injective.nontrivial,fun t => ?_⟩
  let s := pullSwitch e he t
  rcases h.2 s with hL|hR
  · left
    constructor
    intro x y
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    have hh := congrArg (fun z : range (s.left (e.symm b)) => e z.val)
      (hL.elim ⟨s.left (e.symm b) (e.symm u),⟨e.symm u,rfl⟩⟩
        ⟨s.left (e.symm b) (e.symm v),⟨e.symm v,rfl⟩⟩)
    have h' : t.left b u=t.left b v := by
      simpa only [s,pullSwitch,BinarySwitch.left,Homeomorph.apply_symm_apply] using hh
    exact Subtype.ext (hu.symm.trans (h'.trans hv))
  · right
    constructor
    intro x y
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    have hh := congrArg (fun z : range (s.right (e.symm b)) => e z.val)
      (hR.elim ⟨s.right (e.symm b) (e.symm u),⟨e.symm u,rfl⟩⟩
        ⟨s.right (e.symm b) (e.symm v),⟨e.symm v,rfl⟩⟩)
    have h' : t.right b u=t.right b v := by
      simpa only [s,pullSwitch,BinarySwitch.right,Homeomorph.apply_symm_apply] using hh
    exact Subtype.ext (hu.symm.trans (h'.trans hv))
end TransportPrime

section PrimeProjection
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
  {K : Set V} {hK : Convex ℝ K} [CompactSpace K] {o : K}

theorem nontrivial_factor_of_ne_bot {P : L (hK := hK) (o := o)} (h : P≠⊥) :
    Nontrivial (projectionFactor P) := by
  by_contra h'
  let S := lProjectionToSwitch P
  have hs : Subsingleton (range (S.left o)) := by
    constructor
    rintro ⟨x,u,rfl⟩ ⟨y,v,rfl⟩
    apply Subtype.ext
    have hh := (not_nontrivial_iff_subsingleton.1 h').elim (factorTake P u) (factorTake P v)
    have hh' := congrArg (factorIncl P) hh
    change projectionFactorRaw P u=projectionFactorRaw P v
    simpa only [factorIncl_raw] using hh'
  have hb := (S.left_point_iff_bottom o).1 hs
  exact h ((lProjectionToSwitch_right_inverse P).symm.trans hb)

theorem prime_factor_nonzero {P : L (hK := hK) (o := o)}
    (h : IsAffinePrime (factorConv P) (factorOrigin P)) : P≠⊥ := by
  intro he
  subst P
  obtain ⟨x,y,hxy⟩ := h.1.exists_pair_ne
  apply hxy
  apply factorIncl_injective (⊥ : L (hK := hK) (o := o))
  have hf (z : projectionFactor (⊥ : L (hK := hK) (o := o))) : factorIncl ⊥ z=o := by
    rw [←factorRaw_fixed ⊥ z,projectionFactorRaw,bot_swap]
  rw [hf,hf]

theorem prime_factor_interval {P Q : L (hK := hK) (o := o)}
    (h : IsAffinePrime (factorConv P) (factorOrigin P)) (hq : Q≤P) : Q=⊥∨Q=P := by
  letI := factorCompact P
  letI := factorSwitchOrder P
  let E := extendSwitchIso P
  let eq := switchProjectionOrderIso (factorConv P) (factorOrigin P)
  let u : Iic P := ⟨Q,hq⟩
  let t := eq (E.symm u)
  have hp := ((affinePrime_iff_L (hK := factorConv P) (factorOrigin P)).1 h).2 t
  rcases hp with hp|hp
  · left
    have hu : E.symm u=⊥ := eq.injective (hp.trans eq.map_bot.symm)
    have h' := congrArg E hu
    rw [OrderIso.apply_symm_apply,OrderIso.map_bot] at h'
    exact congrArg (fun b : Iic P => b.val) h'
  · right
    have hu : E.symm u=⊤ := eq.injective (hp.trans eq.map_top.symm)
    have h' := congrArg E hu
    rw [OrderIso.apply_symm_apply,OrderIso.map_top] at h'
    exact congrArg (fun b : Iic P => b.val) h'

theorem cancel_prime_geometric {P Q : L (hK := hK) (o := o)}
    (h : geometricSame P Q) (hp : IsAffinePrime (factorConv P) (factorOrigin P)) :
    geometricSame Pᶜ Qᶜ := by
  by_cases he : P=Q
  · rw [he]
    exact geometricSame_equiv.refl _
  · obtain ⟨e,ha⟩ := h
    have hq : IsAffinePrime (factorConv Q) (factorOrigin Q) :=
      transport_prime e ha (factorOrigin P) (factorOrigin Q) hp
    have hdis : P⊓Q=⊥ := by
      rcases prime_factor_interval hp (inf_le_left : P⊓Q≤P) with hh|hh
      · exact hh
      · have hle : P≤Q := inf_eq_left.1 hh
        rcases prime_factor_interval hq hle with hz|hz
        · exact False.elim (prime_factor_nonzero hp hz)
        · exact False.elim (he hz)
    let R := (P⊔Q)ᶜ
    have hP : Disjoint P R := (le_compl_iff_disjoint_left.mp
      (show R≤Pᶜ from compl_le_compl le_sup_left))
    have hQ : Disjoint Q R := (le_compl_iff_disjoint_left.mp
      (show R≤Qᶜ from compl_le_compl le_sup_right))
    have eeP : P⊔R=Qᶜ := by
      change P⊔(P⊔Q)ᶜ=Qᶜ
      rw [compl_sup,sup_inf_left,sup_compl_eq_top,top_inf_eq,sup_eq_right.2]
      exact le_compl_iff_disjoint_left.2 (disjoint_iff_inf_le.2 hdis.le).symm
    have eeQ : Q⊔R=Pᶜ := by
      change Q⊔(P⊔Q)ᶜ=Pᶜ
      rw [sup_comm P Q,compl_sup,sup_inf_left,sup_compl_eq_top,top_inf_eq,sup_eq_right.2]
      exact le_compl_iff_disjoint_left.2 (disjoint_iff_inf_le.2 hdis.le)
    have H := geometricTypes.same_sup hQ hP (geometricSame_equiv.symm ⟨e,ha⟩) (geometricSame_equiv.refl R)
    rwa [eeQ,eeP] at H

end PrimeProjection
section Binary
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [T2Space U]
  {K : Set V} {hK : Convex ℝ K} {A : Set W} {B : Set U}

def IsAffineBinaryProductOn (hA : Convex ℝ A) (hB : Convex ℝ B) (E : K≃ₜ(A×B)) : Prop :=
  ∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
    E (convexMiddle hK x y a b ha hb hab)=
      (convexMiddle hA (E x).1 (E y).1 a b ha hb hab,convexMiddle hB (E x).2 (E y).2 a b ha hb hab)

def productSetHomeo (A : Set W) (B : Set U) : ↥(A ×ˢ B)≃ₜ(A×B) where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x := ⟨(x.1.val,x.2.val),⟨x.1.property,x.2.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext rfl rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem productSetHomeo_affine (hA : Convex ℝ A) (hB : Convex ℝ B) :
    IsAffineBinaryProductOn (hK := hA.prod hB) hA hB (productSetHomeo A B) := by
  intro x y a b ha hb hab
  exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

section Actual
variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
  [CompactSpace K] (o : K)
variable (hA : Convex ℝ A) (hB : Convex ℝ B) (E : K≃ₜ(A×B))
  (he : IsAffineBinaryProductOn (hK := hK) hA hB E)

def binaryProjection : L (hK := hK) (o := o) := (switchFromProductHomeomorph hA hB E he).toLprojection o

theorem binary_raw_left (x : K) :
    E (projectionFactorRaw (binaryProjection o hA hB E he) x)=((E x).1,(E o).2) := by
  let t := switchFromProductHomeomorph hA hB E he
  have H := congrArg (fun s : BinarySwitch hK => s.swap (x,o)) (t.left_inverse (o := o))
  change projectionFactorRaw (binaryProjection o hA hB E he) x=E.symm ((E x).1,(E o).2) at H
  rw [H,Homeomorph.apply_symm_apply]

theorem binary_raw_right (x : K) :
    E (projectionFactorRaw (binaryProjection o hA hB E he)ᶜ x)=((E o).1,(E x).2) := by
  letI := switchCompleteBoolean hK o
  let t := switchFromProductHomeomorph hA hB E he
  let F := switchProjectionOrderIso hK o
  have H := switch_complement_geometry hK o t x o
  have hu : F (tᶜ) = (F t)ᶜ := by
      have e := congrArg F (inf_compl_eq_bot (a := t))
      have f := congrArg F (sup_compl_eq_top (x := t))
      rw [OrderIso.map_inf,OrderIso.map_bot] at e
      rw [OrderIso.map_sup,OrderIso.map_top] at f
      exact (show IsCompl (F t) (F (tᶜ)) from
        ⟨disjoint_iff_inf_le.2 e.le,codisjoint_iff_le_sup.2 f.ge⟩).compl_eq.symm
  have hx : tᶜ=F.symm ((F t)ᶜ) := F.injective (hu.trans (F.apply_symm_apply _).symm)
  change tᶜ.swap (x,o)=t.swap (o,x) at H
  rw [hx] at H
  change projectionFactorRaw (binaryProjection o hA hB E he)ᶜ x=E.symm ((E o).1,(E x).2) at H
  rw [H,Homeomorph.apply_symm_apply]

set_option maxHeartbeats 1000000 in
theorem binary_factors :
    AffineHomeomorphic (projectionFactor_convex (binaryProjection o hA hB E he)) hA ∧
      AffineHomeomorphic (projectionFactor_convex (binaryProjection o hA hB E he)ᶜ) hB := by
  let P := binaryProjection o hA hB E he
  let p := factorTake P
  let p' := factorTake Pᶜ
  let q := fun x : K => (E x).1
  let q' := fun x : K => (E x).2
  have h (x y : K) : p x=p y ↔ q x=q y := by
    rw [← (factorIncl_injective P).eq_iff,←E.injective.eq_iff]
    change E (factorIncl P (factorTake P x))=E (factorIncl P (factorTake P y)) ↔ q x=q y
    rw [factorIncl_raw,factorIncl_raw,binary_raw_left,binary_raw_left]
    change _ ↔ (E x).1=(E y).1
    constructor
    · intro hh
      have e := congrArg (fun z : A×B => z.1) hh
      exact e
    · exact fun h => Prod.ext h rfl
  have h' (x y : K) : p' x=p' y ↔ q' x=q' y := by
    rw [← (factorIncl_injective Pᶜ).eq_iff,←E.injective.eq_iff]
    change E (factorIncl Pᶜ (factorTake Pᶜ x))=E (factorIncl Pᶜ (factorTake Pᶜ y)) ↔ q' x=q' y
    rw [factorIncl_raw,factorIncl_raw,binary_raw_right,binary_raw_right]
    change _ ↔ (E x).2=(E y).2
    constructor
    · intro hh
      have e := congrArg (fun z : A×B => z.2) hh
      exact e
    · exact fun h => Prod.ext rfl h
  have hq : Surjective q := fun v => ⟨E.symm (v,(E o).2),by simp [q]⟩
  have hq' : Surjective q' := fun v => ⟨E.symm ((E o).1,v),by simp [q']⟩
  obtain ⟨f,_,hf,_⟩ := affine_factor_unique (hK := hK) (projectionFactor_convex P) hA p q
    (factorTake_continuous P) (continuous_fst.comp E.continuous) (factorTake_surj o P) hq h
    (factorTake_affine P) (fun x y a b ha hb hab => congrArg Prod.fst (he x y a b ha hb hab))
  obtain ⟨g,_,hg,_⟩ := affine_factor_unique (hK := hK) (projectionFactor_convex Pᶜ) hB p' q'
    (factorTake_continuous Pᶜ) (continuous_snd.comp E.continuous) (factorTake_surj o Pᶜ) hq' h'
    (factorTake_affine Pᶜ) (fun x y a b ha hb hab => congrArg Prod.snd (he x y a b ha hb hab))
  exact ⟨⟨f,hf⟩,⟨g,hg⟩⟩
end Actual
end Binary
section PrimeCancelEndpoint
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [T2Space U]
  {S : Set V} {A : Set W} {B : Set U}

def IsAffineProductHomeomorph (hS : Convex ℝ S) (hA : Convex ℝ A) (hB : Convex ℝ B)
    (T : (S×A)≃ₜ(S×B)) : Prop :=
  ∀ (x y : S×A) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
    T (convexMiddle hS x.1 y.1 a b ha hb hab,convexMiddle hA x.2 y.2 a b ha hb hab)=
      (convexMiddle hS (T x).1 (T y).1 a b ha hb hab,convexMiddle hB (T x).2 (T y).2 a b ha hb hab)

set_option maxHeartbeats 1500000 in
theorem compact_prime_cancel (hS : Convex ℝ S) (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hs : IsCompact S) (ha : IsCompact A) (a : A) (o : S) (hp : IsAffinePrime hS o)
    (T : (S×A)≃ₜ(S×B)) (hT : IsAffineProductHomeomorph hS hA hB T) :
    AffineHomeomorphic hA hB := by
  letI : CompactSpace ↥(S ×ˢ A) := isCompact_iff_compactSpace.mp (hs.prod ha)
  let c : ↥(S ×ˢ A) := ⟨(o.val,a.val),⟨o.property,a.property⟩⟩
  let E := productSetHomeo S A
  let F := E.trans T
  have hE := productSetHomeo_affine hS hA
  have hF : IsAffineBinaryProductOn (hK := hS.prod hA) hS hB F := by
    intro x y a b ha hb hab
    change T (E (convexMiddle (hS.prod hA) x y a b ha hb hab))=
      (convexMiddle hS (T (E x)).1 (T (E y)).1 a b ha hb hab,
        convexMiddle hB (T (E x)).2 (T (E y)).2 a b ha hb hab)
    rw [hE,hT]
  let P := binaryProjection c hS hA E hE
  let Q := binaryProjection c hS hB F hF
  have u := binary_factors c hS hA E hE
  have v := binary_factors c hS hB F hF
  obtain ⟨e,he⟩ := u.1
  have hq : geometricSame P Q := AffineHomeomorphic.trans ⟨e,he⟩ (AffineHomeomorphic.symm v.1)
  have hprime : IsAffinePrime (factorConv P) (factorOrigin P) :=
    transport_prime e.symm he.symm o (factorOrigin P) hp
  have hcomp := cancel_prime_geometric hq hprime
  exact AffineHomeomorphic.trans (AffineHomeomorphic.symm u.2) (AffineHomeomorphic.trans hcomp v.2)

end PrimeCancelEndpoint
section ChoquetCone
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}

/-- The standard Choquet projective cone (the scalar coordinate is
written first). The span carries order by subtraction in this cone. -/
def ChoquetCone (K : Set V) : Set (ℝ×V) :=
  {z | ∃ (r : ℝ),0≤r ∧ ∃ x∈K,z=(r,r • x)}

def coneLE (K : Set V) (x y : ℝ×V) : Prop := y-x∈ChoquetCone K

/-- The standard lattice-order definition on the span of the projecting
cone, valid also for nonmetrizable compact convex sets. Specifying infima
suffices, since negation changes infima into suprema in this order. -/
def IsChoquetSimplex (K : Set V) : Prop :=
  let H := Submodule.span ℝ (ChoquetCone K)
  ∀ x∈H,∀ y∈H,∃ z∈H,
    coneLE K z x ∧ coneLE K z y ∧
    ∀ u∈H,coneLE K u x → coneLE K u y → coneLE K u z

theorem in_choquet_base (x : K) : (1,x.val)∈ChoquetCone K :=
  ⟨1,zero_le_one,x.val,x.property,by rw [one_smul]⟩

theorem extreme_cone_subray {x : V} (hx : x∈K.extremePoints ℝ) {v : ℝ×V}
    (hv : v∈ChoquetCone K) (hw : (1,x)-v∈ChoquetCone K) :
    ∃ r : ℝ,0≤r ∧ v=(r,r • x) := by
  obtain ⟨r,hr,u,hu,rfl⟩ := hv
  obtain ⟨s,hs,w,hw,he⟩ := hw
  have hsum : (r,r • u)+(s,s • w)=(1,x) := by rw [←he,add_sub_cancel]
  have ht : r+s=1 := congrArg Prod.fst hsum
  have ha : r • u+s • w=x := congrArg Prod.snd hsum
  refine ⟨r,hr,?_⟩
  have heq : r • u=r • x := by
    by_cases h₁ : r=0
    · simp [h₁]
    by_cases h₂ : s=0
    · have hz : r • u=x := by simpa [h₂] using ha
      have ho : r=1 := by simpa [h₂] using ht
      rw [hz,ho,one_smul]
    have hseg : x∈openSegment ℝ u w := ⟨r,s,lt_of_le_of_ne hr (Ne.symm h₁),
      lt_of_le_of_ne hs (Ne.symm h₂),ht,ha⟩
    rw [(mem_extremePoints_iff_left.1 hx).2 u hu w hw hseg]
  exact Prod.ext rfl heq

theorem distinct_extreme_common_lower_zero {x y : V} (hx : x∈K.extremePoints ℝ)
    (hy : y∈K.extremePoints ℝ) (hne : x≠y) {v : ℝ×V} (hv : v∈ChoquetCone K)
    (hl : coneLE K v (1,x)) (hr : coneLE K v (1,y)) : v=0 := by
  obtain ⟨r,_,hu⟩ := extreme_cone_subray hx hv hl
  obtain ⟨s,_,hw⟩ := extreme_cone_subray hy hv hr
  have H := hu.symm.trans hw
  have h₁ : r=s := congrArg Prod.fst H
  subst s
  by_cases he : r=0
  · change v=(0,0)
    simpa [he] using hu
  · exact False.elim (hne (smul_right_injective _ he (congrArg Prod.snd H)))

theorem choquet_midpair_unique (h : IsChoquetSimplex K)
    {x y u v : V} (hx : x∈K.extremePoints ℝ) (hy : y∈K.extremePoints ℝ)
    (hu : u∈K.extremePoints ℝ) (hv : v∈K.extremePoints ℝ)
    (hs : x+y=u+v) : x=u∨x=v := by
  by_cases e : x=u
  · exact Or.inl e
  right
  let X : ℝ×V := (1,x)
  let Y : ℝ×V := (1,y)
  let U : ℝ×V := (1,u)
  let W : ℝ×V := (1,v)
  have hh : X+Y=U+W := Prod.ext rfl hs
  have hx' : X∈ChoquetCone K := in_choquet_base (⟨x,(mem_extremePoints.1 hx).1⟩ : K)
  have hy' : Y∈ChoquetCone K := in_choquet_base (⟨y,(mem_extremePoints.1 hy).1⟩ : K)
  have hu' : U∈ChoquetCone K := in_choquet_base (⟨u,(mem_extremePoints.1 hu).1⟩ : K)
  have hw' : W∈ChoquetCone K := in_choquet_base (⟨v,(mem_extremePoints.1 hv).1⟩ : K)
  let H := Submodule.span ℝ (ChoquetCone K)
  have hX : X∈H := Submodule.subset_span hx'
  have hU : U∈H := Submodule.subset_span hu'
  have hW : W∈H := Submodule.subset_span hw'
  obtain ⟨z,_,hz₁,hz₂,hz⟩ := h X hX U hU
  have hz0 : z∈ChoquetCone K := by
    have q := hz 0 H.zero_mem
      (show coneLE K 0 X by simpa only [coneLE,sub_zero] using hx')
      (show coneLE K 0 U by simpa only [coneLE,sub_zero] using hu')
    simpa only [coneLE,sub_zero] using q
  have zz : z=0 := distinct_extreme_common_lower_zero hx hu e hz0 hz₁ hz₂
  have aa : coneLE K (X-W) X := by
    change X-(X-W)∈ChoquetCone K
    rwa [sub_sub_cancel]
  have bb : coneLE K (X-W) U := by
    change U-(X-W)∈ChoquetCone K
    have ee : U-(X-W)=Y := by rw [show U=X+Y-W by rw [hh,add_sub_cancel_right]]; abel
    rwa [ee]
  have cc := hz (X-W) (H.sub_mem hX hW) aa bb
  rw [zz] at cc
  have cd : W-X∈ChoquetCone K := by
    change 0-(X-W)∈ChoquetCone K at cc
    rwa [zero_sub,neg_sub] at cc
  obtain ⟨r,_,hr⟩ := extreme_cone_subray hv hx' cd
  have rr : (1 : ℝ)=r := congrArg Prod.fst hr
  have hh' : x=r • v := congrArg Prod.snd hr
  rw [←rr,one_smul] at hh'
  exact hh'

end ChoquetCone
section ChoquetPrime
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
  {K : Set V} (hK : Convex ℝ K) [CompactSpace K] (o : K)

theorem two_extreme_of_compact {S : Set V} (hS : Convex ℝ S) (hc : IsCompact S) (hn : Nontrivial S) :
    ∃ (x y : S),x.val∈S.extremePoints ℝ ∧ y.val∈S.extremePoints ℝ ∧ x≠y := by
  have hne : S.Nonempty := ⟨hn.exists_pair_ne.choose.val,hn.exists_pair_ne.choose.property⟩
  obtain ⟨x,hx⟩ := hc.extremePoints_nonempty hne
  by_contra h
  have hh : S.extremePoints ℝ⊆({x} : Set V) := by
    intro y hy
    by_contra e
    exact h ⟨⟨x,(mem_extremePoints.1 hx).1⟩,⟨y,(mem_extremePoints.1 hy).1⟩,hx,hy,
      fun he => e (congrArg (fun z : S => z.val) he).symm⟩
  have hcl : closure (convexHull ℝ (S.extremePoints ℝ))⊆({x} : Set V) :=
    closure_minimal (convexHull_min hh (convex_singleton x)) isClosed_singleton
  rw [closure_convexHull_extremePoints hc hS] at hcl
  obtain ⟨u,v,huv⟩ := hn.exists_pair_ne
  exact huv (Subtype.ext ((hcl u.property).trans (hcl v.property).symm))

set_option maxHeartbeats 1000000 in
theorem not_choquet_two_factors {A : Bool→Set V}
    (E : K≃(∀ i,A i)) (he : IsAffineProductOn hK E)
    (hext : ∀ i,∃ (x y : A i),x.val∈(A i).extremePoints ℝ ∧ y.val∈(A i).extremePoints ℝ ∧ x≠y)
    (hs : IsChoquetSimplex K) : False := by
  choose x y hx hy hxy using hext
  let a := E.symm x
  let b := E.symm y
  let uh (i : Bool) := if i then y i else x i
  let vh (i : Bool) := if i then x i else y i
  let u := E.symm uh
  let v := E.symm vh
  have ea : a.val∈K.extremePoints ℝ := (affineProduct_extreme_iff hK E he a).2 (by
    simpa only [a,Equiv.apply_symm_apply] using hx)
  have eb : b.val∈K.extremePoints ℝ := (affineProduct_extreme_iff hK E he b).2 (by
    simpa only [b,Equiv.apply_symm_apply] using hy)
  have eu : u.val∈K.extremePoints ℝ := (affineProduct_extreme_iff hK E he u).2 (fun i => by
    cases i <;> simp [u,uh,hx,hy])
  have ev : v.val∈K.extremePoints ℝ := (affineProduct_extreme_iff hK E he v).2 (fun i => by
    cases i <;> simp [v,vh,hx,hy])
  have hsum' := (affineProduct_sum_eq_iff hK E he a b u v (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num)).2 (fun i => by
      cases i <;> simp [a,b,u,v,uh,vh,add_comm])
  have hsum : a.val+b.val=u.val+v.val :=
    (smul_right_injective _ (show (1/2 : ℝ)≠0 by norm_num)) (by
      simpa only [smul_add] using hsum')
  rcases choquet_midpair_unique hs ea eb eu ev hsum with h|h
  · apply hxy true
    have heq := congrArg (fun z : K => E z true) (Subtype.ext h : a=u)
    simpa [a,u,uh] using heq
  · apply hxy false
    have heq := congrArg (fun z : K => E z false) (Subtype.ext h : a=v)
    simpa [a,v,vh] using heq

set_option maxHeartbeats 1500000 in
/-- Nonpoint Choquet simplices are prime, with the lattice-cone definition
and no metrizability or assumptions on the extreme boundary. -/
theorem nontrivial_choquet_is_prime (hn : Nontrivial K) (hs : IsChoquetSimplex K) :
    IsAffinePrime hK o := by
  apply (affinePrime_iff_L (hK := hK) o).2
  refine ⟨(oscAffine_nontrivial_iff (hK := hK) o).2 hn,fun Q => ?_⟩
  by_contra hne
  have h₁ : Q≠⊥ := fun h => hne (Or.inl h)
  have h₂ : Qᶜ≠⊥ := by
    intro h
    have h' := congrArg (fun p : L (hK := hK) (o := o) => pᶜ) h
    rw [compl_compl,compl_bot] at h'
    exact hne (Or.inr h')
  let P (j : Bool) := if j then Q else Qᶜ
  have hd (i j : Bool) (hne : i≠j) : P i⊓P j=⊥ := by
    cases i <;> cases j <;> simp_all [P,inf_comm]
  have hP : IsLUB (range P) (⊤ : L (hK := hK) (o := o)) := by
    refine ⟨fun _ _ => le_top,fun z hz => ?_⟩
    have htrue : Q≤z := hz ⟨true,rfl⟩
    have hfalse : Qᶜ≤z := hz ⟨false,rfl⟩
    rw [←sup_compl_eq_top (x := Q)]
    exact sup_le htrue hfalse
  let E := partitionFactorHomeomorph P hd hP
  have hE : IsAffineProductOn hK E.toEquiv := partitionFactorHomeomorph_affine P hd hP
  have hNt (i : Bool) : Nontrivial (projectionFactor (P i)) := by
    apply nontrivial_factor_of_ne_bot
    cases i <;> simp [P,h₁,h₂]
  exact not_choquet_two_factors hK E.toEquiv hE (fun i =>
    two_extreme_of_compact (projectionFactor_convex (P i)) (projectionFactor_compact (P i)) (hNt i)) hs

end ChoquetPrime
section ChoquetCancelEndpoint
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [T2Space U]
  {S : Set V} {A : Set W} {B : Set U}

/-- Exact 13.A.2(ii) specialization to nontrivial Choquet simplices;
the same projection argument works for every prime, as checked above. -/
theorem compact_choquet_cancel (hS : Convex ℝ S) (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hs : IsCompact S) (ha : IsCompact A) (a : A) (o : S) (hn : Nontrivial S)
    (hp : IsChoquetSimplex S) (T : (S×A)≃ₜ(S×B)) (hT : IsAffineProductHomeomorph hS hA hB T) :
    AffineHomeomorphic hA hB := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs
  exact compact_prime_cancel hS hA hB hs ha a o (nontrivial_choquet_is_prime hS o hn hp) T hT

end ChoquetCancelEndpoint
#print axioms compact_choquet_cancel
#print axioms nontrivial_choquet_is_prime
#print axioms choquet_midpair_unique
#print axioms compact_prime_cancel
#print axioms binary_factors
#print axioms cancel_prime_geometric
end
end InvariantsUniversality.MeasureGeometry.GeometricDivision
