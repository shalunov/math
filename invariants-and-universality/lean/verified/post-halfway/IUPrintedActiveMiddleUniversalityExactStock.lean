module
public import IUPrintedActiveMiddleCoreExactStock
public import UniformArrayCoreExact
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.DFinsupp

public import UniformArrayBitsExact
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.SetTheory.Cardinal.Finsupp

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Classical Cardinal
universe u
noncomputable section

variable {K : Type u} [Field K]

section FiniteBilinear
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

def finiteBilinearCoefficients (f : (I→K)→ₗ[K](J→K)→ₗ[K](L→K)) : (I×J×L)→K :=
  fun z=>f (Pi.basisFun K I z.1) (Pi.basisFun K J z.2.1) z.2.2

omit [Fintype L] in
theorem finiteBilinearCoefficients_injective :
    Function.Injective (finiteBilinearCoefficients (K:=K) (I:=I) (J:=J) (L:=L)) := by
  intro f g h
  apply (Pi.basisFun K I).ext
  intro i
  apply (Pi.basisFun K J).ext
  intro j
  funext k
  exact congrFun h (i,j,k)

def finiteBilinearList (f : (I→K)→ₗ[K](J→K)→ₗ[K](L→K)) : List K :=
  List.ofFn (finiteBilinearCoefficients f ∘ (Fintype.equivFin (I×J×L)).symm)

theorem finiteBilinearList_injective :
    Function.Injective (finiteBilinearList (K:=K) (I:=I) (J:=J) (L:=L)) := by
  intro f g h
  apply finiteBilinearCoefficients_injective
  let e := Fintype.equivFin (I×J×L)
  have he := List.ofFn_injective h
  funext x
  have hx := congrFun he (e x)
  change finiteBilinearCoefficients f (e.symm (e x))=finiteBilinearCoefficients g (e.symm (e x)) at hx
  rwa [Equiv.symm_apply_apply] at hx

end FiniteBilinear

section CoreCatalogue
variable {P W Z : Type u} [AddCommGroup P] [Module K P]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

theorem MixedForms.eq_of_equal_components {M N : MixedForms K P W Z}
    (hb : M.bracket=N.bracket) (hl : M.left=N.left) (hr : M.right=N.right) : M=N := by
  cases M
  cases N
  cases hb
  cases hl
  cases hr
  rfl

abbrev CubicCoreDimension := ULift.{u} (ℕ×ℕ×ℕ)

abbrev IndexedCubicCore (K : Type u) [Field K] (n : CubicCoreDimension.{u}) :=
  MixedForms K (Fin n.down.1→K) (Fin n.down.2.1→K) (Fin n.down.2.2→K)

abbrev CubicCoreCatalogue (K : Type u) [Field K] :=
  Σ n : CubicCoreDimension.{u}, IndexedCubicCore K n

def cubicCoreCells {n : CubicCoreDimension.{u}} (C : IndexedCubicCore K n) :
    List K×(List K×List K) :=
  (finiteBilinearList C.bracket,finiteBilinearList C.left,finiteBilinearList C.right)

theorem cubicCoreCells_injective {n : CubicCoreDimension.{u}} :
    Function.Injective (@cubicCoreCells K _ n) := by
  intro f g h
  exact MixedForms.eq_of_equal_components
    (finiteBilinearList_injective (congrArg Prod.fst h))
    (finiteBilinearList_injective (congrArg (fun q=>q.2.1) h))
    (finiteBilinearList_injective (congrArg (fun q=>q.2.2) h))

def cubicCoreCatalogueCells (C : CubicCoreCatalogue K) : CubicCoreDimension.{u}×(List K×List K×List K) :=
  (C.1,cubicCoreCells C.2)

theorem cubicCoreCatalogueCells_injective : Function.Injective (@cubicCoreCatalogueCells K _) := by
  rintro ⟨n,C⟩ ⟨m,D⟩ h
  have hn : n=m := congrArg Prod.fst h
  subst m
  congr 1
  exact cubicCoreCells_injective (congrArg Prod.snd h)

theorem cubicCoreCatalogue_card {a : Cardinal.{u}} (ha : ℵ₀≤a) (hK : Cardinal.mk K≤a) :
    Cardinal.mk (CubicCoreCatalogue K)≤a := by
  apply (Cardinal.mk_le_of_injective cubicCoreCatalogueCells_injective).trans
  have hd : Cardinal.mk CubicCoreDimension.{u}≤a := by
    exact (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans ha
  have hL : Cardinal.mk (List K)≤a := (Cardinal.mk_list_le_max K).trans (max_le ha hK)
  exact slot_card_pair ha hd (slot_card_pair ha hL (slot_card_pair ha hL hL))

end CoreCatalogue

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.cubicCoreCatalogue_card


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Classical Cardinal
noncomputable section

variable {K : Type u} [Field K]
variable {P W Z : Type u} [AddCommGroup P] [Module K P]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
variable {P' W' Z' : Type u} [AddCommGroup P'] [Module K P']
  [AddCommGroup W'] [Module K W'] [AddCommGroup Z'] [Module K Z']

namespace MixedForms
variable (M : MixedForms K P W Z) (e : P≃ₗ[K]P') (w : W≃ₗ[K]W') (z : Z≃ₗ[K]Z')

def reframeBracket : P'→ₗ[K]P'→ₗ[K]W' :=
  (M.bracket.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ w.toLinearMap

def reframeLeft : P'→ₗ[K]W'→ₗ[K]Z' :=
  (M.left.compl₁₂ e.symm.toLinearMap w.symm.toLinearMap).compr₂ z.toLinearMap

def reframeRight : W'→ₗ[K]P'→ₗ[K]Z' :=
  (M.right.compl₁₂ w.symm.toLinearMap e.symm.toLinearMap).compr₂ z.toLinearMap

theorem reframeBracket_read (x y : P) :
    M.reframeBracket e w (e x) (e y)=w (M.bracket x y) := by
  change w (M.bracket (e.symm (e x)) (e.symm (e y)))=_
  simp only [LinearEquiv.symm_apply_apply]

theorem reframeLeft_read (x : P) (v : W) :
    M.reframeLeft e w z (e x) (w v)=z (M.left x v) := by
  change z (M.left (e.symm (e x)) (w.symm (w v)))=_
  simp only [LinearEquiv.symm_apply_apply]

theorem reframeRight_read (v : W) (x : P) :
    M.reframeRight e w z (w v) (e x)=z (M.right v x) := by
  change z (M.right (w.symm (w v)) (e.symm (e x)))=_
  simp only [LinearEquiv.symm_apply_apply]

def reframe : MixedForms K P' W' Z' where
  bracket := M.reframeBracket e w
  left := M.reframeLeft e w z
  right := M.reframeRight e w z
  spans := by
    let Q := Submodule.span K (Set.range (fun p : P'×P'=>M.reframeBracket e w p.1 p.2))
    have hle : Submodule.span K (Set.range (fun p : P×P=>M.bracket p.1 p.2))≤Q.comap w.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,y⟩,rfl⟩
      change w (M.bracket x y)∈Q
      rw [←M.reframeBracket_read e w x y]
      exact Submodule.subset_span ⟨(e x,e y),rfl⟩
    apply top_unique
    intro v _
    obtain ⟨v,rfl⟩ := w.surjective v
    rw [M.spans] at hle
    exact hle Submodule.mem_top
  detects := by
    intro v hl hr
    obtain ⟨v,rfl⟩ := w.surjective v
    have hz (a : Z) (ha : z a=0) : a=0 := z.injective (by simpa using ha)
    have hv : v=0 := M.detects v
      (fun x=>hz _ ((M.reframeLeft_read e w z x v).symm.trans (hl (e x))))
      (fun x=>hz _ ((M.reframeRight_read e w z v x).symm.trans (hr (e x))))
    rw [hv,map_zero]

theorem reframe_assoc (h : M.AssociativeCore) : (M.reframe e w z).AssociativeCore := by
  intro x y v
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨v,rfl⟩ := e.surjective v
  change M.reframeRight e w z (M.reframeBracket e w (e x) (e y)) (e v) =
    M.reframeLeft e w z (e x) (M.reframeBracket e w (e y) (e v))
  rw [M.reframeBracket_read,M.reframeBracket_read,M.reframeRight_read,M.reframeLeft_read,h]

theorem reframe_lie (h : M.LieCore) : (M.reframe e w z).LieCore := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    change M.reframeBracket e w (e x) (e x)=0
    rw [M.reframeBracket_read,h.1,map_zero]
  · intro x v
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := w.surjective v
    change M.reframeLeft e w z (e x) (w v)= -M.reframeRight e w z (w v) (e x)
    rw [M.reframeLeft_read,M.reframeRight_read,h.2.1,map_neg]
  · intro x y v
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨v,rfl⟩ := e.surjective v
    change M.reframeLeft e w z (e x) (M.reframeBracket e w (e y) (e v)) =
      M.reframeRight e w z (M.reframeBracket e w (e x) (e y)) (e v) +
        M.reframeLeft e w z (e y) (M.reframeBracket e w (e x) (e v))
    rw [M.reframeBracket_read,M.reframeBracket_read,M.reframeBracket_read,
      M.reframeLeft_read,M.reframeRight_read,M.reframeLeft_read,h.2.2,map_add]

def finiteFrameDimensions [FiniteDimensional K P] [FiniteDimensional K W] [FiniteDimensional K Z]
    (_M : MixedForms K P W Z) : CubicCoreDimension.{u} :=
  ⟨finrank K P,finrank K W,finrank K Z⟩

def finiteFrame [FiniteDimensional K P] [FiniteDimensional K W] [FiniteDimensional K Z] :
    IndexedCubicCore K M.finiteFrameDimensions :=
  M.reframe (Module.finBasis K P).equivFun (Module.finBasis K W).equivFun (Module.finBasis K Z).equivFun

theorem finiteFrame_assoc [FiniteDimensional K P] [FiniteDimensional K W] [FiniteDimensional K Z]
    (h : M.AssociativeCore) : M.finiteFrame.AssociativeCore :=
  M.reframe_assoc _ _ _ h

theorem finiteFrame_lie [FiniteDimensional K P] [FiniteDimensional K W] [FiniteDimensional K Z]
    (h : M.LieCore) : M.finiteFrame.LieCore :=
  M.reframe_lie _ _ _ h

end MixedForms

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.finiteFrame_assoc
#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.finiteFrame_lie


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open scoped Cardinal Classical
open IU.Root.Packing
noncomputable section

section CardinalPacking
variable {a b δ : Cardinal.{u}} {E : Type u} [Nonempty E]

theorem active_middle_pack_palette (ha : ℵ₀≤a) (hab : a≤b)
    (hδ : δ≤a) (haδ : a≤2^δ) (hpow : b^δ=b)
    (hE : Cardinal.mk E≤a) (q : Cardinal.{u}) :
    ArrayCover 2 a b Bitslot.{u} q → ArrayCover 2 a b E q := by
  have hsize : Cardinal.mk (Slot δ → Bitslot.{u}) = (2 : Cardinal.{u}) ^ δ := by
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
    have he : Cardinal.mk (Bitslot.{u})=2 := by simp
    rw [he]
  let enc : E ↪ (Slot δ → Bitslot.{u}) :=
    Classical.choice ((Cardinal.le_def _ _).mp ((hE.trans haδ).trans_eq hsize.symm))
  exact bitPacking_upper (0:Fin 2) ha (ha.trans hab) hδ hpow enc q

end CardinalPacking

variable {a b : Cardinal.{u}} {E I : Type u} [AddCommGroup E]

abbrev CentralTableLabel (a b : Cardinal.{u}) := Slot a × (Slot b × Slot b)

theorem centralTableLabel_card (ha : ℵ₀≤a) (hab : a≤b) :
    Cardinal.mk (CentralTableLabel a b)≤b := by
  have hb := ha.trans hab
  exact slot_card_pair hb ((Cardinal.mk_ord_toType a).trans_le hab)
    (slot_card_pair hb (Cardinal.mk_ord_toType b).le (Cardinal.mk_ord_toType b).le)

def readCentralTable (H : Array 2 b E) (x y : CentralTableLabel a b) : E :=
  H ![x.2.1,y.2.2]

def centralLabelPosition (x : Slot a) : Ordinal.{u} :=
  (Ordinal.ToType.toOrd x).val

theorem centralLabelPosition_injective : Function.Injective (@centralLabelPosition a) :=
  fun _ _ h=>(Ordinal.ToType.mk (o:=a.ord)).symm.injective (Subtype.ext h)

def readAlternatingCentralTable (H : Array 2 b E) (x y : CentralTableLabel a b) : E :=
  if centralLabelPosition x.1 < centralLabelPosition y.1 then readCentralTable H x y
  else if centralLabelPosition y.1 < centralLabelPosition x.1 then -readCentralTable H y x else 0

theorem readAlternatingCentralTable_alt (H : Array 2 b E) (x : CentralTableLabel a b) :
    readAlternatingCentralTable H x x=0 := by simp [readAlternatingCentralTable]

theorem readAlternatingCentralTable_skew (H : Array 2 b E) (x y : CentralTableLabel a b) :
    readAlternatingCentralTable H x y= -readAlternatingCentralTable H y x := by
  rcases lt_trichotomy (centralLabelPosition x.1) (centralLabelPosition y.1) with h|h|h
  · simp [readAlternatingCentralTable,h,not_lt.mpr h.le]
  · simp [readAlternatingCentralTable,h]
  · simp [readAlternatingCentralTable,h,not_lt.mpr h.le]

def centralTableRequest (j : I ↪ Slot a) (g : I→I→E) : Array 2 a E :=
  fun v=>if h : ∃ x,j x=v 0 then
    if hx : ∃ y,j y=v 1 then g h.choose hx.choose else 0 else 0

theorem centralTableRequest_read (j : I ↪ Slot a) (g : I→I→E) (x y : I) :
    centralTableRequest j g ![j x,j y]=g x y := by
  have h : ∃ z,j z=(![j x,j y] : Fin 2→Slot a) 0 := ⟨x,rfl⟩
  have k : ∃ z,j z=(![j x,j y] : Fin 2→Slot a) 1 := ⟨y,rfl⟩
  have h' : h.choose=x := j.injective h.choose_spec
  have k' : k.choose=y := j.injective k.choose_spec
  rw [centralTableRequest,dite_eq_left h,dite_eq_left k,h',k']

def centralTaggedLabels (j : I↪Slot a) (l : Fin 2→Slot a→Slot b) :
    I↪CentralTableLabel a b where
  toFun x := ⟨j x,l 0 (j x),l 1 (j x)⟩
  inj' _ _ h := j.injective (congrArg Prod.fst h)

theorem centralTaggedLabels_read (j : I↪Slot a) (g : I→I→E) (H : Array 2 b E)
    (l : Fin 2→Slot a→Slot b)
    (hl : ∀ v,H (fun i=>l i (v i))=centralTableRequest j g v) (x y : I) :
    readCentralTable H (centralTaggedLabels j l x) (centralTaggedLabels j l y)=g x y := by
  have he : (![l 0 (j x),l 1 (j y)] : Fin 2→Slot b) = fun i=>l i ((![j x,j y] : Fin 2→Slot a) i) := by
    funext i
    fin_cases i <;> rfl
  change H ![l 0 (j x),l 1 (j y)]=_
  rw [he,hl,centralTableRequest_read]

theorem centralTaggedLabels_alternatingRead (j : I↪Slot a) (g : I→I→E) (H : Array 2 b E)
    (l : Fin 2→Slot a→Slot b)
    (hl : ∀ v,H (fun i=>l i (v i))=centralTableRequest j g v)
    (halt : ∀ x,g x x=0) (hskew : ∀ x y,g x y= -g y x) (x y : I) :
    readAlternatingCentralTable H (centralTaggedLabels j l x) (centralTaggedLabels j l y)=g x y := by
  change (if centralLabelPosition (j x) < centralLabelPosition (j y) then _
    else if centralLabelPosition (j y) < centralLabelPosition (j x) then _ else 0)=g x y
  rcases lt_trichotomy (centralLabelPosition (j x)) (centralLabelPosition (j y)) with h|h|h
  · rw [ite_eq_left h,centralTaggedLabels_read j g H l hl]
  · have hxy : x=y := j.injective (centralLabelPosition_injective h)
    subst y
    simp [halt]
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,centralTaggedLabels_read j g H l hl,←hskew]

theorem centralDecoderFamily_from_cover (Hc : ArrayCover 2 a b E q) :
    ∃ S : Set (Array 2 b E),Cardinal.mk S≤q ∧
      ∀ (_j : I↪Slot a) (g : I→I→E),
        ∃ H∈S, ∃ z : I ↪ CentralTableLabel a b,
          (∀ x y,readCentralTable H (z x) (z y)=g x y) ∧
          ((∀ x,g x x=0) → (∀ x y,g x y = -g y x) →
            ∀ x y,readAlternatingCentralTable H (z x) (z y)=g x y) := by
  obtain ⟨S,hS,hCover⟩ := Hc
  refine ⟨S,hS,?_⟩
  intro j g
  obtain ⟨H,hH,l,hl⟩ := hCover (centralTableRequest j g)
  exact ⟨H,hH,centralTaggedLabels j l,centralTaggedLabels_read j g H l hl,
    centralTaggedLabels_alternatingRead j g H l hl⟩

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.active_middle_pack_palette
#print axioms InvariantsUniversality.ActiveMiddle.centralDecoderFamily_from_cover


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Cardinal Classical
noncomputable section

variable {K V E I L : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E]

def liftCentralEntries (g : L→L→E) : (L→₀K)→ₗ[K](L→₀K)→ₗ[K]E :=
  Finsupp.linearCombination K (fun x=>Finsupp.linearCombination K (g x))

theorem liftCentralEntries_single (g : L→L→E) (x y : L) (r s : K) :
    liftCentralEntries g (Finsupp.single x r) (Finsupp.single y s)=r • (s • g x y) := by
  simp only [liftCentralEntries,Finsupp.linearCombination_single,LinearMap.smul_apply]

theorem liftCentralEntries_skew (g : L→L→E) (hg : ∀ x y,g x y= -g y x) :
    ∀ x y,liftCentralEntries (K:=K) g x y= -(liftCentralEntries (K:=K) g y x) := by
  let B := Finsupp.basisSingleOne (R:=K) (ι:=L)
  have he : liftCentralEntries (K:=K) g = -(liftCentralEntries g).flip := by
    apply B.ext
    intro x
    apply B.ext
    intro y
    change liftCentralEntries g (Finsupp.single x 1) (Finsupp.single y 1) =
      -(liftCentralEntries g (Finsupp.single y 1) (Finsupp.single x 1))
    simp only [liftCentralEntries_single,one_smul]
    exact hg x y
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

theorem liftCentralEntries_alt (g : L→L→E) (hd : ∀ x,g x x=0) (hs : ∀ x y,g x y= -g y x) :
    ∀ x,liftCentralEntries (K:=K) g x x=0 := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,hx,hy,zero_add,add_zero]
    rw [liftCentralEntries_skew g hs x y,add_neg_cancel]
  | single x a => rw [liftCentralEntries_single,hd,smul_zero,smul_zero]

def taggedBasisMap (B : Basis I K V) (j : I↪L) : V→ₗ[K](L→₀K) :=
  (Finsupp.lmapDomain K K j).comp B.repr.toLinearMap

theorem taggedBasisMap_injective (B : Basis I K V) (j : I↪L) : Function.Injective (taggedBasisMap B j) :=
  (Finsupp.mapDomain_injective j.injective).comp B.repr.injective

theorem taggedBasisMap_read (B : Basis I K V) (j : I↪L) (i : I) :
    taggedBasisMap B j (B i)=Finsupp.single (j i) 1 := by
  simp only [taggedBasisMap,LinearMap.comp_apply,LinearEquiv.coe_coe,Basis.repr_self,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

theorem taggedBasisMap_algebra_read (B : Basis I K V) (j : I↪L) (F : V→ₗ[K]V→ₗ[K]E)
    (g : L→L→E) (h : ∀ i k,g (j i) (j k)=F (B i) (B k)) :
    ∀ x y,liftCentralEntries g (taggedBasisMap B j x) (taggedBasisMap B j y)=F x y := by
  have ht : (liftCentralEntries g).compl₁₂ (taggedBasisMap B j) (taggedBasisMap B j)=F := by
    apply B.ext
    intro i
    apply B.ext
    intro k
    change liftCentralEntries g (taggedBasisMap B j (B i)) (taggedBasisMap B j (B k)) = _
    rw [taggedBasisMap_read,taggedBasisMap_read,liftCentralEntries_single,one_smul,one_smul]
    exact h i k
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun ht x) y

variable {a b : Cardinal.{u}}

theorem activeMiddle_finsupp_card_le (ha : ℵ₀≤a) (hI : Cardinal.mk I≤a) (hK : Cardinal.mk K≤a) :
    Cardinal.mk (I→₀K)≤a := by
  let e : I↪Slot a := Classical.choice ((Cardinal.le_def _ _).mp (hI.trans_eq (Cardinal.mk_ord_toType a).symm))
  have hInf : Infinite (Slot a) := Cardinal.aleph0_le_mk_iff.mp (ha.trans_eq (Cardinal.mk_ord_toType a).symm)
  apply (Cardinal.mk_le_of_injective (Finsupp.mapDomain_injective (M:=K) e.injective)).trans
  rw [Cardinal.mk_finsupp_of_infinite,Cardinal.mk_ord_toType]
  exact max_le le_rfl hK

theorem activeMiddle_centralCarrier_card (ha : ℵ₀≤a) (hK : Cardinal.mk K≤a) :
    Cardinal.mk (Slot a→₀K)≤a :=
  activeMiddle_finsupp_card_le ha (Cardinal.mk_ord_toType a).le hK

theorem activeMiddle_labelSpace_card (ha : ℵ₀≤a) (hab : a≤b) (hK : Cardinal.mk K≤a) :
    Cardinal.mk (CentralTableLabel a b→₀K)≤b :=
  activeMiddle_finsupp_card_le (ha.trans hab) (centralTableLabel_card ha hab) (hK.trans hab)

theorem activeMiddle_central_forms_receive (hc : ArrayCover 2 a b E q) :
    ∃ S : Set (Array 2 b E),Cardinal.mk S≤q ∧ ∀ (_B : Basis I K V) (_j : I↪Slot a) (F : V→ₗ[K]V→ₗ[K]E),
      ∃ H∈S, ∃ j : V→ₗ[K](CentralTableLabel a b→₀K),Function.Injective j ∧
        (∀ x y,liftCentralEntries (readCentralTable H) (j x) (j y)=F x y) ∧
        ((∀ x,F x x=0) → (∀ x y,F x y= -(F y x)) →
          ∀ x y,liftCentralEntries (readAlternatingCentralTable H) (j x) (j y)=F x y) := by
  obtain ⟨S,hS,h⟩ := centralDecoderFamily_from_cover (I:=I) hc
  refine ⟨S,hS,?_⟩
  intro B j F
  obtain ⟨H,hH,z,ho,ha⟩ := h j (fun x y=>F (B x) (B y))
  refine ⟨H,hH,taggedBasisMap B z,taggedBasisMap_injective B z,taggedBasisMap_algebra_read B z F _ ho,?_⟩
  intro hAlt hSkew
  exact taggedBasisMap_algebra_read B z F _ (ha (fun x=>hAlt (B x)) (fun x y=>hSkew (B x) (B y)))

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.activeMiddle_central_forms_receive
#print axioms InvariantsUniversality.ActiveMiddle.liftCentralEntries_alt


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Cardinal Classical
noncomputable section

variable {K E : Type u} [Field K] [AddCommGroup E] [Module K E]
variable {a b q : Cardinal.{u}}

/-- One receiving bank, independent of the guest carrier, basis, and form. -/
theorem activeMiddle_one_central_decoder_bank (hc : ArrayCover 2 a b E q) :
    ∃ S : Set (Array 2 b E),Cardinal.mk S≤q ∧
      ∀ (V I : Type u) [AddCommGroup V] [Module K V]
        (_B : Basis I K V) (_j : I↪Slot a) (F : V→ₗ[K]V→ₗ[K]E),
      ∃ H∈S, ∃ f : V→ₗ[K](CentralTableLabel a b→₀K),Function.Injective f ∧
        (∀ x y,liftCentralEntries (readCentralTable H) (f x) (f y)=F x y) ∧
        ((∀ x,F x x=0) → (∀ x y,F x y = -F y x) →
          ∀ x y,liftCentralEntries (readAlternatingCentralTable H) (f x) (f y)=F x y) := by
  obtain ⟨S,hS,hCover⟩ := hc
  refine ⟨S,hS,?_⟩
  intro V I _ _ B j F
  let g (i k : I) := F (B i) (B k)
  obtain ⟨H,hH,l,hl⟩ := hCover (centralTableRequest j g)
  let z := centralTaggedLabels j l
  refine ⟨H,hH,taggedBasisMap B z,taggedBasisMap_injective B z,
    taggedBasisMap_algebra_read B z F _ (centralTaggedLabels_read j g H l hl),?_⟩
  intro hAlt hSkew
  exact taggedBasisMap_algebra_read B z F _
    (centralTaggedLabels_alternatingRead j g H l hl
      (fun x=>hAlt (B x)) (fun x y=>hSkew (B x) (B y)))

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.activeMiddle_one_central_decoder_bank


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Classical Cardinal
noncomputable section

variable {K D : Type u} [Field K] [AddCommGroup D] [Module K D]

abbrev ActiveCentralFree (K : Type u) [Field K] (a : Cardinal.{u}) := Slot a→₀K
abbrev ActiveCentralCarrier (K : Type u) [Field K] (a : Cardinal.{u}) :=
  ActiveCentralFree K a × ActiveCentralFree K a

variable {a : Cardinal.{u}}

theorem activeCentralCarrier_card (ha : ℵ₀≤a) (hK : Cardinal.mk K≤a) :
    Cardinal.mk (ActiveCentralCarrier K a)≤a :=
  slot_card_pair ha (activeMiddle_centralCarrier_card ha hK) (activeMiddle_centralCarrier_card ha hK)

def reserveTopAxis (ha : ℵ₀≤a) (n : ℕ) : Fin n↪Slot a :=
  let _ : Infinite (Slot a) := Cardinal.aleph0_le_mk_iff.mp (ha.trans_eq (Cardinal.mk_ord_toType a).symm)
  ⟨fun i=>(Infinite.natEmbedding (Slot a)) i.val,
    fun _ _ h=>Fin.val_injective ((Infinite.natEmbedding (Slot a)).injective h)⟩

def reservedTopLeft (ha : ℵ₀≤a) (n : ℕ) :
    (Fin n→K)→ₗ[K]ActiveCentralFree K a :=
  (Finsupp.lmapDomain K K (reserveTopAxis ha n)).comp (Pi.basisFun K (Fin n)).repr.toLinearMap

theorem reservedTopLeft_injective (ha : ℵ₀≤a) (n : ℕ) :
    Function.Injective (reservedTopLeft (K:=K) ha n) :=
  (Finsupp.mapDomain_injective (reserveTopAxis ha n).injective).comp (Pi.basisFun K (Fin n)).repr.injective

def reservedTopInclusion (ha : ℵ₀≤a) (n : ℕ) :
    (Fin n→K)→ₗ[K]ActiveCentralCarrier K a :=
  (LinearMap.inl K (ActiveCentralFree K a) (ActiveCentralFree K a)).comp
    (reservedTopLeft ha n)

theorem reservedTopInclusion_injective (ha : ℵ₀≤a) (n : ℕ) :
    Function.Injective (reservedTopInclusion (K:=K) ha n) :=
  LinearMap.inl_injective.comp (reservedTopLeft_injective ha n)

theorem centralLinearEmbedding (hD : Cardinal.mk D≤a) :
    ∃ f : D→ₗ[K]ActiveCentralFree K a,Function.Injective f := by
  let B := Basis.ofVectorSpace K D
  have hB := (Cardinal.mk_le_of_injective B.injective).trans hD
  let j := Classical.choice ((Cardinal.le_def _ _).mp (hB.trans_eq (Cardinal.mk_ord_toType a).symm))
  exact ⟨taggedBasisMap B j,taggedBasisMap_injective B j⟩

theorem fullCentralEmbedding_extends_reserved_injection (ha : ℵ₀≤a) (hD : Cardinal.mk D≤a)
    (T : Submodule K D) {n : ℕ} (topFrame : T→ₗ[K](Fin n→K)) (hTop : Function.Injective topFrame) :
    ∃ f : D→ₗ[K]ActiveCentralCarrier K a,Function.Injective f ∧
      ∀ t : T,f t.val=reservedTopInclusion ha n (topFrame t) := by
  obtain ⟨R,hTR⟩ := T.exists_isCompl
  let E := ActiveCentralFree K a
  have hR : Cardinal.mk R≤a := (Cardinal.mk_le_of_injective Subtype.val_injective).trans hD
  obtain ⟨g,hg⟩ := centralLinearEmbedding (K:=K) hR
  let e : (T×R)≃ₗ[K]D := Submodule.prodEquivOfIsCompl T R hTR
  let z : T→ₗ[K]E := (reservedTopLeft ha n).comp topFrame
  have hz : Function.Injective z := (reservedTopLeft_injective ha n).comp hTop
  let m : (T×R)→ₗ[K](E×E) :=
    (z.comp (LinearMap.fst K T R)).prod (g.comp (LinearMap.snd K T R))
  have hm : Function.Injective m := fun x y h=>Prod.ext
    (hz (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))
  refine ⟨m.comp e.symm.toLinearMap,hm.comp e.symm.injective,?_⟩
  intro t
  have he : e (t,0)=t.val := by
    change t.val+(0:R).val=t.val
    simp
  have hr : e.symm t.val=(t,0) := by rw [←he,LinearEquiv.symm_apply_apply]
  change m (e.symm t.val)=_
  rw [hr]
  change (z t,g 0)=(z t,0)
  rw [map_zero]

theorem fullCentralEmbedding_extends_reserved (ha : ℵ₀≤a) (hD : Cardinal.mk D≤a)
    (T : Submodule K D) {n : ℕ} (topFrame : T≃ₗ[K](Fin n→K)) :
    ∃ f : D→ₗ[K]ActiveCentralCarrier K a,Function.Injective f ∧
      ∀ t : T,f t.val=reservedTopInclusion ha n (topFrame t) :=
  fullCentralEmbedding_extends_reserved_injection ha hD T topFrame.toLinearMap topFrame.injective

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.fullCentralEmbedding_extends_reserved


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K P W Z N E : Type u} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E]

namespace MixedForms
variable (M : MixedForms K P W Z) (i : Z→ₗ[K]E)

def inflatedBracket : (P×N)→ₗ[K](P×N)→ₗ[K]W :=
  M.bracket.compl₁₂ (LinearMap.fst K P N) (LinearMap.fst K P N)

def inflatedLeft : (P×N)→ₗ[K]W→ₗ[K]E :=
  (M.left.compl₁₂ (LinearMap.fst K P N) LinearMap.id).compr₂ i

def inflatedRight : W→ₗ[K](P×N)→ₗ[K]E :=
  (M.right.compl₁₂ LinearMap.id (LinearMap.fst K P N)).compr₂ i

theorem inflatedBracket_read (x y : P×N) :
    M.inflatedBracket x y=M.bracket x.1 y.1 := rfl

theorem inflatedLeft_read (x : P×N) (w : W) :
    M.inflatedLeft i x w=i (M.left x.1 w) := rfl

theorem inflatedRight_read (w : W) (x : P×N) :
    M.inflatedRight i w x=i (M.right w x.1) := rfl

def inflate (hi : Function.Injective i) : MixedForms K (P×N) W E where
  bracket := M.inflatedBracket
  left := M.inflatedLeft i
  right := M.inflatedRight i
  spans := by
    apply top_unique
    rw [←M.spans]
    apply Submodule.span_mono
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨((x,0),(y,0)),rfl⟩
  detects := by
    intro w hl hr
    apply M.detects w
    · intro x
      apply hi
      rw [map_zero]
      exact hl (x,0)
    · intro x
      apply hi
      rw [map_zero]
      exact hr (x,0)

theorem inflate_assoc (hi : Function.Injective i) (h : M.AssociativeCore) :
    (M.inflate i (N:=N) hi).AssociativeCore := by
  intro x y z
  change i (M.right (M.bracket x.1 y.1) z.1)=i (M.left x.1 (M.bracket y.1 z.1))
  rw [h]

theorem inflate_lie (hi : Function.Injective i) (h : M.LieCore) :
    (M.inflate i (N:=N) hi).LieCore := by
  refine ⟨fun x=>h.1 x.1,?_,?_⟩
  · intro x w
    change i (M.left x.1 w) = -(i (M.right w x.1))
    rw [h.2.1,map_neg]
  · intro x y z
    change i (M.left x.1 (M.bracket y.1 z.1))=i (M.right (M.bracket x.1 y.1) z.1)+i (M.left y.1 (M.bracket x.1 z.1))
    rw [h.2.2,map_add]

def inflateNoise (F : N→ₗ[K]N→ₗ[K]E) : (P×N)→ₗ[K](P×N)→ₗ[K]E :=
  F.compl₁₂ (LinearMap.snd K P N) (LinearMap.snd K P N)

theorem inflateNoise_alt (F : N→ₗ[K]N→ₗ[K]E) (hF : ∀ x,F x x=0) :
    ∀ x : P×N,inflateNoise F x x=0 := fun x=>hF x.2

theorem inflated_product_read (hi : Function.Injective i) (F : N→ₗ[K]N→ₗ[K]E)
    (x y : (P×N)×W×E) :
    (M.inflate i hi).productWith (inflateNoise F) x y =
      (0,M.bracket x.1.1 y.1.1,F x.1.2 y.1.2+i (M.left x.1.1 y.2.1)+i (M.right x.2.1 y.1.1)) := rfl

end MixedForms

section GuestEmbedding

variable {V Y D : Type u} [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]

def corePlusNoiseMap (proj : V→ₗ[K]P) (j : V→ₗ[K]N) (w : Y→ₗ[K]W) (d : D→ₗ[K]E) :
    (V×Y×D)→ₗ[K]((P×N)×W×E) :=
  ((proj.prod j).comp (LinearMap.fst K V (Y×D))).prod
    ((w.prodMap d).comp (LinearMap.snd K V (Y×D)))

theorem corePlusNoiseMap_read (proj : V→ₗ[K]P) (j : V→ₗ[K]N) (w : Y→ₗ[K]W) (d : D→ₗ[K]E)
    (x : V×Y×D) : corePlusNoiseMap proj j w d x=((proj x.1,j x.1),w x.2.1,d x.2.2) := rfl

theorem corePlusNoiseMap_injective (proj : V→ₗ[K]P) (j : V→ₗ[K]N) (w : Y→ₗ[K]W) (d : D→ₗ[K]E)
    (hj : Function.Injective j) (hw : Function.Injective w) (hd : Function.Injective d) :
    Function.Injective (corePlusNoiseMap proj j w d) := by
  intro x y h
  exact Prod.ext (hj (congrArg (fun a=>a.1.2) h))
    (Prod.ext (hw (congrArg (fun a=>a.2.1) h)) (hd (congrArg (fun a=>a.2.2) h)))

theorem corePlusNoiseMap_intertwines (M : MixedForms K V Y D) (C : MixedForms K P W Z)
    (i : Z→ₗ[K]E) (hi : Function.Injective i)
    (F : V→ₗ[K]V→ₗ[K]D) (G : N→ₗ[K]N→ₗ[K]E)
    (proj : V→ₗ[K]P) (j : V→ₗ[K]N) (w : Y→ₗ[K]W) (d : D→ₗ[K]E)
    (hb : ∀ x y,w (M.bracket x y)=C.bracket (proj x) (proj y))
    (hl : ∀ x u,d (M.left x u)=i (C.left (proj x) (w u)))
    (hr : ∀ u x,d (M.right u x)=i (C.right (w u) (proj x)))
    (hg : ∀ x y,d (F x y)=G (j x) (j y))
    (x y : V×Y×D) :
    corePlusNoiseMap proj j w d (M.productWith F x y) =
      (C.inflate i hi).productWith (MixedForms.inflateNoise G) (corePlusNoiseMap proj j w d x)
        (corePlusNoiseMap proj j w d y) := by
  rw [C.inflated_product_read i hi G,M.productWith_apply,corePlusNoiseMap_read,corePlusNoiseMap_read,
    corePlusNoiseMap_read]
  simp only [map_zero,map_add]
  rw [hb,hl,hr,hg]
  rfl

end GuestEmbedding

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.corePlusNoiseMap_intertwines


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Classical Cardinal
noncomputable section

variable {K : Type u} [Field K]
variable {a b : Cardinal.{u}}

abbrev ActiveNoise (K : Type u) [Field K] (a b : Cardinal.{u}) :=
  CentralTableLabel a b→₀K

def CentralBankReads (K : Type u) [Field K] (a b : Cardinal.{u})
    (S : Set (Array 2 b (ActiveCentralCarrier K a))) : Prop :=
  ∀ (V I : Type u) [AddCommGroup V] [Module K V]
      (_B : Basis I K V) (_j : I↪Slot a) (F : V→ₗ[K]V→ₗ[K]ActiveCentralCarrier K a),
    ∃ H∈S, ∃ f : V→ₗ[K]ActiveNoise K a b,Function.Injective f ∧
      (∀ x y,liftCentralEntries (readCentralTable H) (f x) (f y)=F x y) ∧
      ((∀ x,F x x=0) → (∀ x y,F x y= -F y x) →
        ∀ x y,liftCentralEntries (readAlternatingCentralTable H) (f x) (f y)=F x y)

theorem centralBank_of_binary (ha : ℵ₀≤a) (hab : a≤b) {δ q : Cardinal.{u}}
    (hδ : δ≤a) (haδ : a≤2^δ) (hpow : b^δ=b) (hK : Cardinal.mk K≤a)
    (h : ArrayCover 2 a b Bitslot.{u} q) :
    ∃ S : Set (Array 2 b (ActiveCentralCarrier K a)),Cardinal.mk S≤q ∧ CentralBankReads K a b S :=
  activeMiddle_one_central_decoder_bank
    (active_middle_pack_palette ha hab hδ haδ hpow (activeCentralCarrier_card ha hK) q h)

abbrev ActiveProfileHost (K : Type u) [Field K] (a b : Cardinal.{u}) (n : CubicCoreDimension.{u}) :=
  ((Fin n.down.1→K) × ActiveNoise K a b) × (Fin n.down.2.1→K) × ActiveCentralCarrier K a

def activeProfileHostForms (ha : ℵ₀≤a) (b : Cardinal.{u}) {n : CubicCoreDimension.{u}}
    (C : IndexedCubicCore K n) :
    MixedForms K ((Fin n.down.1→K) × ActiveNoise K a b) (Fin n.down.2.1→K) (ActiveCentralCarrier K a) :=
  C.inflate (reservedTopInclusion ha n.down.2.2) (reservedTopInclusion_injective ha n.down.2.2)

def activeDecoderProduct (ha : ℵ₀≤a) {n : CubicCoreDimension.{u}}
    (C : IndexedCubicCore K n) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie : Bool) :
    ActiveProfileHost K a b n →ₗ[K] ActiveProfileHost K a b n →ₗ[K] ActiveProfileHost K a b n :=
  (activeProfileHostForms ha b C).productWith
    (MixedForms.inflateNoise (liftCentralEntries
      (if isLie then readAlternatingCentralTable H else readCentralTable H)))

theorem activeProfileHost_card (ha : ℵ₀≤a) (hab : a≤b) (hK : Cardinal.mk K≤a)
    (n : CubicCoreDimension.{u}) :
    Cardinal.mk (ActiveProfileHost K a b n)≤b := by
  have hb := ha.trans hab
  have hpow (k : ℕ) : Cardinal.mk (Fin k→K)≤b := by
    rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast]
    exact (Cardinal.power_le_power_right (hK.trans hab)).trans (Cardinal.power_nat_le hb)
  exact slot_card_pair hb (slot_card_pair hb (hpow _) (activeMiddle_labelSpace_card ha hab hK))
    (slot_card_pair hb (hpow _) ((activeCentralCarrier_card ha hK).trans hab))

theorem activeDecoderProduct_assoc (ha : ℵ₀≤a) {n : CubicCoreDimension.{u}}
    (C : IndexedCubicCore K n) (H : Array 2 b (ActiveCentralCarrier K a)) (h : C.AssociativeCore) :
    AssociativeLaw (activeDecoderProduct ha C H false) :=
  (activeProfileHostForms ha b C).productWith_associative _
    (C.inflate_assoc _ (reservedTopInclusion_injective ha n.down.2.2) h)

theorem activeDecoderProduct_lie (ha : ℵ₀≤a) {n : CubicCoreDimension.{u}}
    (C : IndexedCubicCore K n) (H : Array 2 b (ActiveCentralCarrier K a)) (h : C.LieCore) :
    LieLaw (activeDecoderProduct ha C H true) := by
  apply (activeProfileHostForms ha b C).productWith_lie _
    (C.inflate_lie _ (reservedTopInclusion_injective ha n.down.2.2) h)
  apply MixedForms.inflateNoise_alt
  exact liftCentralEntries_alt (readAlternatingCentralTable H)
    (readAlternatingCentralTable_alt H) (readAlternatingCentralTable_skew H)

theorem activeDecoderProduct_fourth (ha : ℵ₀≤a) {n : CubicCoreDimension.{u}}
    (C : IndexedCubicCore K n) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie : Bool) :
    FourthZero (activeDecoderProduct ha C H isLie) :=
  (activeProfileHostForms ha b C).productWith_fourth _

section FiniteCore

variable {V W D : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

theorem finiteCore_receiver (ha : ℵ₀≤a) (S : Set (Array 2 b (ActiveCentralCarrier K a)))
    (hs : CentralBankReads K a b S)
    (M : MixedForms K V W D) (T : M.NullCut) [FiniteDimensional K W] [FiniteDimensional K M.thirdOutput]
    (hV : Cardinal.mk V≤a) (hD : Cardinal.mk D≤a)
    (F : V→ₗ[K]V→ₗ[K]D) (isLie : Bool)
    (hLaw : if isLie then M.LieCore else M.AssociativeCore)
    (hF : isLie=true → (∀ x,F x x=0) ∧ ∀ x y,F x y= -F y x) :
    ∃ n : CubicCoreDimension.{u},∃ C : IndexedCubicCore K n,∃ H∈S,
      (if isLie then C.LieCore else C.AssociativeCore) ∧
      ∃ f : (V×W×D)→ₗ[K]ActiveProfileHost K a b n,Function.Injective f ∧
        ∀ x y,f (M.productWith F x y)=activeDecoderProduct ha C H isLie (f x) (f y) := by
  let _ : FiniteDimensional K (V ⧸ T.kernel) := T.finite
  let C₀ := T.quotientForms
  let eV := (Module.finBasis K (V ⧸ T.kernel)).equivFun
  let eW := (Module.finBasis K W).equivFun
  let eD := (Module.finBasis K M.thirdOutput).equivFun
  let n := C₀.finiteFrameDimensions
  let C : IndexedCubicCore K n := C₀.finiteFrame
  obtain ⟨d,hd,hDread⟩ := fullCentralEmbedding_extends_reserved ha hD M.thirdOutput eD
  let B := Basis.ofVectorSpace K V
  let jV := Classical.choice ((Cardinal.le_def _ _).mp (((Cardinal.mk_le_of_injective B.injective).trans hV).trans_eq
    (Cardinal.mk_ord_toType a).symm))
  obtain ⟨H,hH,j,hj,hg,hgLie⟩ := hs V _ B jV (F.compr₂ d)
  let G : ActiveNoise K a b→ₗ[K]ActiveNoise K a b→ₗ[K]ActiveCentralCarrier K a :=
    liftCentralEntries (if isLie then readAlternatingCentralTable H else readCentralTable H)
  have hG (x y : V) : d (F x y)=G (j x) (j y) := by
    cases isLie
    · exact (hg x y).symm
    · obtain ⟨ha,hs⟩ := hF rfl
      exact (hgLie (fun x=>by simp [LinearMap.compr₂_apply,ha])
        (fun x y=>by rw [LinearMap.compr₂_apply,LinearMap.compr₂_apply,hs x y,map_neg]) x y).symm
  have hL : if isLie then C.LieCore else C.AssociativeCore := by
    cases isLie with
    | false => exact C₀.finiteFrame_assoc (T.quotientForms_assoc hLaw)
    | true => exact C₀.finiteFrame_lie (T.quotientForms_lie hLaw)
  let pV := eV.toLinearMap.comp T.kernel.mkQ
  let i := reservedTopInclusion (K:=K) ha n.down.2.2
  have hb (x y : V) : eW (M.bracket x y)=C.bracket (pV x) (pV y) := by
    have hh := C₀.reframeBracket_read eV eW (T.kernel.mkQ x) (T.kernel.mkQ y)
    change C.bracket (pV x) (pV y)=eW (T.bracketOnCut (T.kernel.mkQ x) (T.kernel.mkQ y)) at hh
    exact (hh.trans (congrArg eW (T.bracketOnCut_read x y))).symm
  have hl (x : V) (w : W) : d (M.left x w)=i (C.left (pV x) (eW w)) := by
    have hh := C₀.reframeLeft_read eV eW eD (T.kernel.mkQ x) w
    change C.left (pV x) (eW w)=eD (T.leftOnCut (T.kernel.mkQ x) w) at hh
    rw [hh]
    have e := hDread (T.leftOnCut (T.kernel.mkQ x) w)
    rw [T.leftOnCut_read] at e
    exact e
  have hr (w : W) (x : V) : d (M.right w x)=i (C.right (eW w) (pV x)) := by
    have hh := C₀.reframeRight_read eV eW eD w (T.kernel.mkQ x)
    change C.right (eW w) (pV x)=eD (T.rightOnCut w (T.kernel.mkQ x)) at hh
    rw [hh]
    have e := hDread (T.rightOnCut w (T.kernel.mkQ x))
    rw [T.rightOnCut_read] at e
    exact e
  refine ⟨n,C,H,hH,hL,corePlusNoiseMap pV j eW.toLinearMap d,
    corePlusNoiseMap_injective pV j eW.toLinearMap d hj eW.injective hd,?_⟩
  exact corePlusNoiseMap_intertwines M C i (reservedTopInclusion_injective ha n.down.2.2)
    F G pV j eW.toLinearMap d hb hl hr hG

end FiniteCore

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.finiteCore_receiver
#print axioms InvariantsUniversality.ActiveMiddle.activeProfileHost_card


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Classical Cardinal
noncomputable section

variable {K I : Type u} [Field K]
variable {D : I→Type u} [∀ i,AddCommGroup (D i)] [∀ i,Module K (D i)]

def indexedSparsePointwise (p : ∀ i,D i→ₗ[K]D i→ₗ[K]D i) (x y : Π₀ i,D i) : Π₀ i,D i :=
  DFinsupp.zipWith (fun i a b=>p i a b) (fun _=>by rw [map_zero]) x y

theorem indexedSparsePointwise_read (p : ∀ i,D i→ₗ[K]D i→ₗ[K]D i) (x y : Π₀ i,D i) (i : I) :
    indexedSparsePointwise p x y i=p i (x i) (y i) :=
  DFinsupp.zipWith_apply _ _ _ _ _

def indexedSparseProduct (p : ∀ i,D i→ₗ[K]D i→ₗ[K]D i) :
    (Π₀ i,D i)→ₗ[K](Π₀ i,D i)→ₗ[K](Π₀ i,D i) where
  toFun x :=
    { toFun := indexedSparsePointwise p x
      map_add' := by
        intro y z
        apply DFinsupp.ext
        intro i
        simp only [indexedSparsePointwise_read,DFinsupp.add_apply,map_add]
      map_smul' := by
        intro c y
        apply DFinsupp.ext
        intro i
        simp only [indexedSparsePointwise_read,DFinsupp.smul_apply,map_smul,RingHom.id_apply] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply DFinsupp.ext
    intro i
    change indexedSparsePointwise p (x+y) z i = (indexedSparsePointwise p x z+indexedSparsePointwise p y z) i
    simp only [indexedSparsePointwise_read,DFinsupp.add_apply,map_add,LinearMap.add_apply]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    apply DFinsupp.ext
    intro i
    change indexedSparsePointwise p (c • x) z i = (c • indexedSparsePointwise p x z) i
    simp only [indexedSparsePointwise_read,DFinsupp.smul_apply,map_smul,LinearMap.smul_apply]

theorem indexedSparseProduct_read (p : ∀ i,D i→ₗ[K]D i→ₗ[K]D i) (x y : Π₀ i,D i) (i : I) :
    indexedSparseProduct p x y i=p i (x i) (y i) :=
  indexedSparsePointwise_read p x y i

theorem indexedSparse_associative (p : ∀ i,D i→ₗ[K]D i→ₗ[K]D i)
    (h : ∀ i,AssociativeLaw (p i)) : AssociativeLaw (indexedSparseProduct p) := by
  intro x y z
  apply DFinsupp.ext
  intro i
  simp only [indexedSparseProduct_read]
  exact h i _ _ _

theorem indexedSparse_lie (p : ∀ i,D i→ₗ[K]D i→ₗ[K]D i)
    (h : ∀ i,LieLaw (p i)) : LieLaw (indexedSparseProduct p) := by
  refine ⟨?_,?_⟩
  · intro x
    apply DFinsupp.ext
    intro i
    simpa only [indexedSparseProduct_read,DFinsupp.zero_apply] using (h i).1 (x i)
  · intro x y z
    apply DFinsupp.ext
    intro i
    simpa only [indexedSparseProduct_read,DFinsupp.add_apply] using (h i).2 (x i) (y i) (z i)

theorem indexedSparse_fourth (p : ∀ i,D i→ₗ[K]D i→ₗ[K]D i)
    (h : ∀ i,FourthZero (p i)) : FourthZero (indexedSparseProduct p) := by
  intro x y z w
  apply DFinsupp.ext
  intro i
  simpa only [indexedSparseProduct_read,DFinsupp.zero_apply] using h i (x i) (y i) (z i) (w i)

theorem indexedSparse_single_injective (i : I) :
    Function.Injective (DFinsupp.lsingle (R:=K) (M:=D) i) :=
  fun _ _ h=>by simpa only [DFinsupp.lsingle_apply,DFinsupp.single_eq_same] using congrArg (fun z : Π₀ j,D j=>z i) h

theorem indexedSparse_single_product (p : ∀ i,D i→ₗ[K]D i→ₗ[K]D i) (i : I) (x y : D i) :
    DFinsupp.lsingle (R:=K) (M:=D) i (p i x y)=indexedSparseProduct p (DFinsupp.lsingle (R:=K) (M:=D) i x) (DFinsupp.lsingle (R:=K) (M:=D) i y) := by
  apply DFinsupp.ext
  intro j
  by_cases h : j=i
  · subst j
    simp only [indexedSparseProduct_read,DFinsupp.lsingle_apply,DFinsupp.single_eq_same]
  · simp only [indexedSparseProduct_read,DFinsupp.lsingle_apply,DFinsupp.single_eq_of_ne h,map_zero]

section SparseCardinality
variable {I : Type u} {D : I→Type u} [∀ i,Zero (D i)]

def indexedSparseGraph (x : Π₀ i,D i) : Finset (Σ i,D i) :=
  x.support.attach.map ⟨fun i=>⟨i.val,x i.val⟩,fun _ _ h=>Subtype.ext (congrArg Sigma.fst h)⟩

theorem indexedSparseGraph_mem (x : Π₀ i,D i) (i : I) (v : D i) :
    (⟨i,v⟩ : Σ i,D i)∈indexedSparseGraph x ↔ x i=v ∧ v≠0 := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    change (⟨j.val,x j.val⟩ : Σ i,D i)=⟨i,v⟩ at hj
    have hi : j.val=i := congrArg Sigma.fst hj
    subst i
    have hv : x j.val=v := sigma_mk_injective hj
    exact ⟨hv,by rw [←hv]; exact DFinsupp.mem_support_iff.mp j.property⟩
  · rintro ⟨rfl,hx⟩
    exact Finset.mem_map.mpr ⟨⟨i,DFinsupp.mem_support_iff.mpr hx⟩,Finset.mem_attach _ _,rfl⟩

theorem indexedSparseGraph_injective : Function.Injective (indexedSparseGraph (D:=D)) := by
  intro x y h
  apply DFinsupp.ext
  intro i
  by_cases hx : x i≠0
  · have hmem := (indexedSparseGraph_mem x i (x i)).mpr ⟨rfl,hx⟩
    rw [h] at hmem
    exact ((indexedSparseGraph_mem y i _).mp hmem).1.symm
  · apply Classical.byContradiction
    intro he
    have hy : y i≠0 := fun hy=>he ((not_ne_iff.mp hx).trans hy.symm)
    have hmem := (indexedSparseGraph_mem y i (y i)).mpr ⟨rfl,hy⟩
    rw [←h] at hmem
    exact he ((indexedSparseGraph_mem x i _).mp hmem).1

theorem indexedSparse_card {b : Cardinal.{u}} (hb : ℵ₀≤b) (hI : Cardinal.mk I≤b)
    (hD : ∀ i,Cardinal.mk (D i)≤b) : Cardinal.mk (Π₀ i,D i)≤b := by
  let e (i : I) : D i↪Slot b :=
    Classical.choice ((Cardinal.le_def _ _).mp ((hD i).trans_eq (Cardinal.mk_ord_toType b).symm))
  have ej : Function.Injective (fun p : Σ i,D i=>(p.1,e p.1 p.2)) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hi : i=j := congrArg Prod.fst h
    subst j
    exact congrArg (Sigma.mk i) ((e i).injective (congrArg Prod.snd h))
  have hSigma := (Cardinal.mk_le_of_injective ej).trans (slot_card_pair hb hI (Cardinal.mk_ord_toType b).le)
  let ec : (Σ i,D i)↪Slot b :=
    Classical.choice ((Cardinal.le_def _ _).mp (hSigma.trans_eq (Cardinal.mk_ord_toType b).symm))
  let _ : Infinite (Slot b) := Cardinal.aleph0_le_mk_iff.mp (hb.trans_eq (Cardinal.mk_ord_toType b).symm)
  calc
    Cardinal.mk (Π₀ i,D i) ≤ Cardinal.mk (Finset (Σ i,D i)) :=
      Cardinal.mk_le_of_injective indexedSparseGraph_injective
    _ ≤ Cardinal.mk (Finset (Slot b)) := Cardinal.mk_le_of_injective (Finset.map_injective ec)
    _ = b := (Cardinal.mk_finset_of_infinite _).trans (Cardinal.mk_ord_toType _)

end SparseCardinality

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.indexedSparse_single_product


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Classical Cardinal
noncomputable section

variable {K : Type u} [Field K]
variable {a b : Cardinal.{u}}

abbrev LawfulCubicCore (K : Type u) [Field K] (isLie : Bool) :=
    {C : CubicCoreCatalogue K // if isLie then C.2.LieCore else C.2.AssociativeCore}

abbrev AllCubicProfileHost (K : Type u) [Field K] (a b : Cardinal.{u}) (isLie : Bool) :=
    Π₀ C : LawfulCubicCore K isLie,ActiveProfileHost K a b C.val.1

def allCubicProfileProduct (ha : ℵ₀≤a) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie : Bool) :
    AllCubicProfileHost K a b isLie→ₗ[K]AllCubicProfileHost K a b isLie→ₗ[K]AllCubicProfileHost K a b isLie :=
  indexedSparseProduct (fun C : LawfulCubicCore K isLie=>activeDecoderProduct ha C.val.2 H isLie)

theorem allCubicProfileHost_card (ha : ℵ₀≤a) (hab : a≤b) (hK : Cardinal.mk K≤a) (isLie : Bool) :
    Cardinal.mk (AllCubicProfileHost K a b isLie)≤b :=
  indexedSparse_card (ha.trans hab)
    ((Cardinal.mk_le_of_injective Subtype.val_injective).trans ((cubicCoreCatalogue_card ha hK).trans hab))
    (fun C=>activeProfileHost_card ha hab hK C.val.1)

theorem allCubicProfileProduct_law (ha : ℵ₀≤a) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie : Bool) :
    if isLie then LieLaw (K:=K) (A:=AllCubicProfileHost K a b isLie) (allCubicProfileProduct ha H isLie) else AssociativeLaw (K:=K) (A:=AllCubicProfileHost K a b isLie) (allCubicProfileProduct ha H isLie) := by
  cases isLie with
  | false => exact indexedSparse_associative _ (fun C=>activeDecoderProduct_assoc ha C.val.2 H C.property)
  | true => exact indexedSparse_lie _ (fun C=>activeDecoderProduct_lie ha C.val.2 H C.property)

theorem allCubicProfileProduct_fourth (ha : ℵ₀≤a) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie : Bool) :
    FourthZero (K:=K) (A:=AllCubicProfileHost K a b isLie) (allCubicProfileProduct ha H isLie) :=
  indexedSparse_fourth _ (fun C=>activeDecoderProduct_fourth ha C.val.2 H isLie)

theorem activeCentral_alternating_skew {V D : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup D] [Module K D] (F : V→ₗ[K]V→ₗ[K]D) (h : ∀ x,F x x=0) (x y : V) :
    F x y= -(F y x) := by
  have h0 := h (x+y)
  simp only [map_add,LinearMap.add_apply,h,zero_add,add_zero] at h0
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h0)

theorem allCubicProfile_receives_original_finite (ha : ℵ₀≤a)
    (S : Set (Array 2 b (ActiveCentralCarrier K a))) (hS : CentralBankReads K a b S)
    (isLie : Bool) {A : Type u} [AddCommGroup A] [Module K A] (p : A→ₗ[K]A→ₗ[K]A)
    (h : if isLie then LieLaw p else AssociativeLaw p) (h4 : FourthZero p)
    [FiniteDimensional K (square p ⧸ centralSquare p)] (hA : Cardinal.mk A≤a) :
    ∃ H∈S,∃ f : A→ₗ[K]AllCubicProfileHost K a b isLie,Function.Injective f ∧
      ∀ x y,f (p x y)=allCubicProfileProduct ha H isLie (f x) (f y) := by
  have hLaw : AssociativeLaw p ∨ LieLaw p := by
    cases isLie
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨T⟩ := layerSplit_exists p
  let M := T.actualMixedForms hLaw h4
  let _ : FiniteDimensional K T.middle :=
    FiniteDimensional.of_injective T.middleEquivQuotient.symm.toLinearMap T.middleEquivQuotient.symm.injective
  have hM : if isLie then M.LieCore else M.AssociativeCore := by
    cases isLie
    · exact T.actualMixedForms_assoc hLaw h4 h
    · exact (T.actualMixedForms_lie hLaw h4 h).1
  have hC : M.AssociativeCore ∨ M.LieCore := by
    cases isLie
    · exact Or.inl hM
    · exact Or.inr hM
  obtain ⟨C⟩ := M.finite_nullCut hC
  let _ : FiniteDimensional K M.thirdOutput := (M.thirdOutput_finite_bound hC).1
  have hAlt (e : isLie=true) : (∀ x,T.F x x=0) ∧ ∀ x y,T.F x y= -(T.F y x) := by
    subst isLie
    have hf := (T.actualMixedForms_lie hLaw h4 h).2
    exact ⟨hf,activeCentral_alternating_skew _ hf⟩
  have hV : Cardinal.mk T.outer≤a := (Cardinal.mk_le_of_injective Subtype.val_injective).trans hA
  have hD : Cardinal.mk T.Central≤a := (Cardinal.mk_le_of_injective T.inD_injective).trans hA
  obtain ⟨n,Q,H,hH,hQ,j,hj,hRead⟩ := finiteCore_receiver ha S hS M C hV hD T.F isLie hM hAlt
  let code : LawfulCubicCore K isLie := ⟨⟨n,Q⟩,hQ⟩
  let E (C : LawfulCubicCore K isLie) := ActiveProfileHost K a b C.val.1
  let iC : E code→ₗ[K]AllCubicProfileHost K a b isLie := DFinsupp.lsingle (R:=K) (M:=E) code
  let f : A→ₗ[K]AllCubicProfileHost K a b isLie := (iC.comp j).comp T.join.symm.toLinearMap
  have hf : Function.Injective f := by
    intro x y hxy
    have hd := congrArg (fun z : AllCubicProfileHost K a b isLie=>z code) hxy
    simp only [f,iC,LinearMap.comp_apply,LinearEquiv.coe_coe,
      DFinsupp.lsingle_apply,DFinsupp.single_eq_same] at hd
    exact T.join.symm.injective (hj hd)
  refine ⟨H,hH,f,hf,?_⟩
  intro x y
  have he : T.join.symm (p x y)=M.productWith T.F (T.join.symm x) (T.join.symm y) := by
    apply T.join.injective
    rw [LinearEquiv.apply_symm_apply,T.multiplication_intertwines hLaw h4,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  apply DFinsupp.ext
  intro k
  simp only [f,iC,LinearMap.comp_apply,LinearEquiv.coe_coe,allCubicProfileProduct,
    indexedSparseProduct_read,DFinsupp.lsingle_apply]
  rw [he,hRead]
  by_cases hk : k=code
  · subst k
    simp only [DFinsupp.single_eq_same]
    rfl
  · simp only [DFinsupp.single_eq_of_ne hk,map_zero]

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.allCubicProfile_receives_original_finite


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Cardinal Classical
noncomputable section

variable {K : Type u} [Field K]
variable {a b : Cardinal.{u}}

abbrev BinaryGuestNames (a : Cardinal.{u}) := Bitslot.{u}×Slot a
abbrev BinaryGuestCarrier (K : Type u) [Field K] (a : Cardinal.{u}) :=
  (BinaryGuestNames a→₀K)×K

def binaryGuestEntry (A : Array 2 a Bitslot.{u}) (isLie : Bool) (x y : BinaryGuestNames a) : K :=
  if x.1.down then
    if y.1.down then 0
    else if isLie then -(if (A ![y.2,x.2]).down then 1 else 0) else 0
  else if y.1.down then (if (A ![x.2,y.2]).down then 1 else 0) else 0

theorem binaryGuestEntry_alt (A : Array 2 a Bitslot.{u}) (x : BinaryGuestNames a) :
    binaryGuestEntry (K:=K) A true x x=0 := by
  cases h : x.1.down <;> simp [binaryGuestEntry,h]

theorem binaryGuestEntry_skew (A : Array 2 a Bitslot.{u}) (x y : BinaryGuestNames a) :
    binaryGuestEntry (K:=K) A true x y= -(binaryGuestEntry A true y x) := by
  cases hx : x.1.down <;> cases hy : y.1.down <;> simp [binaryGuestEntry,hx,hy]

def binaryGuestProduct (A : Array 2 a Bitslot.{u}) (isLie : Bool) :
    BinaryGuestCarrier K a→ₗ[K]BinaryGuestCarrier K a→ₗ[K]BinaryGuestCarrier K a :=
  ((liftCentralEntries (binaryGuestEntry A isLie)).compl₁₂
    (LinearMap.fst K (BinaryGuestNames a→₀K) K) (LinearMap.fst K (BinaryGuestNames a→₀K) K)).compr₂
    (LinearMap.inr K (BinaryGuestNames a→₀K) K)

theorem binaryGuestProduct_read (A : Array 2 a Bitslot.{u}) (isLie : Bool) (x y : BinaryGuestCarrier K a) :
    binaryGuestProduct A isLie x y=(0,liftCentralEntries (binaryGuestEntry A isLie) x.1 y.1) := rfl

theorem binaryGuestProduct_central (A : Array 2 a Bitslot.{u}) (isLie : Bool)
    (x y : BinaryGuestCarrier K a) (hx : x.1=0) :
    binaryGuestProduct A isLie x y=0 ∧ binaryGuestProduct A isLie y x=0 := by
  rw [binaryGuestProduct_read,binaryGuestProduct_read,hx,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

theorem binaryGuestProduct_allLaws (A : Array 2 a Bitslot.{u}) (isLie : Bool) :
    AssociativeLaw (binaryGuestProduct (K:=K) A isLie) ∧
    (isLie=true → LieLaw (binaryGuestProduct (K:=K) A isLie)) ∧
    FourthZero (binaryGuestProduct (K:=K) A isLie) := by
  let p := binaryGuestProduct (K:=K) A isLie
  have h₃ (x y z : BinaryGuestCarrier K a) : p (p x y) z=0 ∧ p z (p x y)=0 :=
    binaryGuestProduct_central A isLie (p x y) z (by rw [binaryGuestProduct_read])
  refine ⟨?_,?_,?_⟩
  · intro x y z
    exact (h₃ x y z).1.trans (h₃ y z x).2.symm
  · intro h
    subst isLie
    refine ⟨?_,?_⟩
    · intro x
      rw [binaryGuestProduct_read,liftCentralEntries_alt _ (binaryGuestEntry_alt A) (binaryGuestEntry_skew A)]
      rfl
    · intro x y z
      rw [(h₃ y z x).2,(h₃ x y z).1,(h₃ x z y).2,zero_add]
  · intro w x y z
    rw [(h₃ w x y).1,map_zero,LinearMap.zero_apply]

theorem binaryGuestProduct_allSquareCentral (A : Array 2 a Bitslot.{u}) (isLie : Bool) :
    centralSquare (binaryGuestProduct (K:=K) A isLie)=⊤ := by
  let p := binaryGuestProduct (K:=K) A isLie
  have hh : square p ≤ LinearMap.ker (LinearMap.fst K (BinaryGuestNames a→₀K) K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change (p x y).1=0
    rw [binaryGuestProduct_read]
  apply top_unique
  intro u _
  change u.val∈annihilator p
  intro v
  exact binaryGuestProduct_central A isLie u.val v (LinearMap.mem_ker.mp (hh u.property))

abbrev ActiveMiddleCarrier {X : Type u} [AddCommGroup X] [Module K X] (p : X→ₗ[K]X→ₗ[K]X) :=
  (square p) ⧸ centralSquare p

theorem binaryGuestProduct_finite_middle (A : Array 2 a Bitslot.{u}) (isLie : Bool) :
    FiniteDimensional K (ActiveMiddleCarrier (binaryGuestProduct (K:=K) A isLie)) ∧
      finrank K (ActiveMiddleCarrier (binaryGuestProduct (K:=K) A isLie))=0 := by
  have : Subsingleton (ActiveMiddleCarrier (binaryGuestProduct (K:=K) A isLie)) :=
    Submodule.Quotient.subsingleton_iff.mpr (binaryGuestProduct_allSquareCentral (K:=K) A isLie)
  exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩

theorem binaryGuestCarrier_card (ha : ℵ₀≤a) (hK : Cardinal.mk K≤a) :
    Cardinal.mk (BinaryGuestCarrier K a)≤a := by
  have hBool : Cardinal.mk (Bitslot.{u}) ≤ a := by simpa using (Cardinal.ofNat_lt_aleph0 (n:=2)).le.trans ha
  have hN : Cardinal.mk (BinaryGuestNames a)≤a := slot_card_pair ha hBool (Cardinal.mk_ord_toType a).le
  exact slot_card_pair ha (activeMiddle_finsupp_card_le ha hN hK) hK

def binaryGuestVertex (s : Bool) (x : Slot a) : BinaryGuestCarrier K a :=
  (Finsupp.single (⟨s⟩,x) 1,0)

theorem binaryGuestProduct_test (A : Array 2 a Bitslot.{u}) (isLie : Bool) (x y : Slot a) :
    binaryGuestProduct (K:=K) A isLie (binaryGuestVertex false x) (binaryGuestVertex true y)≠0 ↔
      (A ![x,y]).down=true := by
  rw [binaryGuestProduct_read]
  change (0,liftCentralEntries (binaryGuestEntry A isLie) (Finsupp.single (⟨false⟩,x) 1)
    (Finsupp.single (⟨true⟩,y) 1))≠(0,0) ↔ (A ![x,y]).down=true
  rw [liftCentralEntries_single,one_smul,one_smul]
  cases h : (A ![x,y]).down <;> simp [binaryGuestEntry,h]

section AbstractHost

variable {H : Type u} [AddCommGroup H] [Module K H]
variable (p : H→ₗ[K]H→ₗ[K]H) (e : H↪Slot b)

def binaryTestTableOfHost : Array 2 b Bitslot.{u} :=
  fun v=>⟨decide (p (Function.invFun e (v 0)) (Function.invFun e (v 1))≠0)⟩

theorem binaryTestTableOfHost_recovers (A : Array 2 a Bitslot.{u}) (isLie : Bool)
    (f : BinaryGuestCarrier K a→ₗ[K]H) (hf : Function.Injective f)
    (h : ∀ x y,f (binaryGuestProduct A isLie x y)=p (f x) (f y)) :
    ArrayReceives A (binaryTestTableOfHost p e) := by
  refine ⟨fun i x=>e (f (binaryGuestVertex (decide (i=1)) x)),?_⟩
  intro v
  have hinv := Function.leftInverse_invFun e.injective
  have hn (x : BinaryGuestCarrier K a) : f x≠0 ↔ x≠0 := by
    refine not_congr ⟨fun hx=>hf ?_,fun hx=>by rw [hx,map_zero]⟩
    rwa [map_zero]
  have hv : (![v 0,v 1] : Fin 2→Slot a)=v := by
    funext i
    fin_cases i <;> rfl
  apply ULift.ext
  change decide (p (Function.invFun e (e (f (binaryGuestVertex false (v 0)))))
    (Function.invFun e (e (f (binaryGuestVertex true (v 1)))))≠0)=(A v).down
  rw [hinv,hinv,←h]
  have hh := (hn _).trans ((binaryGuestProduct_test (K:=K) A isLie (v 0) (v 1)).trans (by rw [hv]))
  cases hvv : (A v).down with
  | false =>
    have hn' : ¬ f (binaryGuestProduct A isLie (binaryGuestVertex false (v 0)) (binaryGuestVertex true (v 1))) ≠ 0 := by
      rw [hh,hvv]
      decide
    simp [hn']
  | true => exact decide_eq_true (hh.mpr hvv)

end AbstractHost

theorem binaryCover_from_arbitrary_algebra_hosts {I : Type u} (H : I→Type u)
    [∀ i,AddCommGroup (H i)] [∀ i,Module K (H i)]
    (p : ∀ i,H i→ₗ[K]H i→ₗ[K]H i) (hH : ∀ i,Cardinal.mk (H i)≤b) (isLie : Bool)
    (h : ∀ A : Array 2 a Bitslot.{u},∃ i,∃ f : BinaryGuestCarrier K a→ₗ[K]H i,Function.Injective f ∧
      ∀ x y,f (binaryGuestProduct A isLie x y)=p i (f x) (f y)) :
    ArrayCover 2 a b Bitslot.{u} (Cardinal.mk I) := by
  let e (i : I) : H i↪Slot b :=
    Classical.choice ((Cardinal.le_def _ _).mp ((hH i).trans_eq (Cardinal.mk_ord_toType b).symm))
  let g (i : I) := binaryTestTableOfHost (p i) (e i)
  refine ⟨Set.range g,Cardinal.mk_range_le,?_⟩
  intro A
  obtain ⟨i,f,hf,hp⟩ := h A
  exact ⟨g i,⟨i,rfl⟩,binaryTestTableOfHost_recovers (p i) (e i) A isLie f hf hp⟩

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.binaryCover_from_arbitrary_algebra_hosts


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup D] [Module K D]

theorem nonzero_scalar_form_has_one (b : V→ₗ[K]V→ₗ[K]K) (h : ∃ x y,b x y≠0) :
    ∃ s t,b s t=1 := by
  obtain ⟨x,y,hn⟩ := h
  refine ⟨x,(b x y)⁻¹ • y,?_⟩
  simp [hn]

theorem scalar_action_cannot_both_vanish {l r : V→ₗ[K]D}
    (hn : ¬ ((∀ x,l x=0) ∧ (∀ x,r x=0)))
    {b : V→ₗ[K]V→ₗ[K]K} {s t : V} (hst : b s t=1)
    (h : ∀ x y z,b x y • r z=b y z • l x) :
    r t ≠ 0 := by
  have hl (x) : l x=b x s • r t := by simpa [hst] using (h x s t).symm
  have hr (z) : r z=b t z • l s := by simpa [hst] using h s t z
  intro H
  exact hn ⟨fun x=>by rw [hl,H,smul_zero],fun z=>by rw [hr,hl,H,smul_zero,smul_zero]⟩

structure ScalarAssociativeCubicProfile (b : V→ₗ[K]V→ₗ[K]K) (l r : V→ₗ[K]D) where
  coord : V→ₗ[K]K
  generator : V
  coord_generator : coord generator=1
  squareCoefficient : K
  squareCoefficient_ne : squareCoefficient≠0
  actionVector : D
  actionVector_ne : actionVector≠0
  bracket_read : ∀ x y,b x y=squareCoefficient*coord x*coord y
  left_read : ∀ x,l x=coord x • actionVector
  right_read : ∀ x,r x=coord x • actionVector

theorem scalar_associative_cubic_profile (b : V→ₗ[K]V→ₗ[K]K) (l r : V→ₗ[K]D)
    (hb : ∃ x y,b x y≠0) (ha : ¬ ((∀ x,l x=0) ∧ (∀ x,r x=0)))
    (h : ∀ x y z,b x y • r z=b y z • l x) :
    Nonempty (ScalarAssociativeCubicProfile b l r) := by
  obtain ⟨s,t,hst⟩ := nonzero_scalar_form_has_one b hb
  have hd := scalar_action_cannot_both_vanish ha hst h
  let f := b.flip s
  let c := b t t
  have hl (x) : l x=f x • r t := by simpa [f,hst] using (h x s t).symm
  have hr (z) : r z=b t z • l s := by simpa [hst] using h s t z
  have hb' (x y) : b x y=b y t*f x := by
    apply smul_left_injective K hd
    simpa only [hl,smul_smul] using h x y t
  have hbt (y) : b y t=c*f y := hb' y t
  have hb'' (x y) : b x y=c*f x*f y := by
    calc
      _=b y t*f x := hb' x y
      _=c*f x*f y := by rw [hbt]; ac_rfl
  have hOne : c*f s*f t=1 := (hb'' s t).symm.trans hst
  have hc : c≠0 := by intro H; simp [H] at hOne
  have hfs : f s≠0 := by intro H; simp [H] at hOne
  have hCoef : c*f t*f s=1 := by
    calc
      c*f t*f s = c*f s*f t := by ac_rfl
      _=1 := hOne
  refine ⟨⟨f,(f s)⁻¹ • s,?_,c,hc,r t,hd,hb'',hl,?_⟩⟩
  · simp [hfs]
  · intro z
    rw [hr,hb'',hl,smul_smul]
    have he : c*f t*f z*f s = f z*(c*f t*f s) := by ac_rfl
    rw [he,hCoef,mul_one]

namespace ScalarAssociativeCubicProfile
variable {b : V→ₗ[K]V→ₗ[K]K} {l r : V→ₗ[K]D}
    (C : ScalarAssociativeCubicProfile b l r)

theorem coord_surjective : Function.Surjective C.coord := by
  intro a
  exact ⟨a • C.generator,by simp [C.coord_generator]⟩

def coreQuotientEquiv : (V ⧸ LinearMap.ker C.coord) ≃ₗ[K] K :=
  C.coord.quotKerEquivOfSurjective C.coord_surjective

theorem action_eq_iff (x y : V) : l x=l y ↔ C.coord x=C.coord y := by
  rw [C.left_read,C.left_read]
  exact (smul_left_injective K C.actionVector_ne).eq_iff

theorem cubeVector_ne : C.squareCoefficient • C.actionVector≠0 :=
  smul_ne_zero C.squareCoefficient_ne C.actionVector_ne

end ScalarAssociativeCubicProfile

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.scalar_associative_cubic_profile


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup D] [Module K D]

def ScalarLieCyclic (b : V→ₗ[K]V→ₗ[K]K) (d : V→ₗ[K]D) : Prop :=
  ∀ x y z,b x y • d z + b y z • d x + b z x • d y=0

theorem scalar_alternating_skew {b : V→ₗ[K]V→ₗ[K]K} (ha : ∀ x,b x x=0)
    (x y : V) : b x y = -b y x := by
  have hh := ha (x+y)
  simp only [map_add,LinearMap.add_apply,ha,zero_add,add_zero] at hh
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm (b x y) (b y x)).trans hh)

structure ScalarLieTwoPlane (b : V→ₗ[K]V→ₗ[K]K) (d : V→ₗ[K]D) where
  x : V
  y : V
  alpha : V→ₗ[K]K
  beta : V→ₗ[K]K
  alpha_x : alpha x=1
  alpha_y : alpha y=0
  beta_x : beta x=0
  beta_y : beta y=1
  bracket_read : ∀ s t,b s t=alpha s*beta t-beta s*alpha t
  action_read : ∀ s,d s=alpha s • d x + beta s • d y

theorem scalar_lie_two_plane_at (b : V→ₗ[K]V→ₗ[K]K) (d : V→ₗ[K]D)
    (hAlt : ∀ x,b x x=0) (hJac : ScalarLieCyclic b d) (hd : ∃ z,d z≠0)
    (x y : V) (hxy : b x y=1) :
    ∃ P : ScalarLieTwoPlane b d,P.x=x ∧ P.y=y := by
  let a : V→ₗ[K]K := -(b y)
  let f := b x
  have ax : a x=1 := by simp [a,scalar_alternating_skew hAlt y x,hxy]
  have ay : a y=0 := by simp [a,hAlt]
  have fx : f x=0 := hAlt x
  have fy : f y=1 := hxy
  have ha (z) : d z=a z • d x + f z • d y := by
    have h := hJac x y z
    rw [hxy,one_smul,scalar_alternating_skew hAlt z x,neg_smul] at h
    change d z = (-(b y z)) • d x + b x z • d y
    calc
      d z = -(b y z • d x + -(b x z • d y)) :=
        eq_neg_iff_add_eq_zero.mpr (by rwa [←add_assoc])
      _ = _ := by simp only [neg_smul,neg_add,neg_neg]
  have hvanish (s t : V) (hs : a s=0 ∧ f s=0) (ht : a t=0 ∧ f t=0) : b s t=0 := by
    obtain ⟨z,hz⟩ := hd
    have hs' : d s=0 := by simp [ha s,hs.1,hs.2]
    have ht' : d t=0 := by simp [ha t,ht.1,ht.2]
    have h0 := hJac s t z
    simp only [hs',ht',smul_zero,add_zero] at h0
    exact (smul_eq_zero.mp h0).resolve_right hz
  let rest (s : V) := s-(a s • x+f s • y)
  have hrest (s) : a (rest s)=0 ∧ f (rest s)=0 := by
    simp [rest,ax,ay,fx,fy]
  have hrad (s : V) (hs : a s=0 ∧ f s=0) (t : V) : b s t=0 := by
    have hxs : b y s=0 := by
      have ht := hs.1
      change -(b y s)=0 at ht
      exact neg_eq_zero.mp ht
    have hxx : b s x=0 := by rw [scalar_alternating_skew hAlt s x]; exact neg_eq_zero.mpr hs.2
    have hyy : b s y=0 := by rw [scalar_alternating_skew hAlt s y,hxs,neg_zero]
    have ht : t = rest t + (a t • x+f t • y) := (sub_add_cancel t _).symm
    rw [ht,map_add,hvanish _ _ hs (hrest t),zero_add,map_add,map_smul,map_smul,hxx,hyy]
    simp
  have hb (s t : V) : b s t=a s*f t-f s*a t := by
    have he : s=rest s+(a s • x+f s • y) := (sub_add_cancel s _).symm
    have hz : b y t = -a t := by simp [a]
    calc
      b s t = b (rest s+(a s • x+f s • y)) t := congrArg (fun v=>b v t) he
      _ = a s*f t-f s*a t := by
        simp [LinearMap.add_apply,LinearMap.smul_apply,hrad _ (hrest s),hz,f,sub_eq_add_neg]
  exact ⟨⟨x,y,a,f,ax,ay,fx,fy,hb,ha⟩,rfl,rfl⟩

theorem scalar_lie_two_plane (b : V→ₗ[K]V→ₗ[K]K) (d : V→ₗ[K]D)
    (hn : ∃ x y,b x y≠0) (hAlt : ∀ x,b x x=0) (hJac : ScalarLieCyclic b d) (hd : ∃ z,d z≠0) :
    Nonempty (ScalarLieTwoPlane b d) := by
  obtain ⟨x,y,hxy⟩ := nonzero_scalar_form_has_one b hn
  obtain ⟨P,_,_⟩ := scalar_lie_two_plane_at b d hAlt hJac hd x y hxy
  exact ⟨P⟩

namespace ScalarLieTwoPlane
variable {b : V→ₗ[K]V→ₗ[K]K} {d : V→ₗ[K]D} (P : ScalarLieTwoPlane b d)

def coord : V→ₗ[K](K×K) := P.alpha.prod P.beta

theorem coord_surjective : Function.Surjective P.coord := by
  rintro ⟨a,c⟩
  refine ⟨a • P.x + c • P.y,Prod.ext ?_ ?_⟩
  · change P.alpha (a • P.x + c • P.y)=a
    simp [P.alpha_x,P.alpha_y]
  · change P.beta (a • P.x + c • P.y)=c
    simp [P.beta_x,P.beta_y]

def coreQuotientEquiv : (V ⧸ LinearMap.ker P.coord) ≃ₗ[K] (K×K) :=
  P.coord.quotKerEquivOfSurjective P.coord_surjective

def top : (K×K)→ₗ[K]D :=
  ((LinearMap.id : K→ₗ[K]K).smulRight (d P.x)).coprod
    ((LinearMap.id : K→ₗ[K]K).smulRight (d P.y))

theorem top_apply (z : K×K) : P.top z=z.1 • d P.x+z.2 • d P.y := rfl

theorem top_comp_coord : P.top.comp P.coord=d := LinearMap.ext fun x=>(P.action_read x).symm

theorem top_range : P.top.range=d.range := by
  calc
    P.top.range = (P.top.comp P.coord).range := by
      rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr P.coord_surjective,Submodule.map_top]
    _ = d.range := by rw [P.top_comp_coord]

theorem basis_bracket : b P.x P.y=1 := by
  rw [P.bracket_read,P.alpha_x,P.beta_y,P.beta_x,P.alpha_y]
  simp

theorem two_plane_bracket_nondegenerate (s t : V) (h : ∀ z,b s z=b t z) :
    P.coord s=P.coord t := by
  apply Prod.ext
  · change P.alpha s=P.alpha t
    simpa [P.bracket_read _ P.y,P.beta_y,P.alpha_y] using h P.y
  · change P.beta s=P.beta t
    simpa [P.bracket_read _ P.x,P.beta_x,P.alpha_x] using h P.x

end ScalarLieTwoPlane

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.scalar_lie_two_plane_at
#print axioms InvariantsUniversality.ActiveMiddle.ScalarLieTwoPlane.two_plane_bracket_nondegenerate


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup D] [Module K D]

namespace ScalarLieTwoPlane
variable {b : V→ₗ[K]V→ₗ[K]K} {d : V→ₗ[K]D} (P : ScalarLieTwoPlane b d)

theorem top_rank_two (h : Function.Injective P.top) : finrank K d.range=2 := by
  rw [←P.top_range,←(LinearEquiv.ofInjective P.top h).finrank_eq]
  simp

theorem top_range_line (hy : d P.y=0) :
    d.range=K ∙ (d P.x) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [P.action_read v,hy,smul_zero,add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact LinearMap.mem_range_self d P.x

theorem top_rank_one (hx : d P.x≠0) (hy : d P.y=0) : finrank K d.range=1 := by
  rw [P.top_range_line hy,finrank_span_singleton hx]

theorem top_has_kernel (h : ¬ Function.Injective P.top) :
    ∃ z : K×K,z≠0 ∧ P.top z=0 := by
  by_contra H
  apply h
  intro a c hac
  apply sub_eq_zero.mp
  by_contra he
  exact H ⟨a-c,he,by rw [map_sub,hac,sub_self]⟩

theorem secondOutput_multiple (hx : d P.x≠0) (h : ¬ Function.Injective P.top) :
    ∃ k : K,d P.y=k • d P.x := by
  obtain ⟨⟨a,c⟩,hne,hz⟩ := P.top_has_kernel h
  rw [P.top_apply] at hz
  change a • d P.x + c • d P.y=0 at hz
  have hc : c≠0 := by
    intro hc
    rw [hc,zero_smul,add_zero] at hz
    have ha := (smul_eq_zero.mp hz).resolve_right hx
    exact hne (Prod.ext ha hc)
  have he : c • d P.y = -(a • d P.x) :=
    eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hz)
  refine ⟨-(c⁻¹*a),?_⟩
  calc
    d P.y = (c⁻¹*c) • d P.y := by rw [inv_mul_cancel₀ hc,one_smul]
    _ = c⁻¹ • (c • d P.y) := by rw [smul_smul]
    _ = (-(c⁻¹*a)) • d P.x := by rw [he,smul_neg,smul_smul,neg_smul]

end ScalarLieTwoPlane

structure ScalarLieRankOne (b : V→ₗ[K]V→ₗ[K]K) (d : V→ₗ[K]D) where
  plane : ScalarLieTwoPlane b d
  firstNonzero : d plane.x≠0
  secondZero : d plane.y=0
  exactRank : finrank K d.range=1

structure ScalarLieRankTwo (b : V→ₗ[K]V→ₗ[K]K) (d : V→ₗ[K]D) where
  plane : ScalarLieTwoPlane b d
  independentOutputs : Function.Injective plane.top
  exactRank : finrank K d.range=2

theorem scalar_lie_rank_profiles (b : V→ₗ[K]V→ₗ[K]K) (d : V→ₗ[K]D)
    (hn : ∃ x y,b x y≠0) (hAlt : ∀ x,b x x=0) (hJac : ScalarLieCyclic b d) (hd : ∃ z,d z≠0) :
    Nonempty (ScalarLieRankOne b d) ∨ Nonempty (ScalarLieRankTwo b d) := by
  obtain ⟨P⟩ := scalar_lie_two_plane b d hn hAlt hJac hd
  by_cases hi : Function.Injective P.top
  · exact Or.inr ⟨⟨P,hi,P.top_rank_two hi⟩⟩
  left
  by_cases hx : d P.x=0
  · have hy : d P.y≠0 := by
      intro hy
      obtain ⟨z,hz⟩ := hd
      exact hz (by rw [P.action_read z,hx,hy,smul_zero,smul_zero,zero_add])
    have hp : b P.y (-P.x)=1 := by
      rw [map_neg,scalar_alternating_skew hAlt P.y P.x,P.basis_bracket,neg_neg]
    obtain ⟨Q,hQ₁,hQ₂⟩ := scalar_lie_two_plane_at b d hAlt hJac hd _ _ hp
    have hy' : d Q.x≠0 := hQ₁.symm ▸ hy
    have hx' : d Q.y=0 := by rw [hQ₂,map_neg,hx,neg_zero]
    exact ⟨⟨Q,hy',hx',Q.top_rank_one hy' hx'⟩⟩
  · obtain ⟨k,hk⟩ := P.secondOutput_multiple hx hi
    have hp : b P.x (P.y-k • P.x)=1 := by
      simp [P.basis_bracket,hAlt]
    obtain ⟨Q,hQ₁,hQ₂⟩ := scalar_lie_two_plane_at b d hAlt hJac hd _ _ hp
    have hx' : d Q.x≠0 := hQ₁.symm ▸ hx
    have hh : d Q.y=0 := by rw [hQ₂,map_sub,map_smul,←hk,sub_self]
    exact ⟨⟨Q,hx',hh,Q.top_rank_one hx' hh⟩⟩

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.scalar_lie_rank_profiles


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V W D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

namespace MixedForms
variable (M : MixedForms K V W D) (e : K≃ₗ[K]W)

def scalarBracket : V→ₗ[K]V→ₗ[K]K := M.bracket.compr₂ e.symm.toLinearMap

def scalarLeft : V→ₗ[K]D := M.left.flip (e 1)

def scalarRight : V→ₗ[K]D := M.right (e 1)

theorem middle_is_coefficient (w : W) : w=(e.symm w) • e 1 := by
  rw [←map_smul,smul_eq_mul,mul_one,LinearEquiv.apply_symm_apply]

theorem bracket_scalar_read (x y : V) :
    M.bracket x y=M.scalarBracket e x y • e 1 :=
  middle_is_coefficient e (M.bracket x y)

theorem left_scalar_read (x : V) (w : W) :
    M.left x w=e.symm w • M.scalarLeft e x := by
  conv_lhs => rw [middle_is_coefficient e w]
  rw [map_smul]
  rfl

theorem right_scalar_read (w : W) (x : V) :
    M.right w x=e.symm w • M.scalarRight e x := by
  conv_lhs => rw [middle_is_coefficient e w]
  rw [map_smul,LinearMap.smul_apply]
  rfl

theorem middle_generator_ne : e 1≠0 := by
  intro hh
  have he : e 1=e 0 := by rw [hh,map_zero]
  exact one_ne_zero (e.injective he)

theorem scalarBracket_nonzero : ∃ x y,M.scalarBracket e x y≠0 := by
  by_contra H
  push Not at H
  have hle : Submodule.span K (Set.range (fun q : V×V=>M.bracket q.1 q.2))≤⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change M.bracket x y ∈ (⊥ : Submodule K W)
    rw [M.bracket_scalar_read e,H,zero_smul]
    exact Submodule.zero_mem _
  have hw : e 1∈Submodule.span K (Set.range (fun q : V×V=>M.bracket q.1 q.2)) :=
    M.spans.symm ▸ Submodule.mem_top
  have hh := hle hw
  rw [Submodule.mem_bot] at hh
  exact middle_generator_ne e hh

theorem scalarActions_not_both_zero :
    ¬ ((∀ x,M.scalarLeft e x=0) ∧ (∀ x,M.scalarRight e x=0)) := by
  rintro ⟨hl,hr⟩
  apply middle_generator_ne e
  exact M.detects (e 1) hl hr

theorem scalar_assoc (ha : M.AssociativeCore) :
    Nonempty (ScalarAssociativeCubicProfile (M.scalarBracket e) (M.scalarLeft e) (M.scalarRight e)) := by
  refine scalar_associative_cubic_profile _ _ _ (M.scalarBracket_nonzero e)
    (M.scalarActions_not_both_zero e) ?_
  intro x y z
  have hh := ha x y z
  rw [M.right_scalar_read e,M.left_scalar_read e] at hh
  exact hh

theorem lieScalar_alt (hl : M.LieCore) : ∀ x,M.scalarBracket e x x=0 := by
  intro x
  change e.symm (M.bracket x x)=0
  rw [hl.1,map_zero]

theorem lieScalar_actions (hl : M.LieCore) (x : V) :
    M.scalarLeft e x=-(M.scalarRight e x) :=
  hl.2.1 x (e 1)

theorem lieScalar_right_nonzero (hl : M.LieCore) : ∃ x,M.scalarRight e x≠0 := by
  by_contra H
  push Not at H
  exact M.scalarActions_not_both_zero e ⟨fun x=>by simp [M.lieScalar_actions e hl x,H x],H⟩

theorem lieScalar_cyclic (hl : M.LieCore) :
    ScalarLieCyclic (M.scalarBracket e) (M.scalarRight e) := by
  intro x y z
  let b := M.scalarBracket e
  let r := M.scalarRight e
  have h := hl.2.2 x y z
  rw [hl.2.1 x _,hl.2.1 y _,M.right_scalar_read e,M.right_scalar_read e,M.right_scalar_read e] at h
  change -(b y z • r x)=b x y • r z+ -(b x z • r y) at h
  change b x y • r z+b y z • r x+b z x • r y=0
  rw [scalar_alternating_skew (M.lieScalar_alt e hl) z x,neg_smul]
  calc
    _ = (b x y • r z+ -(b x z • r y))+b y z • r x := by abel
    _ = 0 := by rw [←h,neg_add_cancel]

theorem scalar_lie (hl : M.LieCore) :
    Nonempty (ScalarLieRankOne (M.scalarBracket e) (M.scalarRight e)) ∨
    Nonempty (ScalarLieRankTwo (M.scalarBracket e) (M.scalarRight e)) :=
  scalar_lie_rank_profiles _ _ (M.scalarBracket_nonzero e) (M.lieScalar_alt e hl) (M.lieScalar_cyclic e hl)
    (M.lieScalar_right_nonzero e hl)

theorem thirdOutput_eq_scalarRightRange
    (h : ∀ x,M.scalarLeft e x ∈ (M.scalarRight e).range) :
    M.thirdOutput=(M.scalarRight e).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (⟨⟨x,w⟩,rfl⟩|⟨⟨w,x⟩,rfl⟩)
    · change M.left x w∈(M.scalarRight e).range
      rw [M.left_scalar_read e]
      exact Submodule.smul_mem _ _ (h x)
    · change M.right w x∈(M.scalarRight e).range
      rw [M.right_scalar_read e]
      exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  · rintro _ ⟨x,rfl⟩
    exact M.right_mem_thirdOutput (e 1) x

theorem thirdOutput_eq_lieRightRange (hl : M.LieCore) :
    M.thirdOutput=(M.scalarRight e).range :=
  M.thirdOutput_eq_scalarRightRange e
    (fun x=>by rw [M.lieScalar_actions e hl]; exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _))

end MixedForms

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.scalar_assoc
#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.scalar_lie
#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.thirdOutput_eq_lieRightRange


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup D] [Module K D]

theorem plane_coords_span_of_det_ne (x y z : K×K)
    (h : x.1*y.2-x.2*y.1≠0) : ∃ a c : K,z=a • x+c • y := by
  refine ⟨(z.1*y.2-z.2*y.1)/(x.1*y.2-x.2*y.1),(x.1*z.2-x.2*z.1)/(x.1*y.2-x.2*y.1),
    Prod.ext ?_ ?_⟩
  · change z.1 = (z.1*y.2-z.2*y.1)/(x.1*y.2-x.2*y.1)*x.1 +
      (x.1*z.2-x.2*z.1)/(x.1*y.2-x.2*y.1)*y.1
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
    apply (eq_div_iff h).2
    ring
  · change z.2 = (z.1*y.2-z.2*y.1)/(x.1*y.2-x.2*y.1)*x.2 +
      (x.1*z.2-x.2*z.1)/(x.1*y.2-x.2*y.1)*y.2
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
    apply (eq_div_iff h).2
    ring

namespace ScalarLieTwoPlane
variable {b : V→ₗ[K]V→ₗ[K]K} {d : V→ₗ[K]D} (P : ScalarLieTwoPlane b d)

include P in
theorem action_range_span_of_bracket_ne {x y : V} (h : b x y≠0) :
    d.range = Submodule.span K ({d x,d y} : Set D) := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    have hD : (P.coord x).1*(P.coord y).2-(P.coord x).2*(P.coord y).1≠0 :=
      (P.bracket_read x y) ▸ h
    obtain ⟨a,c,he⟩ := plane_coords_span_of_det_ne (P.coord x) (P.coord y) (P.coord z) hD
    have hd (w : V) : P.top (P.coord w)=d w := LinearMap.congr_fun P.top_comp_coord w
    have hz : d z=a • d x+c • d y := by simpa only [map_add,map_smul,hd] using congrArg P.top he
    rw [hz]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|hy
    · exact LinearMap.mem_range_self _ _
    · rcases Set.mem_singleton_iff.mp hy with rfl
      exact LinearMap.mem_range_self _ _

end ScalarLieTwoPlane

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.ScalarLieTwoPlane.action_range_span_of_bracket_ne


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]
variable {p : A→ₗ[K]A→ₗ[K]A}

namespace LayerSplit
variable (S : LayerSplit p)

def outerCoord (a : A) : S.outer := (S.join.symm a).1

theorem outerCoord_join (x : S.outer×S.middle×S.Central) : S.outerCoord (S.join x)=x.1 := by
  simp [outerCoord]

theorem raw_leftTriple_read (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) (x y z : A) :
    p (p x y) z = S.inD ((S.actualMixedForms h h4).right
      ((S.actualMixedForms h h4).bracket (S.outerCoord x) (S.outerCoord y)) (S.outerCoord z)) := by
  let M := S.actualMixedForms h h4
  obtain ⟨x,rfl⟩ := S.join.surjective x
  obtain ⟨y,rfl⟩ := S.join.surjective y
  obtain ⟨z,rfl⟩ := S.join.surjective z
  rw [S.outerCoord_join,S.outerCoord_join,S.outerCoord_join]
  calc
    _ = S.join (M.productWith S.F (M.productWith S.F x y) z) := by
      rw [S.multiplication_intertwines h h4,S.multiplication_intertwines h h4]
    _ = _ := by
      rw [M.productWith_leftTriple]
      change S.join (0,0,M.right (M.bracket x.1 y.1) z.1)=_
      simp [S.join_apply,M]

theorem raw_leftTriple_scalar_read (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p)
    (e : K≃ₗ[K]S.middle) (x y z : A) :
    p (p x y) z = S.inD ((S.actualMixedForms h h4).scalarBracket e (S.outerCoord x) (S.outerCoord y) •
      (S.actualMixedForms h h4).scalarRight e (S.outerCoord z)) := by
  rw [S.raw_leftTriple_read h h4,(S.actualMixedForms h h4).bracket_scalar_read e,map_smul,LinearMap.smul_apply]
  rfl

theorem middle_one_of_nonzero_triple [FiniteDimensional K (square p ⧸ centralSquare p)]
    (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p)
    (hρ : finrank K (square p ⧸ centralSquare p)≤1) (x y z : A) (hn : p (p x y) z≠0) :
    finrank K S.middle=1 := by
  let _ : FiniteDimensional K S.middle :=
    FiniteDimensional.of_injective S.middleEquivQuotient.symm.toLinearMap S.middleEquivQuotient.symm.injective
  have hb : (S.actualMixedForms h h4).bracket (S.outerCoord x) (S.outerCoord y)≠0 := by
    intro hb
    apply hn
    rw [S.raw_leftTriple_read h h4,hb,map_zero,LinearMap.zero_apply,map_zero]
  have : Nontrivial S.middle := ⟨_,0,hb⟩
  have hp : 0<finrank K S.middle := finrank_pos_iff.mpr inferInstance
  have hu : finrank K S.middle≤1 := S.middleEquivQuotient.finrank_eq ▸ hρ
  omega

include S in
theorem rank_one_lie_has_cubic_pair (hl : LieLaw p) (h4 : FourthZero p)
    (hρ : finrank K (square p ⧸ centralSquare p)=1) :
    ∃ x y : A,p (p x y) x≠0 ∨ p (p x y) y≠0 := by
  have hw : finrank K S.middle=1 := S.middleEquivQuotient.finrank_eq ▸ hρ
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one hw
  let M := S.actualMixedForms (Or.inr hl) h4
  have hM : M.LieCore := (S.actualMixedForms_lie (Or.inr hl) h4 hl).1
  let d := M.scalarRight e
  let b := M.scalarBracket e
  have hn := M.lieScalar_right_nonzero e hM
  obtain ⟨P⟩ := scalar_lie_two_plane b d (M.scalarBracket_nonzero e) (M.lieScalar_alt e hM)
    (M.lieScalar_cyclic e hM) hn
  refine ⟨S.join (P.x,0,0),S.join (P.y,0,0),?_⟩
  simp only [S.raw_leftTriple_scalar_read (Or.inr hl) h4 e,S.outerCoord_join]
  change S.inD (b P.x P.y • d P.x)≠0 ∨ S.inD (b P.x P.y • d P.y)≠0
  rw [P.basis_bracket,one_smul,one_smul]
  by_contra! hz
  have hx : d P.x=0 := S.inD_injective (by simpa using hz.1)
  have hy : d P.y=0 := S.inD_injective (by simpa using hz.2)
  obtain ⟨z,hz'⟩ := hn
  exact hz' (by rw [P.action_read z,hx,hy,smul_zero,smul_zero,add_zero])

end LayerSplit

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.LayerSplit.rank_one_lie_has_cubic_pair


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]
variable {p : A→ₗ[K]A→ₗ[K]A}

namespace LayerSplit
variable (S : LayerSplit p)

include S in
theorem cubic_pair_spans_third [FiniteDimensional K (square p ⧸ centralSquare p)]
    (hl : LieLaw p) (h4 : FourthZero p) (hρ : finrank K (square p ⧸ centralSquare p)≤1)
    {x y : A} (hc : p (p x y) x≠0 ∨ p (p x y) y≠0) :
    thirdPower p = Submodule.span K ({p (p x y) x,p (p x y) y} : Set A) := by
  let M := S.actualMixedForms (Or.inr hl) h4
  have hM : M.LieCore := (S.actualMixedForms_lie (Or.inr hl) h4 hl).1
  have hm : finrank K S.middle=1 := hc.elim
    (S.middle_one_of_nonzero_triple (Or.inr hl) h4 hρ x y x)
    (S.middle_one_of_nonzero_triple (Or.inr hl) h4 hρ x y y)
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one hm
  let b := M.scalarBracket e
  let d := M.scalarRight e
  let c := b (S.outerCoord x) (S.outerCoord y)
  have ht (z : A) : p (p x y) z=S.inD (c • d (S.outerCoord z)) :=
    S.raw_leftTriple_scalar_read (Or.inr hl) h4 e x y z
  have hc' : c≠0 := by
    intro H
    exact hc.elim (fun hx=>hx (by rw [ht,H,zero_smul,map_zero]))
      (fun hy=>hy (by rw [ht,H,zero_smul,map_zero]))
  obtain ⟨P⟩ := scalar_lie_two_plane b d (M.scalarBracket_nonzero e) (M.lieScalar_alt e hM)
    (M.lieScalar_cyclic e hM) (M.lieScalar_right_nonzero e hM)
  have hRange : M.thirdOutput = Submodule.span K ({d (S.outerCoord x),d (S.outerCoord y)} : Set S.Central) := by
    exact (M.thirdOutput_eq_lieRightRange e hM).trans (P.action_range_span_of_bracket_ne hc')
  apply le_antisymm
  · rw [←S.thirdOutput_eq_actual (Or.inr hl) h4]
    change Submodule.map S.inD M.thirdOutput ≤ _
    rw [hRange,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    have hmem (z : A) (hz : p (p x y) z∈({p (p x y) x,p (p x y) y} : Set A)) :
        S.inD (d (S.outerCoord z))∈Submodule.span K ({p (p x y) x,p (p x y) y} : Set A) := by
      have he : S.inD (d (S.outerCoord z))=c⁻¹ • p (p x y) z := by
        rw [ht,map_smul,smul_smul,inv_mul_cancel₀ hc',one_smul]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hz)
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact hmem x (Set.mem_insert _ _)
    · rcases Set.mem_singleton_iff.mp hv with rfl
      exact hmem y (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|hy
    · exact Submodule.subset_span (Or.inl ⟨(x,y,x),rfl⟩)
    · rcases Set.mem_singleton_iff.mp hy with rfl
      exact Submodule.subset_span (Or.inl ⟨(x,y,y),rfl⟩)

end LayerSplit

section Embedding
variable {H : Type u} [AddCommGroup H] [Module K H]
variable {q : H→ₗ[K]H→ₗ[K]H} (f : A→ₗ[K]H)
variable (hf : ∀ x y,f (p x y)=q (f x) (f y))

include hf in
theorem thirdPower_maps_into : Submodule.map f (thirdPower p)≤thirdPower q := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ (⟨⟨x,y,z⟩,rfl⟩|⟨⟨x,y,z⟩,rfl⟩)
  · change f (p (p x y) z)∈thirdPower q
    rw [hf,hf]
    exact Submodule.subset_span (Or.inl ⟨(f x,f y,f z),rfl⟩)
  · change f (p x (p y z))∈thirdPower q
    rw [hf,hf]
    exact Submodule.subset_span (Or.inr ⟨(f x,f y,f z),rfl⟩)

include hf in
theorem rank_one_lie_embedding_exact_third [FiniteDimensional K (square q ⧸ centralSquare q)]
    (hinj : Function.Injective f) (hp : LieLaw p) (hp4 : FourthZero p)
    (hq : LieLaw q) (hq4 : FourthZero q)
    (hrank : finrank K (square p ⧸ centralSquare p)=1)
    (hrank' : finrank K (square q ⧸ centralSquare q)≤1) :
    Submodule.map f (thirdPower p)=thirdPower q := by
  obtain ⟨S⟩ := layerSplit_exists p
  obtain ⟨T⟩ := layerSplit_exists q
  obtain ⟨x,y,hxy⟩ := S.rank_one_lie_has_cubic_pair hp hp4 hrank
  have he (z : A) : f (p (p x y) z)=q (q (f x) (f y)) (f z) := by rw [hf,hf]
  have hn (z : A) (h : p (p x y) z≠0) : q (q (f x) (f y)) (f z)≠0 := by
    rw [←he]
    exact fun hz=>h (hinj (by simpa using hz))
  have hspan := T.cubic_pair_spans_third hq hq4 hrank'
    (hxy.imp (hn x) (hn y))
  apply le_antisymm (thirdPower_maps_into f hf)
  rw [hspan]
  apply Submodule.span_le.mpr
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl|hw
  · rw [←he]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (Or.inl ⟨(x,y,x),rfl⟩))
  · rcases Set.mem_singleton_iff.mp hw with rfl
    rw [←he]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (Or.inl ⟨(x,y,y),rfl⟩))

include hf in
theorem rank_one_lie_embedding_preserves_third_rank [FiniteDimensional K (square q ⧸ centralSquare q)]
    (hinj : Function.Injective f) (hp : LieLaw p) (hp4 : FourthZero p) (hq : LieLaw q) (hq4 : FourthZero q)
    (hrank : finrank K (square p ⧸ centralSquare p)=1) (hrank' : finrank K (square q ⧸ centralSquare q)≤1) :
    finrank K (thirdPower p)=finrank K (thirdPower q) := by
  rw [←rank_one_lie_embedding_exact_third f hf hinj hp hp4 hq hq4 hrank hrank']
  exact (Submodule.equivMapOfInjective f hinj (thirdPower p)).finrank_eq

end Embedding

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.rank_one_lie_embedding_exact_third
#print axioms InvariantsUniversality.ActiveMiddle.rank_one_lie_embedding_preserves_third_rank


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup D] [Module K D]

namespace ScalarAssociativeCubicProfile
variable {b : V→ₗ[K]V→ₗ[K]K} {l r : V→ₗ[K]D} (C : ScalarAssociativeCubicProfile b l r)

theorem action_range_is_line : r.range=K ∙ C.actionVector := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [C.right_read]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · apply Submodule.span_le.mpr
    rintro _ rfl
    refine ⟨C.generator,?_⟩
    rw [C.right_read,C.coord_generator,one_smul]

include C in
theorem action_rank : finrank K r.range=1 := by
  rw [C.action_range_is_line,finrank_span_singleton C.actionVector_ne]

end ScalarAssociativeCubicProfile

variable {A : Type u} [AddCommGroup A] [Module K A]
variable {p : A→ₗ[K]A→ₗ[K]A}

namespace LayerSplit
variable (S : LayerSplit p)

theorem printed_rank_one_associative_profile (ha : AssociativeLaw p) (h4 : FourthZero p)
    (hr : finrank K (square p ⧸ centralSquare p)=1) :
    let M := S.actualMixedForms (Or.inl ha) h4
    ∃ e : K≃ₗ[K]S.middle,
      Nonempty (ScalarAssociativeCubicProfile (M.scalarBracket e) (M.scalarLeft e) (M.scalarRight e)) ∧
      finrank K (thirdPower p)=1 := by
  dsimp only
  let M := S.actualMixedForms (Or.inl ha) h4
  have hM : M.AssociativeCore := S.actualMixedForms_assoc (Or.inl ha) h4 ha
  have hw : finrank K S.middle=1 := S.middleEquivQuotient.finrank_eq ▸ hr
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one hw
  obtain ⟨C⟩ := M.scalar_assoc e hM
  refine ⟨e,⟨C⟩,?_⟩
  have hRange : M.thirdOutput=(M.scalarRight e).range :=
    M.thirdOutput_eq_scalarRightRange e
      (fun x=>by rw [C.left_read,←C.right_read]; exact LinearMap.mem_range_self _ _)
  have he := (S.thirdOutputEquivActual (Or.inl ha) h4).finrank_eq
  change finrank K M.thirdOutput=finrank K (thirdPower p) at he
  rw [←he,hRange]
  exact C.action_rank

theorem printed_rank_one_lie_profiles (hl : LieLaw p) (h4 : FourthZero p)
    (hr : finrank K (square p ⧸ centralSquare p)=1) :
    let M := S.actualMixedForms (Or.inr hl) h4
    ∃ e : K≃ₗ[K]S.middle,
      (Nonempty (ScalarLieRankOne (M.scalarBracket e) (M.scalarRight e)) ∧ finrank K (thirdPower p)=1) ∨
      (Nonempty (ScalarLieRankTwo (M.scalarBracket e) (M.scalarRight e)) ∧ finrank K (thirdPower p)=2) := by
  dsimp only
  let M := S.actualMixedForms (Or.inr hl) h4
  have hM : M.LieCore := (S.actualMixedForms_lie (Or.inr hl) h4 hl).1
  have hw : finrank K S.middle=1 := S.middleEquivQuotient.finrank_eq ▸ hr
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one hw
  refine ⟨e,?_⟩
  have he := (S.thirdOutputEquivActual (Or.inr hl) h4).finrank_eq
  change finrank K M.thirdOutput=finrank K (thirdPower p) at he
  rw [M.thirdOutput_eq_lieRightRange e hM] at he
  rcases M.scalar_lie e hM with h₁|h₂
  · obtain ⟨C⟩ := h₁
    exact Or.inl ⟨⟨C⟩,he.symm.trans C.exactRank⟩
  · obtain ⟨C⟩ := h₂
    exact Or.inr ⟨⟨C⟩,he.symm.trans C.exactRank⟩

end LayerSplit

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.LayerSplit.printed_rank_one_associative_profile
#print axioms InvariantsUniversality.ActiveMiddle.LayerSplit.printed_rank_one_lie_profiles


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V W D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

namespace MixedForms
variable (M : MixedForms K V W D) (F : V→ₗ[K]V→ₗ[K]D)

theorem square_first_zero (u : square (M.productWith F)) : u.val.1=0 := by
  have h : square (M.productWith F)≤LinearMap.ker (LinearMap.fst K V (W×D)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (M.productWith F x y).1=0
    rw [M.productWith_apply]
  have hh := LinearMap.mem_ker.mp (h u.property)
  exact hh

def squareMiddle : square (M.productWith F) →ₗ[K] W :=
  ((LinearMap.fst K W D).comp (LinearMap.snd K V (W×D))).comp (square (M.productWith F)).subtype

theorem squareMiddle_surjective : Function.Surjective (M.squareMiddle F) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←M.spans]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  refine ⟨⟨M.productWith F (x,0,0) (y,0,0),product_mem_square _ _ _⟩,?_⟩
  change (M.productWith F (x,0,0) (y,0,0)).2.1=_
  rw [M.productWith_apply]

theorem squareMiddle_ker : LinearMap.ker (M.squareMiddle F)=centralSquare (M.productWith F) := by
  ext u
  have hu := M.square_first_zero F u
  change u.val.2.1=0 ↔ u.val∈annihilator (M.productWith F)
  constructor
  · intro hw z
    exact ⟨by simp [M.productWith_apply,hu,hw],by simp [M.productWith_apply,hu,hw]⟩
  · intro hc
    apply M.detects u.val.2.1
    · intro z
      have h := (annihilator_test hc (z,0,0)).2
      have hD := congrArg (fun x : V×W×D=>x.2.2) h
      change F z u.val.1+M.left z u.val.2.1+M.right 0 u.val.1=0 at hD
      simpa [hu] using hD
    · intro z
      have h := (annihilator_test hc (z,0,0)).1
      have hD := congrArg (fun x : V×W×D=>x.2.2) h
      change F u.val.1 z+M.left u.val.1 0+M.right u.val.2.1 z=0 at hD
      simpa [hu] using hD

def activeQuotientEquiv : (square (M.productWith F) ⧸ centralSquare (M.productWith F)) ≃ₗ[K] W := by
  rw [←M.squareMiddle_ker F]
  exact (M.squareMiddle F).quotKerEquivOfSurjective (M.squareMiddle_surjective F)

theorem putD_injective : Function.Injective M.putD := by
  intro x y h
  exact congrArg (fun z : V×W×D=>z.2.2) h

def normalizedThirdOutputEquiv : M.thirdOutput ≃ₗ[K] thirdPower (M.productWith F) :=
  Submodule.equivMapOfInjective M.putD M.putD_injective _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (M.productWith_exact_third F).symm

end MixedForms

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.activeQuotientEquiv


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K W D : Type u} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup D] [Module K D]

def scalarActs (a : W→ₗ[K]D) : K→ₗ[K]W→ₗ[K]D :=
  (LinearMap.id : K→ₗ[K]K).smulRight a

theorem scalarActs_apply (a : W→ₗ[K]D) (c : K) (x : W) :
    scalarActs a c x=c • a x := rfl

theorem scalar_value_one_spans (b : W→ₗ[K]W→ₗ[K]K) (h : ∃ x y,b x y=1) :
    Submodule.span K (Set.range (fun q : W×W=>b q.1 q.2))=⊤ := by
  obtain ⟨x,y,hxy⟩ := h
  apply top_unique
  intro a _
  have hOne : (1 : K) ∈ Submodule.span K (Set.range (fun q : W×W=>b q.1 q.2)) :=
    Submodule.subset_span ⟨(x,y),hxy⟩
  simpa using Submodule.smul_mem _ a hOne

def cubicAssocForms (K : Type u) [Field K] : MixedForms K K K K where
  bracket := LinearMap.mul K K
  left := (scalarActs (LinearMap.id : K→ₗ[K]K)).flip
  right := scalarActs (LinearMap.id : K→ₗ[K]K)
  spans := scalar_value_one_spans _ ⟨1,1,one_mul 1⟩
  detects w _ hr := by have h := hr 1; change w*1=0 at h; simpa using h

theorem cubicAssocForms_assoc : (cubicAssocForms K).AssociativeCore := by
  intro x y z
  change x*y*z=y*z*x
  ring

def planeDet (K : Type u) [Field K] : (K×K)→ₗ[K](K×K)→ₗ[K]K :=
  (LinearMap.mul K K).compl₁₂ (LinearMap.fst K K K) (LinearMap.snd K K K) -
    (LinearMap.mul K K).compl₁₂ (LinearMap.snd K K K) (LinearMap.fst K K K)

theorem planeDet_apply (x y : K×K) : planeDet K x y=x.1*y.2-x.2*y.1 := rfl

theorem planeDet_alt (x : K×K) : planeDet K x x=0 := by
  rw [planeDet_apply,mul_comm x.1 x.2,sub_self]

theorem planeDet_cyclic (x y z : K×K) :
    planeDet K x y • z+planeDet K y z • x+planeDet K z x • y=0 := by
  apply Prod.ext
  · change planeDet K x y*z.1+planeDet K y z*x.1+planeDet K z x*y.1=0
    simp only [planeDet_apply]
    ring
  · change planeDet K x y*z.2+planeDet K y z*x.2+planeDet K z x*y.2=0
    simp only [planeDet_apply]
    ring

def cubicLieForms (d : (K×K)→ₗ[K]D) (hd : ∃ x,d x≠0) : MixedForms K (K×K) K D where
  bracket := planeDet K
  left := -(scalarActs d).flip
  right := scalarActs d
  spans := scalar_value_one_spans _ ⟨(1,0),(0,1),by simp [planeDet_apply]⟩
  detects w _ h := by
    obtain ⟨x,hx⟩ := hd
    exact (smul_eq_zero.mp (h x)).resolve_right hx

theorem cubicLieForms_lie (d : (K×K)→ₗ[K]D) (hd : ∃ x,d x≠0) : (cubicLieForms d hd).LieCore := by
  refine ⟨planeDet_alt,fun _ _=>rfl,?_⟩
  intro x y z
  have hh := congrArg d (planeDet_cyclic x y z)
  simp only [map_add,map_smul,map_zero] at hh
  change -(planeDet K y z • d x)=planeDet K x y • d z + -(planeDet K x z • d y)
  rw [scalar_alternating_skew planeDet_alt z x,neg_smul] at hh
  apply (eq_neg_iff_add_eq_zero.mpr ?_).symm
  calc
    _ = planeDet K x y • d z+planeDet K y z • d x+ -(planeDet K x z • d y) := by abel
    _ =0 := hh

theorem cubicLieForms_thirdRange (d : (K×K)→ₗ[K]D) (hd : ∃ x,d x≠0) :
    (cubicLieForms d hd).thirdOutput=d.range := by
  have h := (cubicLieForms d hd).thirdOutput_eq_lieRightRange (LinearEquiv.refl K K) (cubicLieForms_lie d hd)
  have he : (cubicLieForms d hd).scalarRight (LinearEquiv.refl K K)=d := by
    apply LinearMap.ext
    intro z
    change (1:K) • d z=d z
    rw [one_smul]
  rwa [he] at h

def cubicLieLineForms (K : Type u) [Field K] : MixedForms K (K×K) K K :=
  cubicLieForms (LinearMap.fst K K K) ⟨(1,0),one_ne_zero⟩

def cubicLiePlaneForms (K : Type u) [Field K] : MixedForms K (K×K) K (K×K) :=
  cubicLieForms (LinearMap.id : (K×K)→ₗ[K](K×K)) ⟨(1,0),fun h=>one_ne_zero (congrArg Prod.fst h)⟩

theorem cubicLieLineForms_lie : (cubicLieLineForms K).LieCore := cubicLieForms_lie _ _
theorem cubicLiePlaneForms_lie : (cubicLiePlaneForms K).LieCore := cubicLieForms_lie _ _

theorem cubicLieLineForms_third :
    finrank K (thirdPower ((cubicLieLineForms K).productWith 0))=1 := by
  rw [←((cubicLieLineForms K).normalizedThirdOutputEquiv 0).finrank_eq]
  change finrank K (cubicLieForms (LinearMap.fst K K K) _).thirdOutput=1
  rw [cubicLieForms_thirdRange,LinearMap.range_eq_top.mpr LinearMap.fst_surjective,finrank_top,finrank_self]

theorem cubicLiePlaneForms_third :
    finrank K (thirdPower ((cubicLiePlaneForms K).productWith 0))=2 := by
  rw [←((cubicLiePlaneForms K).normalizedThirdOutputEquiv 0).finrank_eq]
  change finrank K (cubicLieForms (LinearMap.id : (K×K)→ₗ[K](K×K)) _).thirdOutput=2
  rw [cubicLieForms_thirdRange,LinearMap.range_id,finrank_top]
  simp

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.cubicAssocForms_assoc
#print axioms InvariantsUniversality.ActiveMiddle.cubicLieLineForms_third
#print axioms InvariantsUniversality.ActiveMiddle.cubicLiePlaneForms_third


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H]

theorem cubicAssoc_product_read (x y : K×K×K) :
    (cubicAssocForms K).productWith 0 x y=(0,x.1*y.1,x.1*y.2.1+x.2.1*y.1) := by
  rw [MixedForms.productWith_apply]
  change (0,x.1*y.1,0+y.2.1*x.1+x.2.1*y.1)=(0,x.1*y.1,x.1*y.2.1+x.2.1*y.1)
  rw [zero_add,mul_comm y.2.1 x.1]

theorem cubicLie_product_read {D : Type u} [AddCommGroup D] [Module K D]
    (d : (K×K)→ₗ[K]D) (hd : ∃ z,d z≠0)
    (F : (K×K)→ₗ[K](K×K)→ₗ[K]D) (x y : (K×K)×K×D) :
    (cubicLieForms d hd).productWith F x y =
      (0,planeDet K x.1 y.1,F x.1 y.1-y.2.1 • d x.1+x.2.1 • d y.1) := by
  rw [MixedForms.productWith_apply]
  change (0,planeDet K x.1 y.1,F x.1 y.1+ -(y.2.1 • d x.1)+x.2.1 • d y.1)=_
  rw [sub_eq_add_neg]

theorem no_common_rank_one_lie_host {q : H→ₗ[K]H→ₗ[K]H}
    [FiniteDimensional K (square q ⧸ centralSquare q)]
    (hq : LieLaw q) (hq4 : FourthZero q) (hr : finrank K (square q ⧸ centralSquare q)≤1)
    (f₁ : (K×K)×K×K →ₗ[K]H) (f₂ : (K×K)×K×(K×K) →ₗ[K]H)
    (hinj₁ : Function.Injective f₁) (hinj₂ : Function.Injective f₂)
    (h₁ : ∀ x y,f₁ ((cubicLieLineForms K).productWith 0 x y)=q (f₁ x) (f₁ y))
    (h₂ : ∀ x y,f₂ ((cubicLiePlaneForms K).productWith 0 x y)=q (f₂ x) (f₂ y)) : False := by
  let M₁ := cubicLieLineForms K
  let M₂ := cubicLiePlaneForms K
  have hr₁ : finrank K (square (M₁.productWith 0) ⧸ centralSquare (M₁.productWith 0))=1 :=
    (M₁.activeQuotientEquiv 0).finrank_eq.trans (finrank_self K)
  have hr₂ : finrank K (square (M₂.productWith 0) ⧸ centralSquare (M₂.productWith 0))=1 :=
    (M₂.activeQuotientEquiv 0).finrank_eq.trans (finrank_self K)
  have hLie₁ := M₁.productWith_lie 0 cubicLieLineForms_lie (fun _=>rfl)
  have hLie₂ := M₂.productWith_lie 0 cubicLiePlaneForms_lie (fun _=>rfl)
  have ht₁ := rank_one_lie_embedding_preserves_third_rank f₁ h₁ hinj₁ hLie₁ (M₁.productWith_fourth 0)
    hq hq4 hr₁ hr
  have ht₂ := rank_one_lie_embedding_preserves_third_rank f₂ h₂ hinj₂ hLie₂ (M₂.productWith_fourth 0)
    hq hq4 hr₂ hr
  have h : 1=2 := cubicLieLineForms_third.symm.trans (ht₁.trans (ht₂.symm.trans cubicLiePlaneForms_third))
  omega

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.no_common_rank_one_lie_host


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V W D P Y Z : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]
  [AddCommGroup P] [Module K P] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

structure ActiveCoreProjection (M : MixedForms K V W D) (C : MixedForms K P Y Z) where
  outer : V→ₗ[K]P
  middle : W→ₗ[K]Y
  middle_inj : Function.Injective middle
  top : M.thirdOutput→ₗ[K]Z
  top_inj : Function.Injective top
  B_read : ∀ x y,middle (M.bracket x y)=C.bracket (outer x) (outer y)
  L_read : ∀ x w,top ⟨M.left x w,M.left_mem_thirdOutput x w⟩=C.left (outer x) (middle w)
  R_read : ∀ w x,top ⟨M.right w x,M.right_mem_thirdOutput w x⟩=C.right (middle w) (outer x)

namespace ActiveCoreProjection
variable {M : MixedForms K V W D} {C : MixedForms K P Y Z}

def ofExactTopEmbedding (p : V→ₗ[K]P) (w : W→ₗ[K]Y) (e : Z→ₗ[K]D)
    (hw : Function.Injective w) (he : Function.Injective e) (hTop : e.range=M.thirdOutput)
    (hb : ∀ x y,w (M.bracket x y)=C.bracket (p x) (p y))
    (hl : ∀ x u,M.left x u=e (C.left (p x) (w u)))
    (hr : ∀ u x,M.right u x=e (C.right (w u) (p x))) :
    ActiveCoreProjection M C := by
  let e' := e.codRestrict M.thirdOutput (fun z=>hTop ▸ LinearMap.mem_range_self e z)
  have inj' : Function.Injective e' := fun _ _ h=>he (congrArg Subtype.val h)
  have sur' : Function.Surjective e' := by
    intro ⟨d,hd⟩
    rw [←hTop] at hd
    obtain ⟨z,hz⟩ := hd
    exact ⟨z,Subtype.ext hz⟩
  let E := LinearEquiv.ofBijective e' ⟨inj',sur'⟩
  have hval (v : M.thirdOutput) : e (E.symm v)=v.val :=
    congrArg Subtype.val (E.apply_symm_apply v)
  refine ⟨p,w,hw,E.symm.toLinearMap,E.symm.injective,hb,?_,?_⟩
  · intro x u
    exact he ((hval ⟨M.left x u,M.left_mem_thirdOutput x u⟩).trans (hl x u))
  · intro u x
    exact he ((hval ⟨M.right u x,M.right_mem_thirdOutput u x⟩).trans (hr u x))

def ofNullCut (T : M.NullCut) : ActiveCoreProjection M T.quotientForms where
  outer := T.kernel.mkQ
  middle := LinearMap.id
  middle_inj := fun _ _ h=>h
  top := LinearMap.id
  top_inj := fun _ _ h=>h
  B_read x y := (T.bracketOnCut_read x y).symm
  L_read x u := Subtype.ext (T.leftOnCut_read x u).symm
  R_read u x := Subtype.ext (T.rightOnCut_read u x).symm

def fromZeroMiddle [Subsingleton W] (M : MixedForms K V W D) (C : MixedForms K P Y Z) :
    ActiveCoreProjection M C where
  outer := 0
  middle := 0
  middle_inj := fun _ _ _=>Subsingleton.elim _ _
  top := 0
  top_inj := by
    have hle : M.thirdOutput≤⊥ := by
      apply Submodule.span_le.mpr
      rintro _ (⟨⟨x,w⟩,rfl⟩|⟨⟨w,x⟩,rfl⟩)
      · change M.left x w ∈ (⊥ : Submodule K D)
        rw [Subsingleton.elim w 0,map_zero]
        exact Submodule.zero_mem _
      · change M.right w x ∈ (⊥ : Submodule K D)
        rw [Subsingleton.elim w 0,map_zero,LinearMap.zero_apply]
        exact Submodule.zero_mem _
    intro x y _
    apply Subtype.ext
    have hx := hle x.property
    have hy := hle y.property
    rw [Submodule.mem_bot] at hx hy
    exact hx.trans hy.symm
  B_read := by simp
  L_read := by simp
  R_read := by simp

end ActiveCoreProjection

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.ActiveCoreProjection.ofExactTopEmbedding


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V W D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

namespace MixedForms
variable (M : MixedForms K V W D) (e : K≃ₗ[K]W)

def associative_rank_one_coreProjection
    (A : ScalarAssociativeCubicProfile (M.scalarBracket e) (M.scalarLeft e) (M.scalarRight e)) :
    ActiveCoreProjection M (cubicAssocForms K) := by
  let c := A.squareCoefficient
  let w := (LinearMap.mul K K c⁻¹).comp e.symm.toLinearMap
  let z := (LinearMap.id : K→ₗ[K]K).smulRight (c • A.actionVector)
  have hc := A.squareCoefficient_ne
  have hn : c • A.actionVector≠0 := A.cubeVector_ne
  have hw : Function.Injective w := by
    intro x y h
    apply e.symm.injective
    change c⁻¹ * e.symm x=c⁻¹ * e.symm y at h
    exact mul_left_cancel₀ (inv_ne_zero hc) h
  have hz : Function.Injective z := smul_left_injective K hn
  have hRange : M.thirdOutput=(M.scalarRight e).range :=
    M.thirdOutput_eq_scalarRightRange e
      (fun x=>by rw [A.left_read,←A.right_read]; exact LinearMap.mem_range_self _ _)
  have hE : z.range=M.thirdOutput := by
    rw [hRange]
    apply le_antisymm
    · rintro _ ⟨k,rfl⟩
      refine ⟨(k*c) • A.generator,?_⟩
      change M.scalarRight e ((k*c) • A.generator)=k • (c • A.actionVector)
      rw [A.right_read,map_smul,A.coord_generator,smul_eq_mul,mul_one,smul_smul]
    · rintro _ ⟨x,rfl⟩
      refine ⟨A.coord x/c,?_⟩
      change (A.coord x/c) • (c • A.actionVector)=M.scalarRight e x
      rw [smul_smul,div_mul_cancel₀ _ hc,A.right_read]
  refine ActiveCoreProjection.ofExactTopEmbedding A.coord w z hw hz hE ?_ ?_ ?_
  · intro x y
    change c⁻¹*(M.scalarBracket e x y)=A.coord x*A.coord y
    rw [A.bracket_read]
    change c⁻¹*(c*A.coord x*A.coord y)=A.coord x*A.coord y
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ hc,one_mul]
  · intro x u
    rw [M.left_scalar_read e,A.left_read]
    change e.symm u • (A.coord x • A.actionVector) =
      (c⁻¹*e.symm u*A.coord x) • (c • A.actionVector)
    rw [smul_smul,smul_smul]
    have hh : c⁻¹ * e.symm u * A.coord x * c = (c⁻¹*c)*(e.symm u*A.coord x) := by ac_rfl
    rw [hh,inv_mul_cancel₀ hc,one_mul]
  · intro u x
    rw [M.right_scalar_read e,A.right_read]
    change e.symm u • (A.coord x • A.actionVector) =
      (c⁻¹*e.symm u*A.coord x) • (c • A.actionVector)
    rw [smul_smul,smul_smul]
    have hh : c⁻¹ * e.symm u * A.coord x * c = (c⁻¹*c)*(e.symm u*A.coord x) := by ac_rfl
    rw [hh,inv_mul_cancel₀ hc,one_mul]

def lie_rank_one_lineProjection (h : M.LieCore)
    (A : ScalarLieRankOne (M.scalarBracket e) (M.scalarRight e)) :
    ActiveCoreProjection M (cubicLieLineForms K) := by
  let d := M.scalarRight e
  let Q := A.plane
  let f := Q.coord
  let z := (LinearMap.id : K→ₗ[K]K).smulRight (d Q.x)
  have hz : Function.Injective z := smul_left_injective K A.firstNonzero
  have hD (x : V) : d x=z ((f x).1) := by
    have hh := Q.action_read x
    rw [A.secondZero,smul_zero,add_zero] at hh
    exact hh
  have hRange : z.range=M.thirdOutput := by
    rw [M.thirdOutput_eq_lieRightRange e h]
    apply le_antisymm
    · rintro _ ⟨k,rfl⟩
      refine ⟨k • Q.x,?_⟩
      exact map_smul d _ _
    · rintro _ ⟨x,rfl⟩
      exact ⟨(f x).1,(hD x).symm⟩
  refine ActiveCoreProjection.ofExactTopEmbedding f e.symm.toLinearMap z e.symm.injective hz hRange ?_ ?_ ?_
  · intro x y
    change M.scalarBracket e x y=planeDet K (Q.coord x) (Q.coord y)
    exact Q.bracket_read x y
  · intro x u
    change M.left x u=z (-(e.symm u • (f x).1))
    rw [M.left_scalar_read e,M.lieScalar_actions e h,map_neg,map_smul,hD,smul_neg]
  · intro u x
    change M.right u x=z (e.symm u • (f x).1)
    rw [M.right_scalar_read e,map_smul,hD]

def lie_rank_one_planeProjection (h : M.LieCore)
    (A : ScalarLieRankTwo (M.scalarBracket e) (M.scalarRight e)) :
    ActiveCoreProjection M (cubicLiePlaneForms K) := by
  let d := M.scalarRight e
  let Q := A.plane
  let f := Q.coord
  let z := Q.top
  have hD (x : V) : d x=z (f x) := (LinearMap.congr_fun Q.top_comp_coord x).symm
  have hRange : z.range=M.thirdOutput := Q.top_range.trans (M.thirdOutput_eq_lieRightRange e h).symm
  refine ActiveCoreProjection.ofExactTopEmbedding f e.symm.toLinearMap z e.symm.injective
      A.independentOutputs hRange ?_ ?_ ?_
  · intro x y
    change M.scalarBracket e x y=planeDet K (Q.coord x) (Q.coord y)
    exact Q.bracket_read x y
  · intro x u
    change M.left x u=z (-(e.symm u • f x))
    rw [M.left_scalar_read e,M.lieScalar_actions e h,map_neg,map_smul,hD,smul_neg]
  · intro u x
    change M.right u x=z (e.symm u • f x)
    rw [M.right_scalar_read e,map_smul,hD]

end MixedForms

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.associative_rank_one_coreProjection
#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.lie_rank_one_lineProjection
#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.lie_rank_one_planeProjection


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Classical Cardinal
noncomputable section

variable {K : Type u} [Field K]
variable {a b : Cardinal.{u}}
variable {V W D P Y Z : Type u} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]
  [AddCommGroup P] [Module K P] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

theorem activeProjectedCore_receiver (ha : ℵ₀≤a)
    (S : Set (Array 2 b (ActiveCentralCarrier K a))) (hs : CentralBankReads K a b S)
    (M : MixedForms K V W D) (C₀ : MixedForms K P Y Z) (T : ActiveCoreProjection M C₀)
    [FiniteDimensional K P] [FiniteDimensional K Y] [FiniteDimensional K Z]
    (hV : Cardinal.mk V≤a) (hD : Cardinal.mk D≤a) (F : V→ₗ[K]V→ₗ[K]D) (isLie : Bool)
    (hF : isLie=true → (∀ x,F x x=0) ∧ ∀ x y,F x y= -F y x) :
    ∃ H∈S, ∃ f : (V×W×D)→ₗ[K]ActiveProfileHost K a b C₀.finiteFrameDimensions,
      Function.Injective f ∧
      ∀ x y,f (M.productWith F x y)=activeDecoderProduct ha C₀.finiteFrame H isLie (f x) (f y) := by
  let eV := (Module.finBasis K P).equivFun
  let eW := (Module.finBasis K Y).equivFun
  let eD := (Module.finBasis K Z).equivFun
  let n := C₀.finiteFrameDimensions
  let C : IndexedCubicCore K n := C₀.finiteFrame
  let qTop := eD.toLinearMap.comp T.top
  obtain ⟨d,hd,hDread⟩ := fullCentralEmbedding_extends_reserved_injection ha hD M.thirdOutput qTop
      (eD.injective.comp T.top_inj)
  let B := Basis.ofVectorSpace K V
  let jV := Classical.choice ((Cardinal.le_def _ _).mp (((Cardinal.mk_le_of_injective B.injective).trans hV).trans_eq
    (Cardinal.mk_ord_toType a).symm))
  obtain ⟨H,hH,j,hj,hg,hgLie⟩ := hs V _ B jV (F.compr₂ d)
  let G : ActiveNoise K a b→ₗ[K]ActiveNoise K a b→ₗ[K]ActiveCentralCarrier K a :=
    liftCentralEntries (if isLie then readAlternatingCentralTable H else readCentralTable H)
  have hG (x y : V) : d (F x y)=G (j x) (j y) := by
    cases isLie
    · exact (hg x y).symm
    · obtain ⟨ha,hs⟩ := hF rfl
      exact (hgLie (fun x=>by simp [LinearMap.compr₂_apply,ha])
        (fun x y=>by rw [LinearMap.compr₂_apply,LinearMap.compr₂_apply,hs x y,map_neg]) x y).symm
  let pV := eV.toLinearMap.comp T.outer
  let wV := eW.toLinearMap.comp T.middle
  let i := reservedTopInclusion (K:=K) ha n.down.2.2
  have hb (x y : V) : wV (M.bracket x y)=C.bracket (pV x) (pV y) := by
    have hh := C₀.reframeBracket_read eV eW (T.outer x) (T.outer y)
    change C.bracket (pV x) (pV y)=eW (C₀.bracket (T.outer x) (T.outer y)) at hh
    exact (hh.trans (congrArg eW (T.B_read x y).symm)).symm
  have hl (x : V) (w : W) : d (M.left x w)=i (C.left (pV x) (wV w)) := by
    have hh := C₀.reframeLeft_read eV eW eD (T.outer x) (T.middle w)
    change C.left (pV x) (wV w)=eD (C₀.left (T.outer x) (T.middle w)) at hh
    rw [hh,←T.L_read]
    exact hDread ⟨M.left x w,M.left_mem_thirdOutput x w⟩
  have hr (w : W) (x : V) : d (M.right w x)=i (C.right (wV w) (pV x)) := by
    have hh := C₀.reframeRight_read eV eW eD (T.middle w) (T.outer x)
    change C.right (wV w) (pV x)=eD (C₀.right (T.middle w) (T.outer x)) at hh
    rw [hh,←T.R_read]
    exact hDread ⟨M.right w x,M.right_mem_thirdOutput w x⟩
  refine ⟨H,hH,corePlusNoiseMap pV j wV d,
    corePlusNoiseMap_injective pV j wV d hj (eW.injective.comp T.middle_inj) hd,?_⟩
  exact corePlusNoiseMap_intertwines M C i (reservedTopInclusion_injective ha n.down.2.2)
    F G pV j wV d hb hl hr hG

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.activeProjectedCore_receiver


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing
open scoped Classical Cardinal
noncomputable section

variable {K : Type u} [Field K]
variable {a b : Cardinal.{u}}

def associativeCanonicalCode (K : Type u) [Field K] : CubicCoreCatalogue K :=
  ⟨(cubicAssocForms K).finiteFrameDimensions,(cubicAssocForms K).finiteFrame⟩

def lieLineCanonicalCode (K : Type u) [Field K] : CubicCoreCatalogue K :=
  ⟨(cubicLieLineForms K).finiteFrameDimensions,(cubicLieLineForms K).finiteFrame⟩

def liePlaneCanonicalCode (K : Type u) [Field K] : CubicCoreCatalogue K :=
  ⟨(cubicLiePlaneForms K).finiteFrameDimensions,(cubicLiePlaneForms K).finiteFrame⟩

def rankOneCanonicalCode (K : Type u) [Field K] (isLie wide : Bool) : CubicCoreCatalogue K :=
  if isLie then (if wide then liePlaneCanonicalCode K else lieLineCanonicalCode K) else associativeCanonicalCode K

theorem rankOneCanonicalCode_law (isLie wide : Bool) :
    if isLie then (rankOneCanonicalCode K isLie wide).2.LieCore
    else (rankOneCanonicalCode K isLie wide).2.AssociativeCore := by
  cases isLie with
  | false => exact (cubicAssocForms K).finiteFrame_assoc cubicAssocForms_assoc
  | true =>
    cases wide with
    | false => exact (cubicLieLineForms K).finiteFrame_lie cubicLieLineForms_lie
    | true => exact (cubicLiePlaneForms K).finiteFrame_lie cubicLiePlaneForms_lie

abbrev ActiveCanonicalHost (K : Type u) [Field K] (a b : Cardinal.{u}) (isLie wide : Bool) :=
  ActiveProfileHost K a b (rankOneCanonicalCode K isLie wide).1

def activeCanonicalProduct (ha : ℵ₀≤a) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie wide : Bool) :
    ActiveCanonicalHost K a b isLie wide→ₗ[K]ActiveCanonicalHost K a b isLie wide→ₗ[K]ActiveCanonicalHost K a b isLie wide :=
  activeDecoderProduct ha (rankOneCanonicalCode K isLie wide).2 H isLie

theorem activeCanonicalProduct_law (ha : ℵ₀≤a) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie wide : Bool) :
    if isLie then LieLaw (activeCanonicalProduct ha H isLie wide)
    else AssociativeLaw (activeCanonicalProduct ha H isLie wide) := by
  cases isLie with
  | false => exact activeDecoderProduct_assoc ha _ H (rankOneCanonicalCode_law false wide)
  | true => exact activeDecoderProduct_lie ha _ H (rankOneCanonicalCode_law true wide)

theorem activeCanonicalProduct_fourth (ha : ℵ₀≤a) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie wide : Bool) :
    FourthZero (activeCanonicalProduct ha H isLie wide) :=
  activeDecoderProduct_fourth ha _ H isLie

theorem activeCanonicalMiddle_finrank (isLie wide : Bool) :
    finrank K (Fin (rankOneCanonicalCode K isLie wide).1.down.2.1→K)=1 := by
  have h : finrank K (Fin (finrank K K)→K)=1 :=
    (Module.finBasis K K).equivFun.finrank_eq.symm.trans (finrank_self K)
  cases isLie <;> cases wide <;> exact h

theorem activeCanonicalProduct_middle (ha : ℵ₀≤a) (H : Array 2 b (ActiveCentralCarrier K a)) (isLie wide : Bool) :
    let p := activeCanonicalProduct ha H isLie wide
    FiniteDimensional K (ActiveMiddleCarrier p) ∧ finrank K (ActiveMiddleCarrier p)=1 := by
  let C := (rankOneCanonicalCode K isLie wide).2
  let F : ActiveNoise K a b→ₗ[K]ActiveNoise K a b→ₗ[K]ActiveCentralCarrier K a :=
    liftCentralEntries (if isLie then readAlternatingCentralTable H else readCentralTable H)
  let B := (activeProfileHostForms ha b C).activeQuotientEquiv (MixedForms.inflateNoise F)
  exact ⟨FiniteDimensional.of_injective B.toLinearMap B.injective,B.finrank_eq.trans (activeCanonicalMiddle_finrank isLie wide)⟩

section Original

variable {A P Y Z : Type u} [AddCommGroup A] [Module K A]
  [AddCommGroup P] [Module K P] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
variable {p : A→ₗ[K]A→ₗ[K]A}

theorem projectedCore_receives_original (ha : ℵ₀≤a)
    (S : Set (Array 2 b (ActiveCentralCarrier K a))) (hS : CentralBankReads K a b S)
    (T : LayerSplit p) (hLaw : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) (hA : Cardinal.mk A≤a)
    (C₀ : MixedForms K P Y Z) (R : ActiveCoreProjection (T.actualMixedForms hLaw h4) C₀)
    [FiniteDimensional K P] [FiniteDimensional K Y] [FiniteDimensional K Z]
    (isLie : Bool) (hL : isLie=true → LieLaw p) :
    ∃ H∈S,∃ f : A→ₗ[K]ActiveProfileHost K a b C₀.finiteFrameDimensions,
      Function.Injective f ∧ ∀ x y,f (p x y)=activeDecoderProduct ha C₀.finiteFrame H isLie (f x) (f y) := by
  let M := T.actualMixedForms hLaw h4
  have hAlt (e : isLie=true) : (∀ x,T.F x x=0) ∧ ∀ x y,T.F x y= -(T.F y x) := by
    have hf := (T.actualMixedForms_lie hLaw h4 (hL e)).2
    exact ⟨hf,activeCentral_alternating_skew _ hf⟩
  have hV : Cardinal.mk T.outer≤a := (Cardinal.mk_le_of_injective Subtype.val_injective).trans hA
  have hD : Cardinal.mk T.Central≤a := (Cardinal.mk_le_of_injective T.inD_injective).trans hA
  obtain ⟨H,hH,j,hj,hRead⟩ := activeProjectedCore_receiver ha S hS M C₀ R hV hD T.F isLie hAlt
  refine ⟨H,hH,j.comp T.join.symm.toLinearMap,hj.comp T.join.symm.injective,?_⟩
  intro x y
  have he : T.join.symm (p x y)=M.productWith T.F (T.join.symm x) (T.join.symm y) := by
    apply T.join.injective
    rw [LinearEquiv.apply_symm_apply,T.multiplication_intertwines hLaw h4,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change j (T.join.symm (p x y)) = _
  rw [he]
  exact hRead _ _

theorem rankOneCanonical_receives_original (ha : ℵ₀≤a)
    (S : Set (Array 2 b (ActiveCentralCarrier K a))) (hS : CentralBankReads K a b S)
    (isLie : Bool) (p : A→ₗ[K]A→ₗ[K]A) (h : if isLie then LieLaw p else AssociativeLaw p)
    (h4 : FourthZero p) (hA : Cardinal.mk A≤a)
    [FiniteDimensional K (ActiveMiddleCarrier p)] (hr : finrank K (ActiveMiddleCarrier p)≤1) :
    ∃ wide : Bool, (isLie=false → wide=false) ∧
      ∃ H∈S,∃ f : A→ₗ[K]ActiveCanonicalHost K a b isLie wide,
        Function.Injective f ∧ ∀ x y,f (p x y)=activeCanonicalProduct ha H isLie wide (f x) (f y) := by
  have hLaw : AssociativeLaw p ∨ LieLaw p := by
    cases isLie
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨T⟩ := layerSplit_exists p
  let M := T.actualMixedForms hLaw h4
  let _ : FiniteDimensional K T.middle :=
    FiniteDimensional.of_injective T.middleEquivQuotient.symm.toLinearMap T.middleEquivQuotient.symm.injective
  have hM : if isLie then M.LieCore else M.AssociativeCore := by
    cases isLie
    · exact T.actualMixedForms_assoc hLaw h4 h
    · exact (T.actualMixedForms_lie hLaw h4 h).1
  have hW : finrank K T.middle≤1 := T.middleEquivQuotient.finrank_eq ▸ hr
  cases isLie with
  | false =>
    refine ⟨false,fun _=>rfl,?_⟩
    have P : Nonempty (ActiveCoreProjection M (cubicAssocForms K)) := by
      by_cases hZ : finrank K T.middle=0
      · have := Module.finrank_zero_iff.mp hZ
        exact ⟨ActiveCoreProjection.fromZeroMiddle M (cubicAssocForms K)⟩
      · obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one (show finrank K T.middle=1 by omega)
        obtain ⟨C⟩ := M.scalar_assoc e hM
        exact ⟨M.associative_rank_one_coreProjection e C⟩
    obtain ⟨P⟩ := P
    exact projectedCore_receives_original ha S hS T hLaw h4 hA (cubicAssocForms K) P false (fun h=>Bool.noConfusion h)
  | true =>
    have P : Nonempty (ActiveCoreProjection M (cubicLieLineForms K)) ∨
        Nonempty (ActiveCoreProjection M (cubicLiePlaneForms K)) := by
      by_cases hZ : finrank K T.middle=0
      · have := Module.finrank_zero_iff.mp hZ
        exact Or.inl ⟨ActiveCoreProjection.fromZeroMiddle M (cubicLieLineForms K)⟩
      · obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one (show finrank K T.middle=1 by omega)
        rcases M.scalar_lie e hM with h₁|h₂
        · obtain ⟨C⟩ := h₁
          exact Or.inl ⟨M.lie_rank_one_lineProjection e hM C⟩
        · obtain ⟨C⟩ := h₂
          exact Or.inr ⟨M.lie_rank_one_planeProjection e hM C⟩
    rcases P with h₁|h₂
    · obtain ⟨P⟩ := h₁
      exact ⟨false,fun _=>rfl,projectedCore_receives_original ha S hS T hLaw h4 hA _ P true (fun _=>h)⟩
    · obtain ⟨P⟩ := h₂
      exact ⟨true,by decide,projectedCore_receives_original ha S hS T hLaw h4 hA _ P true (fun _=>h)⟩

end Original

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.rankOneCanonical_receives_original
#print axioms InvariantsUniversality.ActiveMiddle.activeCanonicalProduct_middle


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing IU.Root.Ch17.JointGroups
open scoped Classical Cardinal
noncomputable section

variable {K : Type u} [Field K]
variable {a b q : Cardinal.{u}}

abbrev ActiveBinaryNumber (a b : Cardinal.{u}) : Cardinal.{u} :=
  ArrayNumber 2 a b Bitslot.{u}

theorem activeBinaryCover_combine (hb : ℵ₀≤b) (hqb : q≤b)
    (hc : ArrayCover 2 a b Bitslot.{u} q) : ArrayCover 2 a b Bitslot.{u} 1 := by
  obtain ⟨S,hS,hCover⟩ := hc
  let A₀ : Array 2 a Bitslot.{u} := fun _=>⟨false⟩
  obtain ⟨H₀,hH₀,_⟩ := hCover A₀
  let _ : Nonempty (S×Slot b) := ⟨⟨H₀,hH₀⟩,zeroSlot hb⟩
  let e : (S×Slot b)↪Slot b :=
    Classical.choice ((Cardinal.le_def _ _).mp
      ((slot_card_pair hb (hS.trans hqb) (Cardinal.mk_ord_toType b).le).trans_eq (Cardinal.mk_ord_toType b).symm))
  let u := Function.invFun e
  have hu (v : S×Slot b) : u (e v)=v := Function.leftInverse_invFun e.injective v
  let D : Array 2 b Bitslot.{u} := fun v=>(u (v 0)).1.val (fun i=>(u (v i)).2)
  refine ⟨{D},by simp,?_⟩
  intro A
  obtain ⟨H,hH,l,hl⟩ := hCover A
  let H' : S := ⟨H,hH⟩
  refine ⟨D,Set.mem_singleton D,fun i x=>e (H',l i x),?_⟩
  intro x
  change (u (e (H',l 0 (x 0)))).1.val (fun i=>(u (e (H',l i (x i)))).2)=A x
  simp only [hu]
  exact hl x

theorem activeBinaryNumber_pos (ha : ℵ₀≤a) (hab : a≤b) : 1≤ActiveBinaryNumber a b := by
  obtain ⟨S,hS,hCover⟩ := (arrayCover_iff_number (r:=2) ha hab (X:=Bitslot.{u}) (ActiveBinaryNumber a b)).mpr le_rfl
  obtain ⟨H,hH,_⟩ := hCover (fun _=>⟨false⟩)
  have h : (1 : Cardinal.{u}) ≤ Cardinal.mk S :=
    Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨H,hH⟩⟩)
  exact h.trans hS

theorem activeBinaryNumber_one_or_above_host (ha : ℵ₀≤a) (hab : a≤b) :
    ActiveBinaryNumber a b=1 ∨ b<ActiveBinaryNumber a b := by
  by_cases h : ActiveBinaryNumber a b≤b
  · left
    have hcover := (arrayCover_iff_number (X:=Bitslot.{u}) (r:=2) ha hab _).mpr h
    have hc := activeBinaryCover_combine (ha.trans hab) le_rfl hcover
    exact le_antisymm ((arrayCover_iff_number (X:=Bitslot.{u}) (r:=2) ha hab _).mp hc) (activeBinaryNumber_pos ha hab)
  · exact Or.inr (lt_of_not_ge h)

inductive ActiveHostGrade
  | anyAlgebra
  | classThree
  | rankOneClassThree

section HostBudget
variable {A : Type u} [AddCommGroup A] [Module K A]

def CubicKind (isLie : Bool) (p : A→ₗ[K]A→ₗ[K]A) : Prop :=
  if isLie then LieLaw p else AssociativeLaw p

def ActiveHostGood (grade : ActiveHostGrade) (isLie : Bool) (p : A→ₗ[K]A→ₗ[K]A) : Prop :=
  match grade with
  | .anyAlgebra => True
  | .classThree => CubicKind isLie p ∧ FourthZero p
  | .rankOneClassThree => CubicKind isLie p ∧ FourthZero p ∧
      FiniteDimensional K (ActiveMiddleCarrier p) ∧ finrank K (ActiveMiddleCarrier p)≤1

def ActiveHostBudget (K : Type u) [Field K] (a b q : Cardinal.{u})
    (isLie smallGuest : Bool) (grade : ActiveHostGrade) : Prop :=
  ∃ (I : Type u) (H : I→Type u) (ag : ∀ i,AddCommGroup (H i)),
    let _ := ag
    ∃ (sm : ∀ i,Module K (H i)),
      let _ := sm
      ∃ p : ∀ i,H i→ₗ[K]H i→ₗ[K]H i,
        Cardinal.mk I≤q ∧ (∀ i,Cardinal.mk (H i)≤b ∧ ActiveHostGood grade isLie (p i)) ∧
        ∀ (G : Type u) [AddCommGroup G] [Module K G] (r : G→ₗ[K]G→ₗ[K]G),
          Cardinal.mk G≤a → CubicKind isLie r → FourthZero r →
          FiniteDimensional K (ActiveMiddleCarrier r) →
          (smallGuest=true → finrank K (ActiveMiddleCarrier r)≤1) →
          ∃ i, ∃ f : G→ₗ[K]H i,Function.Injective f ∧ ∀ x y,f (r x y)=p i (f x) (f y)

end HostBudget

theorem activeHostBudget_binary_lower (ha : ℵ₀≤a) (hab : a≤b) (hK : Cardinal.mk K≤a)
    {isLie small : Bool} {grade : ActiveHostGrade} (h : ActiveHostBudget K a b q isLie small grade) :
    ActiveBinaryNumber a b≤q := by
  obtain ⟨I,H,ag,sm,p,hI,hHost,hGuest⟩ := h
  let _ := ag
  let _ := sm
  have hc : ArrayCover 2 a b Bitslot.{u} (Cardinal.mk I) := by
    apply binaryCover_from_arbitrary_algebra_hosts H p (fun i=>(hHost i).1) isLie
    intro A
    have hLaw := binaryGuestProduct_allLaws (K:=K) A isLie
    have hMiddle := binaryGuestProduct_finite_middle (K:=K) A isLie
    have hk : CubicKind isLie (binaryGuestProduct (K:=K) A isLie) := by
      cases isLie
      · exact hLaw.1
      · exact hLaw.2.1 rfl
    exact hGuest _ _ (binaryGuestCarrier_card ha hK) hk hLaw.2.2 hMiddle.1
      (fun _=>hMiddle.2.trans_le zero_le)
  exact ((arrayCover_iff_number (X:=Bitslot.{u}) (r:=2) ha hab _).mp hc).trans hI

theorem activeHostBudget_forgetHost {isLie small : Bool} {g h : ActiveHostGrade}
    (hm : ∀ (A : Type u) [AddCommGroup A] [Module K A] (p : A→ₗ[K]A→ₗ[K]A),
      ActiveHostGood g isLie p → ActiveHostGood h isLie p)
    (h0 : ActiveHostBudget K a b q isLie small g) : ActiveHostBudget K a b q isLie small h := by
  obtain ⟨I,H,ag,sm,p,hI,hHost,hGuest⟩ := h0
  let _ := ag
  let _ := sm
  exact ⟨I,H,ag,sm,p,hI,fun i=>⟨(hHost i).1,hm _ _ (hHost i).2⟩,hGuest⟩

theorem activeHostBudget_budget_mono {isLie small : Bool} {g : ActiveHostGrade}
    {q' : Cardinal.{u}} (hq : q≤q') (h : ActiveHostBudget K a b q isLie small g) :
    ActiveHostBudget K a b q' isLie small g := by
  obtain ⟨I,H,ag,sm,p,hI,hHost,hGuest⟩ := h
  exact ⟨I,H,ag,sm,p,hI.trans hq,hHost,hGuest⟩

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.activeHostBudget_binary_lower
#print axioms InvariantsUniversality.ActiveMiddle.activeBinaryNumber_one_or_above_host


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module IU.Root.Packing IU.Root.Ch17.JointGroups
open scoped Classical Cardinal
noncomputable section

variable {K : Type u} [Field K]
variable {a b q : Cardinal.{u}}

theorem activeHostBudget_classThree_upper (ha : ℵ₀≤a) (hab : a≤b) (hK : Cardinal.mk K≤a)
    {δ : Cardinal.{u}} (hδ : δ≤a) (hBound : a≤2^δ) (hStable : b^δ=b)
    (isLie small : Bool) (hc : ArrayCover 2 a b Bitslot.{u} q) :
    ActiveHostBudget K a b q isLie small .classThree := by
  obtain ⟨S,hS,hRead⟩ := centralBank_of_binary ha hab hδ hBound hStable hK hc
  refine ⟨S,fun _=>AllCubicProfileHost K a b isLie,fun _=>inferInstance,fun _=>inferInstance,
    fun H=>allCubicProfileProduct ha H.val isLie,hS,?_,?_⟩
  · intro i
    exact ⟨allCubicProfileHost_card ha hab hK isLie,
      allCubicProfileProduct_law ha i.val isLie,allCubicProfileProduct_fourth ha i.val isLie⟩
  · intro A _ _ p hA h h4 hfin _
    let _ := hfin
    obtain ⟨H,hH,f,hf,hIn⟩ := allCubicProfile_receives_original_finite ha S hRead isLie p h h4 hA
    exact ⟨⟨H,hH⟩,f,hf,hIn⟩

theorem activeHostBudget_rankOne_assoc_upper (ha : ℵ₀≤a) (hab : a≤b) (hK : Cardinal.mk K≤a)
    {δ : Cardinal.{u}} (hδ : δ≤a) (hBound : a≤2^δ) (hStable : b^δ=b)
    (hc : ArrayCover 2 a b Bitslot.{u} q) :
    ActiveHostBudget K a b q false true .rankOneClassThree := by
  obtain ⟨S,hS,hRead⟩ := centralBank_of_binary ha hab hδ hBound hStable hK hc
  refine ⟨S,fun _=>ActiveCanonicalHost K a b false false,fun _=>inferInstance,fun _=>inferInstance,
    fun H=>activeCanonicalProduct ha H.val false false,hS,?_,?_⟩
  · intro i
    obtain ⟨hfd,hρ⟩ := activeCanonicalProduct_middle ha i.val false false
    exact ⟨activeProfileHost_card ha hab hK _,activeCanonicalProduct_law ha i.val false false,
      activeCanonicalProduct_fourth ha i.val false false,hfd,hρ.le⟩
  · intro A _ _ p hA h h4 hfin hr
    let _ := hfin
    obtain ⟨wide,hw,H,hH,f,hf,hIn⟩ := rankOneCanonical_receives_original ha S hRead false p h h4 hA (hr rfl)
    have hwide := hw rfl
    subst wide
    exact ⟨⟨H,hH⟩,f,hf,hIn⟩

theorem activeHostBudget_rankOne_lie_upper (ha : ℵ₀≤a) (hab : a≤b) (hK : Cardinal.mk K≤a)
    {δ : Cardinal.{u}} (hδ : δ≤a) (hBound : a≤2^δ) (hStable : b^δ=b)
    (hc : ArrayCover 2 a b Bitslot.{u} q) :
    ActiveHostBudget K a b (2*q) true true .rankOneClassThree := by
  obtain ⟨S,hS,hRead⟩ := centralBank_of_binary ha hab hδ hBound hStable hK hc
  have hSB : Cardinal.mk (Bitslot.{u}×S) ≤ 2*q := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    have h₂ : Cardinal.mk (Bitslot.{u})=2 := by simp
    rw [h₂]
    exact mul_le_mul' le_rfl hS
  refine ⟨Bitslot.{u}×S,fun c=>ActiveCanonicalHost K a b true c.1.down,
    fun _=>inferInstance,fun _=>inferInstance,
    fun c=>activeCanonicalProduct ha c.2.val true c.1.down,hSB,?_,?_⟩
  · intro i
    obtain ⟨hfd,hρ⟩ := activeCanonicalProduct_middle ha i.2.val true i.1.down
    exact ⟨activeProfileHost_card ha hab hK _,activeCanonicalProduct_law ha i.2.val true i.1.down,
      activeCanonicalProduct_fourth ha i.2.val true i.1.down,hfd,hρ.le⟩
  · intro A _ _ p hA h h4 hfin hr
    let _ := hfin
    obtain ⟨wide,_,H,hH,f,hf,hIn⟩ := rankOneCanonical_receives_original ha S hRead true p h h4 hA (hr rfl)
    exact ⟨(⟨wide⟩,⟨H,hH⟩),f,hf,hIn⟩

theorem activeHostBudget_rankOne_lie_two_lower (ha : ℵ₀≤a) (hK : Cardinal.mk K≤a)
    (h : ActiveHostBudget K a b q true true .rankOneClassThree) : (2:Cardinal.{u})≤q := by
  obtain ⟨I,H,ag,sm,p,hI,hHost,hGuest⟩ := h
  let _ := ag
  let _ := sm
  have hKK := slot_card_pair ha hK hK
  let M₁ := cubicLieLineForms K
  let M₂ := cubicLiePlaneForms K
  let p₁ := M₁.productWith 0
  let p₂ := M₂.productWith 0
  have h₁ : CubicKind true p₁ := M₁.productWith_lie 0 cubicLieLineForms_lie (fun _=>rfl)
  have h₂ : CubicKind true p₂ := M₂.productWith_lie 0 cubicLiePlaneForms_lie (fun _=>rfl)
  let E₁ := M₁.activeQuotientEquiv 0
  let E₂ := M₂.activeQuotientEquiv 0
  have hF₁ : FiniteDimensional K (ActiveMiddleCarrier p₁) :=
    FiniteDimensional.of_injective E₁.toLinearMap E₁.injective
  have hF₂ : FiniteDimensional K (ActiveMiddleCarrier p₂) :=
    FiniteDimensional.of_injective E₂.toLinearMap E₂.injective
  have hR₁ : finrank K (ActiveMiddleCarrier p₁)=1 := E₁.finrank_eq.trans (finrank_self K)
  have hR₂ : finrank K (ActiveMiddleCarrier p₂)=1 := E₂.finrank_eq.trans (finrank_self K)
  obtain ⟨i,f,hf,hfR⟩ := hGuest _ p₁ (slot_card_pair ha hKK hKK) h₁ (M₁.productWith_fourth 0)
    hF₁ (fun _=>hR₁.le)
  obtain ⟨j,g,hg,hgR⟩ := hGuest _ p₂ (slot_card_pair ha hKK (slot_card_pair ha hK hKK)) h₂ (M₂.productWith_fourth 0)
    hF₂ (fun _=>hR₂.le)
  have hij : i≠j := by
    intro he
    subst j
    have hh : LieLaw (p i) ∧ FourthZero (p i) ∧
      FiniteDimensional K (ActiveMiddleCarrier (p i)) ∧ finrank K (ActiveMiddleCarrier (p i))≤1 := (hHost i).2
    let _ := hh.2.2.1
    exact no_common_rank_one_lie_host hh.1 hh.2.1 hh.2.2.2 f g hf hg hfR hgR
  exact (Cardinal.two_le_iff.mpr ⟨i,j,hij⟩).trans hI

theorem printed_active_middle_universality (ha : ℵ₀≤a) (hab : a≤b) (hK : Cardinal.mk K≤a)
    {δ : Cardinal.{u}} (_hδ₀ : ℵ₀≤δ) (hδ : δ≤a) (hBound : a≤2^δ) (hStable : b^δ=b) :
    let u := ActiveBinaryNumber a b
    (u=1 ∨ b<u) ∧
    (∀ isLie small q,
      (ActiveHostBudget K a b q isLie small .classThree ↔ u≤q) ∧
      (ActiveHostBudget K a b q isLie small .anyAlgebra ↔ u≤q)) ∧
    (∀ q, ActiveHostBudget K a b q false true .rankOneClassThree ↔ u≤q) ∧
    (∀ q, ActiveHostBudget K a b q true true .rankOneClassThree ↔ max 2 u≤q) := by
  let u := ActiveBinaryNumber a b
  have hu := activeBinaryNumber_one_or_above_host ha hab
  have hcov : ArrayCover 2 a b Bitslot.{u} u := (arrayCover_iff_number ha hab u).mpr le_rfl
  have hcombine : 2*u≤max 2 u := by
    rcases hu with h|h
    · rw [show u=1 from h,mul_one]
      exact le_max_left _ _
    · have hi : ℵ₀≤u := (ha.trans hab).trans h.le
      rw [Cardinal.mul_eq_right hi (Cardinal.ofNat_lt_aleph0.le.trans hi) (by simp)]
      exact le_max_right _ _
  refine ⟨hu,?_,?_,?_⟩
  · intro isLie small q
    refine ⟨⟨activeHostBudget_binary_lower ha hab hK,?_⟩,⟨activeHostBudget_binary_lower ha hab hK,?_⟩⟩
    · intro hq
      exact activeHostBudget_budget_mono hq (activeHostBudget_classThree_upper ha hab hK hδ hBound hStable isLie small hcov)
    · intro hq
      exact activeHostBudget_forgetHost (by intros; exact True.intro)
        (activeHostBudget_budget_mono hq (activeHostBudget_classThree_upper ha hab hK hδ hBound hStable isLie small hcov))
  · intro q
    exact ⟨activeHostBudget_binary_lower ha hab hK,fun hq=>activeHostBudget_budget_mono hq
      (activeHostBudget_rankOne_assoc_upper ha hab hK hδ hBound hStable hcov)⟩
  · intro q
    exact ⟨fun h=>max_le (activeHostBudget_rankOne_lie_two_lower ha hK h) (activeHostBudget_binary_lower ha hab hK h),
      fun hq=>activeHostBudget_budget_mono (hcombine.trans hq)
        (activeHostBudget_rankOne_lie_upper ha hab hK hδ hBound hStable hcov)⟩

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.activeHostBudget_classThree_upper
#print axioms InvariantsUniversality.ActiveMiddle.activeHostBudget_rankOne_assoc_upper
#print axioms InvariantsUniversality.ActiveMiddle.activeHostBudget_rankOne_lie_upper
#print axioms InvariantsUniversality.ActiveMiddle.activeHostBudget_rankOne_lie_two_lower
#print axioms InvariantsUniversality.ActiveMiddle.printed_active_middle_universality
