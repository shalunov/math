import IU1581ActualPathLower
import IU1581WeakArrayToSortedPureActual
import IU1581PathNaturalFunctorCore
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

section

open scoped TensorProduct Cardinal BigOperators

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

section ActualCoordinateRetrieval

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {r : ℕ} (hr : 0 < r) {C : Type u} [AddCommGroup C]
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

def onlySegmentSlot (i : ℕ) : Segment i (i+1) := ⟨i,le_rfl,Nat.lt_succ_self i⟩

local instance singleSegment_subsingleton (i : ℕ) : Subsingleton (Segment i (i+1)) where
  allEq x y := Subtype.ext (by
    have hx := x.property
    have hy := y.property
    exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_lt_succ hx.2) hy.1)
      (Nat.le_trans (Nat.le_of_lt_succ hy.2) hx.1))

def singleSegmentUnit (i : ℕ) : X i ≃ₗ[ℤ] IntervalTensor X i (i+1) :=
  (PiTensorProduct.subsingletonEquiv (R:=ℤ) (s:=fun p : Segment i (i+1) => X p.val)
    (onlySegmentSlot i)).symm

theorem physicalEdge_ne_top (hr2 : 2 ≤ r) {i : ℕ} (hi : i < r) :
    physicalEdge hi ≠ topSlot hr := by
  intro h
  have hl := congrArg (fun p : Block r => p.lo.val) h
  have hh := congrArg (fun p : Block r => p.hi.val) h
  change i = 0 at hl
  change i+1 = r at hh
  omega

def axisToContracted {i : ℕ} (hi : i < r) (x : X i) : Contracted (C:=C) X hr :=
  contractWrite X hr (terminalContract X r a)
    (pathCell X (physicalEdge hi) (singleSegmentUnit X i x))

theorem axisToContracted_injective (hr2 : 2 ≤ r) {i : ℕ} (hi : i < r) :
    Function.Injective (axisToContracted X hr a hi) := by
  have htop : topSlot hr ≠ physicalEdge hi := Ne.symm (physicalEdge_ne_top hr hr2 hi)
  have he (z : IntervalTensor X i (i+1)) :
      eraseTop X hr (pathCell X (physicalEdge hi) z) = pathCell X (physicalEdge hi) z := by
    change pathCell X (physicalEdge hi) z - topInsert X hr (topRead X hr (pathCell X (physicalEdge hi) z)) = _
    change pathCell X (physicalEdge hi) z -
      topInsert X hr (pathCell X (physicalEdge hi) z (topSlot hr)) = _
    have hzero : topInsert X hr (pathCell X (physicalEdge hi) z (topSlot hr)) = 0 :=
      (congrArg (fun t => topInsert X hr t) (pathCell_other X htop z)).trans (map_zero _)
    exact (congrArg (fun v => pathCell X (physicalEdge hi) z - v) hzero).trans (sub_zero _)
  intro x y h
  apply (singleSegmentUnit X i).injective
  have e := congrArg (fun u : Contracted (C:=C) X hr => u.1.val (physicalEdge hi)) h
  change eraseTop X hr (pathCell X (physicalEdge hi) (singleSegmentUnit X i x)) (physicalEdge hi) =
    eraseTop X hr (pathCell X (physicalEdge hi) (singleSegmentUnit X i y)) (physicalEdge hi) at e
  rw [he, he] at e
  exact (pathCell_here X (physicalEdge hi) (singleSegmentUnit X i x)).symm.trans
    (e.trans (pathCell_here X (physicalEdge hi) (singleSegmentUnit X i y)))

theorem mk_axis_le_actualPathGroup (hr2 : 2 ≤ r) {i : ℕ} (hi : i < r) :
    let _ := contractedRing X hr (terminalContract X r a)
    Cardinal.mk (X i) ≤ Cardinal.mk (OnePlus (Contracted (C:=C) X hr)) := by
  let _ := contractedRing X hr (terminalContract X r a)
  let hn := actualPathCoordinate_nil X hr (terminalContract X r a)
  exact Cardinal.mk_le_of_injective ((onePlusOfNil_bijective hn).injective.comp
    (axisToContracted_injective X hr a hr2 hi))

theorem mk_output_le_actualPathGroup :
    let _ := contractedRing X hr (terminalContract X r a)
    Cardinal.mk C ≤ Cardinal.mk (OnePlus (Contracted (C:=C) X hr)) := by
  let _ := contractedRing X hr (terminalContract X r a)
  let hn := actualPathCoordinate_nil X hr (terminalContract X r a)
  have h : Function.Injective (fun c : C => ((0,c):Contracted (C:=C) X hr)) :=
    fun _ _ e => congrArg Prod.snd e
  exact Cardinal.mk_le_of_injective ((onePlusOfNil_bijective hn).injective.comp h)

end ActualCoordinateRetrieval

section AddFreshClassWitness

local instance fresh_segment_finite (i j : ℕ) : Finite (Segment i j) :=
  Finite.of_injective (fun p : Segment i j => (⟨p.val,p.property.2⟩ : Fin j))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

local instance fresh_segment_fintype (i j : ℕ) : Fintype (Segment i j) := Fintype.ofFinite _

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {r : ℕ} (hr : 0 < r) {C : Type u} [AddCommGroup C]
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

abbrev FreshAxes := fun i => X i × ℤ

def freshTensor :
    MultilinearMap ℤ (fun p : Segment 0 r => FreshAxes X p.val) (C × ℤ) :=
  (a.compLinearMap (fun p => LinearMap.fst ℤ (X p.val) ℤ)).prod
    ((MultilinearMap.mkPiRing ℤ (Segment 0 r) (1 : ℤ)).compLinearMap
      (fun p => LinearMap.snd ℤ (X p.val) ℤ))

include hr in
theorem freshTensor_left (x : ∀ p : Segment 0 r, X p.val) :
    freshTensor X a (fun p => (x p,0)) = (a x,0) := by
  let p : Segment 0 r := ⟨0, le_rfl, hr⟩
  have hz : (∏ _ : Segment 0 r, (0 : ℤ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ p) rfl
  change (a x, (∏ _ : Segment 0 r, (0 : ℤ)) • (1 : ℤ)) = (a x, 0)
  rw [hz, zero_smul]

theorem freshTensor_probe :
    (freshTensor X a (fun _ => (0,1))).2 = 1 := by
  change (∏ _ : Segment 0 r, (1 : ℤ)) • (1 : ℤ) = 1
  rw [Finset.prod_const_one, one_smul]

theorem mk_prod_int_le {A : Type u} {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hA : Cardinal.mk A ≤ k) : Cardinal.mk (A × ℤ) ≤ k := by
  rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_int,Cardinal.lift_aleph0]
  exact Cardinal.mul_le_of_le hk hA hk

end AddFreshClassWitness


end InvariantsUniversality.LastLayer1581

end
end

section

open scoped Cardinal TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Ch17.JointGroups IU.Root.Packing

universe u

def physicalEquivFin (r : ℕ) : Segment 0 r ≃ Fin r :=
  ⟨finOfPhysical,physicalOfFin,fun _ => rfl,fun _ => rfl⟩

section HostTensor

variable {r : ℕ} (hr : 0 < r) {b : Cardinal.{u}}
variable (H : SortedAddCode (multiTensorSignature r hr) b)

def modFinIndex (n : ℕ) : Fin r := ⟨n % r,Nat.mod_lt _ hr⟩

theorem modFinIndex_reads (i : Fin r) : modFinIndex hr i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

abbrev hostTensorFactor (i : Fin r) : Type u := (H.carrier (.inl ⟨i⟩)).verts

abbrev hostTensorOut : Type u := (H.carrier (.inr PUnit.unit)).verts

local instance hostFactorGroup (i : Fin r) : AddCommGroup (hostTensorFactor hr H i) :=
  (H.carrier (.inl ⟨i⟩)).agroup

local instance hostOutGroup : AddCommGroup (hostTensorOut hr H) := (H.carrier (.inr PUnit.unit)).agroup

abbrev pathHostAxis (n : ℕ) : Type u := hostTensorFactor hr H (modFinIndex hr n)

theorem slotCast_cancel {I : Type*} (V : I → Type u) [∀ i, AddCommGroup (V i)]
    {i j : I} (h : i = j) (x : V j) : slotCast V h (slotCast V h.symm x) = x := by
  subst j
  rfl

def rawHostOp :
    MultilinearMap ℤ (fun p : Segment 0 r => hostTensorFactor hr H (finOfPhysical p))
      (hostTensorOut hr H) :=
  MultilinearMap.domDomCongrLinearEquiv' ℤ ℤ (hostTensorFactor hr H) (hostTensorOut hr H)
    (physicalEquivFin r).symm (H.operate PUnit.unit)

theorem rawHostOp_apply (z : ∀ p : Segment 0 r, hostTensorFactor hr H (finOfPhysical p)) :
    rawHostOp hr H z = H.operate PUnit.unit (fun i => z (physicalOfFin i)) := rfl

def actualHostOp :
    MultilinearMap ℤ (fun p : Segment 0 r => pathHostAxis hr H p.val) (hostTensorOut hr H) :=
  (rawHostOp hr H).compLinearMap (fun p =>
    slotCast (hostTensorFactor hr H) (modFinIndex_reads hr (finOfPhysical p)))

def pathHostDatum : IntegralPathDatum.{u} r :=
  ⟨pathHostAxis hr H,fun n => hostFactorGroup hr H (modFinIndex hr n),
    hostTensorOut hr H,hostOutGroup hr H,actualHostOp hr H⟩

theorem pathHostAxis_size (n : ℕ) : Cardinal.mk (pathHostAxis hr H n) ≤ b :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)

theorem pathHostOut_size : Cardinal.mk (hostTensorOut hr H) ≤ b :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)

def freshPathHostDatum : IntegralPathDatum.{u} r :=
  ⟨FreshAxes (pathHostAxis hr H),fun _ => inferInstance,hostTensorOut hr H × ℤ,
    inferInstance,freshTensor (pathHostAxis hr H) (actualHostOp hr H)⟩

theorem freshPathHostSize (hb : ℵ₀ ≤ b) :
    let _ := (freshPathHostDatum hr H).ring hr
    Cardinal.mk (OnePlus ((freshPathHostDatum hr H).carrier hr)) ≤ b :=
  mk_actualPathGroup_le (FreshAxes (pathHostAxis hr H)) hr
    (freshTensor (pathHostAxis hr H) (actualHostOp hr H)) hb
    (fun n => mk_prod_int_le hb (pathHostAxis_size hr H n))
    (mk_prod_int_le hb (pathHostOut_size hr H))

def freshPathHostCode (hb : ℵ₀ ≤ b) (exactClass : Bool) : PathClassCode hr exactClass b := by
  let D := freshPathHostDatum hr H
  letI := D.ring hr
  let hG := freshPathHostSize hr H hb
  let C := OnePlus (D.carrier hr)
  refine ⟨normalGroup C hG,?_⟩
  let _ : Group (normalGroup C hG).verts := (normalGroup C hG).group
  refine ⟨D,⟨normalGroupIso hG⟩,fun _ => ?_⟩
  exact (actualIntegralTensor_nonzero_exact_class (FreshAxes (pathHostAxis hr H)) hr
    (freshTensor (pathHostAxis hr H) (actualHostOp hr H)) (fun _ => (0,1))
    (by
      intro he
      have h := congrArg Prod.snd he
      rw [freshTensor_probe] at h
      exact one_ne_zero h)).2

end HostTensor

end InvariantsUniversality.LastLayer1581

end
end

section

open scoped Cardinal TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Ch17.JointGroups IU.Root.Packing

universe u

section GuestTensor

variable {r : ℕ} (hr : 0 < r) (D : IntegralPathDatum.{u} r)

def pathSort : (multiTensorSignature r hr).sorts → Type u
  | .inl ⟨i⟩ => D.axis i.val
  | .inr _ => D.out

@[instance_reducible]
def pathSortGroup (s : (multiTensorSignature r hr).sorts) :
    AddCommGroup (pathSort hr D s) :=
  match s with
  | .inl ⟨i⟩ => D.axisGroup i.val
  | .inr _ => D.outGroup

attribute [local instance] pathSortGroup

def pathGuestOp (j : (multiTensorSignature r hr).Sym) :
    MultilinearMap ℤ (fun i => pathSort hr D ((multiTensorSignature r hr).input j i))
      (pathSort hr D ((multiTensorSignature r hr).output j)) := by
  letI := D.axisGroup
  letI := D.outGroup
  exact MultilinearMap.domDomCongrLinearEquiv' ℤ ℤ
    (fun p : Segment 0 r => D.axis p.val) D.out (physicalEquivFin r) D.tensor

theorem pathGuestOp_apply (j : (multiTensorSignature r hr).Sym)
    (x : ∀ i : Fin r, D.axis i.val) :
    pathGuestOp hr D j x = D.tensor (fun p => x (finOfPhysical p)) := rfl

variable {a : Cardinal.{u}} (G : BoundedGroup a)
variable (e : letI := G.group; letI := D.ring hr; OnePlus (D.carrier hr) ≃* G.verts)

include e in
theorem pathGuestSort_size (hr2 : 2 ≤ r) (s : (multiTensorSignature r hr).sorts) :
    Cardinal.mk (pathSort hr D s) ≤ a := by
  let _ := G.group
  let _ := D.axisGroup
  let _ := D.outGroup
  let _ := D.ring hr
  have hG : Cardinal.mk (OnePlus (D.carrier hr)) ≤ a :=
    (Cardinal.mk_congr e.toEquiv).trans_le
      ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a))
  cases s with
  | inl i =>
      exact (mk_axis_le_actualPathGroup D.axis hr D.tensor hr2 i.down.isLt).trans hG
  | inr i =>
      exact (mk_output_le_actualPathGroup D.axis hr D.tensor).trans hG

def pathGuestNormalized (hr2 : 2 ≤ r) : SortedAddCode (multiTensorSignature r hr) a :=
  normalizedSortedAdd (pathSort hr D) (pathGuestSort_size hr D G e hr2) (pathGuestOp hr D)

end GuestTensor

end InvariantsUniversality.LastLayer1581

end
end

section

open scoped TensorProduct Cardinal BigOperators

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups

universe u

theorem pure_of_left_inverse {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] A) (h : Function.LeftInverse g f) :
    PureAddEmbedding f.toAddMonoidHom :=
  pureAddEmbedding_with_leftInverse f.toAddMonoidHom g.toAddMonoidHom h

section AddFreshClassWitness

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {r : ℕ} (hr : 0 < r) {C : Type u} [AddCommGroup C]
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

theorem actualPath_embeds_into_exact_class :
    let _ := contractedRing X hr (terminalContract X r a)
    let _ := contractedRing (FreshAxes X) hr (terminalContract (FreshAxes X) r (freshTensor X a))
    ∃ e : OnePlus (Contracted (C:=C) X hr) →*
        OnePlus (Contracted (C:=C × ℤ) (FreshAxes X) hr), Function.Injective e ∧
      lower (OnePlus (Contracted (C:=C × ℤ) (FreshAxes X) hr)) (r-1) ≠ ⊥ := by
  let _ := contractedRing X hr (terminalContract X r a)
  let _ := contractedRing (FreshAxes X) hr (terminalContract (FreshAxes X) r (freshTensor X a))
  obtain ⟨e,he⟩ := actualTensorGroup_embeds X (FreshAxes X)
    (fun i => LinearMap.inl ℤ (X i) ℤ) hr (LinearMap.inl ℤ C ℤ) a (freshTensor X a)
    (freshTensor_left X hr a)
    (fun i _ => pure_of_left_inverse _ (LinearMap.fst ℤ (X i) ℤ) (fun _ => rfl))
    (fun _ _ h => congrArg Prod.fst h)
  refine ⟨e,he,?_⟩
  exact (actualIntegralTensor_nonzero_exact_class (FreshAxes X) hr (freshTensor X a)
    (fun _ => (0,1)) (by
      intro H
      have hz := congrArg Prod.snd H
      rw [freshTensor_probe] at hz
      exact one_ne_zero hz)).2

end AddFreshClassWitness


end InvariantsUniversality.LastLayer1581

end
end

section

open scoped Cardinal TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Ch17.JointGroups IU.Root.Packing

universe u

section Transport

attribute [local instance] pathSortGroup

variable {r : ℕ} (hr : 0 < r) (D : IntegralPathDatum.{u} r)
variable {b : Cardinal.{u}} (H : SortedAddCode (multiTensorSignature r hr) b)

local instance (n : ℕ) : AddCommGroup (D.axis n) := D.axisGroup n
local instance : AddCommGroup D.out := D.outGroup
local instance (i : Fin r) : AddCommGroup (hostTensorFactor hr H i) :=
  (H.carrier (.inl ⟨i⟩)).agroup
local instance : AddCommGroup (hostTensorOut hr H) := (H.carrier (.inr PUnit.unit)).agroup

def extendDecoder (f : ∀ i : Fin r, D.axis i.val →ₗ[ℤ] hostTensorFactor hr H i) (n : ℕ) :
    D.axis n →ₗ[ℤ] pathHostAxis hr H n :=
  if hn : n < r then
    (slotCast (hostTensorFactor hr H) (modFinIndex_reads hr (⟨n,hn⟩ : Fin r)).symm).comp (f ⟨n,hn⟩)
  else 0

theorem extendDecoder_recast
    (f : ∀ i : Fin r, D.axis i.val →ₗ[ℤ] hostTensorFactor hr H i) (p : Segment 0 r)
    (z : D.axis p.val) :
    slotCast (hostTensorFactor hr H) (modFinIndex_reads hr (finOfPhysical p))
      (extendDecoder hr D H f p.val z) = f (finOfPhysical p) z := by
  rw [extendDecoder,dite_eq_left p.property.2]
  exact slotCast_cancel (hostTensorFactor hr H) (modFinIndex_reads hr (finOfPhysical p))
    (f (finOfPhysical p) z)

theorem extendDecoder_pure
    (f : ∀ i : Fin r, D.axis i.val →ₗ[ℤ] hostTensorFactor hr H i)
    (hf : ∀ i, PureAddEmbedding (f i).toAddMonoidHom) (n : ℕ) (hn : n < r) :
    PureAddEmbedding (extendDecoder hr D H f n).toAddMonoidHom := by
  rw [extendDecoder,dite_eq_left hn]
  let e := modFinIndex_reads hr (⟨n,hn⟩ : Fin r)
  exact (pure_of_left_inverse (slotCast (hostTensorFactor hr H) e.symm)
    (slotCast (hostTensorFactor hr H) e) (slotCast_cancel _ e)).comp (hf ⟨n,hn⟩)

theorem actualHostOp_match (f : ∀ i : Fin r, D.axis i.val →ₗ[ℤ] hostTensorFactor hr H i)
    (out : D.out →ₗ[ℤ] hostTensorOut hr H)
    (hM : ∀ x : ∀ i : Fin r, D.axis i.val,
      H.operate PUnit.unit (fun i => f i (x i)) = out (pathGuestOp hr D PUnit.unit x))
    (z : ∀ p : Segment 0 r, D.axis p.val) :
    actualHostOp hr H (fun p => extendDecoder hr D H f p.val (z p)) = out (D.tensor z) := by
  refine Eq.trans ?_ (hM (fun i => z (physicalOfFin i)))
  apply congrArg (fun x : ∀ i : Fin r, hostTensorFactor hr H i => H.operate PUnit.unit x)
  exact funext fun i => extendDecoder_recast hr D H f (physicalOfFin i) (z (physicalOfFin i))

theorem actualPath_pure_sorted_host {a : Cardinal.{u}} (G : BoundedGroup a)
    (eG : letI := G.group; letI := D.ring hr; OnePlus (D.carrier hr) ≃* G.verts)
    (hr2 : 2 ≤ r) (hb : ℵ₀ ≤ b) (exactClass : Bool)
    (h : SortedPureReceives (pathGuestNormalized hr D G eG hr2) H) :
    G.receives (freshPathHostCode hr H hb exactClass).val := by
  let _ := G.group
  let _ := D.ring hr
  let k := pathGuestSort_size hr D G eG hr2
  let _ : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
  let _ : ∀ s, AddCommGroup (normalAnyAb (k s)).verts := fun s => (normalAnyAb (k s)).agroup
  let _ : ∀ s, AddCommGroup ((pathGuestNormalized hr D G eG hr2).carrier s).verts :=
    fun s => ((pathGuestNormalized hr D G eG hr2).carrier s).agroup
  let _ := (pathHostDatum hr H).ring hr
  let _ := (freshPathHostDatum hr H).ring hr
  let hFresh := freshPathHostSize hr H hb
  let _ : Group (normalGroup (OnePlus ((freshPathHostDatum hr H).carrier hr)) hFresh).verts :=
    (normalGroup _ hFresh).group
  obtain ⟨m,hm,hM⟩ := h
  let emb (s : (multiTensorSignature r hr).sorts) :=
    (m s).comp (normLinear (k s)).toLinearMap
  have hEmb (s : (multiTensorSignature r hr).sorts) :
      PureAddEmbedding (emb s).toAddMonoidHom :=
    (hm s).comp (pure_of_left_inverse (normLinear (k s)).toLinearMap
      (normLinear (k s)).symm.toLinearMap (normLinear (k s)).symm_apply_apply)
  let f : (i : Fin r) → D.axis i.val →ₗ[ℤ] hostTensorFactor hr H i :=
    fun i => emb (.inl ⟨i⟩)
  let out : D.out →ₗ[ℤ] hostTensorOut hr H := emb (.inr PUnit.unit)
  have hmatch (x : ∀ i : Fin r, D.axis i.val) :
      H.operate PUnit.unit (fun i => f i (x i)) = out (pathGuestOp hr D PUnit.unit x) := by
    have hh := hM PUnit.unit (fun i => normLinear (k (.inl ⟨i⟩)) (x i))
    change H.operate PUnit.unit (fun i => f i (x i)) =
      m (.inr PUnit.unit) (normLinear (k (.inr PUnit.unit)) (pathGuestOp hr D PUnit.unit
        (fun i => (normLinear (k (.inl ⟨i⟩))).symm (normLinear (k (.inl ⟨i⟩)) (x i))))) at hh
    refine hh.trans ?_
    apply congrArg (fun t : ∀ i : Fin r, D.axis i.val => out (pathGuestOp hr D PUnit.unit t))
    exact funext fun i => (normLinear (k (.inl ⟨i⟩))).symm_apply_apply (x i)
  obtain ⟨first,hfirst⟩ := actualTensorGroup_embeds D.axis (pathHostAxis hr H)
    (extendDecoder hr D H f) hr out D.tensor (actualHostOp hr H)
    (actualHostOp_match.{u,u} hr D H f out hmatch)
    (extendDecoder_pure hr D H f (fun i => hEmb (.inl ⟨i⟩))) (hEmb (.inr PUnit.unit)).1
  obtain ⟨second,hsecond,_⟩ := actualPath_embeds_into_exact_class
    (pathHostAxis hr H) hr (actualHostOp hr H)
  exact ⟨(normalGroupIso hFresh).toMonoidHom.comp (second.comp (first.comp eG.symm.toMonoidHom)),
    (normalGroupIso hFresh).injective.comp (hsecond.comp (hfirst.comp eG.symm.injective))⟩

end Transport

/-- The literal sorted pure cover gives the actual path-group internal cover,
with a single host per receiver and the same family bound. The new integral
coordinates witness exact class without changing sizes, and no guest is used in
choosing the host. -/
theorem sortedPureCover_gives_actualPathInternal {r : ℕ} (hr2 : 2 ≤ r)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (exactClass : Bool) (q : Cardinal.{u}) :
    let hr : 0 < r := by omega
    SortedPureCover (multiTensorSignature r hr) a b q →
      actualPathInternalCover hr exactClass a b q := by
  let hr : 0 < r := by omega
  let hb := ha.trans hab
  let guestData (G : PathClassCode hr exactClass a) := G.property.choose
  let guestIso (G : PathClassCode hr exactClass a) := G.property.choose_spec.1.some
  exact cofinalAt_of_coding
    (R := fun (G : PathClassCode hr exactClass a) (K : PathClassCode hr exactClass b) =>
      G.val.receives K.val)
    (S := SortedPureReceives (S:=multiTensorSignature r hr) (a:=a) (b:=b))
    (fun G : PathClassCode hr exactClass a =>
      pathGuestNormalized hr (guestData G) G.val (guestIso G) hr2)
    (fun H : SortedAddCode (multiTensorSignature r hr) b => freshPathHostCode hr H hb exactClass)
    (fun G H h => actualPath_pure_sorted_host hr (guestData G) H G.val
      (guestIso G) hr2 hb exactClass h) q


end InvariantsUniversality.LastLayer1581

end
end

section

open scoped Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

/-- The literal weak-array family supplies actual internal path-group hosts of the same size.
The additive step is countably closed; the final path-group embedding preserves the actual ring. -/
theorem weakCover_gives_actualPathInternal {r : ℕ} (hr2 : 2 ≤ r)
    {a b q : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (exactClass : Bool) :
    let hr : 0 < r := by omega
    WeakArrayCover r a b q → actualPathInternalCover hr exactClass a b q := by
  intro hr h
  have hPure : SortedPureCover (multiTensorSignature r hr) a b q :=
    weakArrayCover_gives_sortedPureActualTensor hr ha hab hpow q h
  exact (sortedPureCover_gives_actualPathInternal hr2 ha hab exactClass q) hPure


end InvariantsUniversality.LastLayer1581

end
end

section

open scoped Cardinal
noncomputable section
namespace InvariantsUniversality.LastLayer1581
open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups
universe u

def actualPathInternalNumber {r : ℕ} (hr : 0 < r)
    (exactClass : Bool) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | actualPathInternalCover hr exactClass a b q}

def actualPathExternalNumber {r : ℕ} (hr : 0 < r)
    (exactClass : Bool) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | actualPathExternalCover hr exactClass a b q}

/-- The two path-group width equalities in Theorem 15.8.1,
with the original concrete internal and arbitrary external covers. -/
theorem printed_1581_exact_path_arm_width {r : ℕ} (hr2 : 2 ≤ r)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (exactClass : Bool) :
    let hr : 0 < r := by omega
    actualPathExternalNumber hr exactClass a b = WeakArrayNumber r a b ∧
      actualPathInternalNumber hr exactClass a b = WeakArrayNumber r a b := by
  let hr : 0 < r := by omega
  have pUp (q : Cardinal.{u}) : WeakArrayCover r a b q →
      actualPathInternalCover hr exactClass a b q :=
    weakCover_gives_actualPathInternal hr2 ha hab hpow exactClass
  have pOut (q : Cardinal.{u}) : actualPathInternalCover hr exactClass a b q →
      actualPathExternalCover hr exactClass a b q := actualPathExternal_of_internal hr exactClass q
  have pLow (q : Cardinal.{u}) : actualPathExternalCover hr exactClass a b q →
      WeakArrayCover r a b q := actualPathExternalCover_gives_weak hr ha exactClass q
  have pe : {q | actualPathExternalCover hr exactClass a b q} = {q | WeakArrayCover r a b q} :=
    Set.ext fun q => ⟨pLow q,fun h => pOut q (pUp q h)⟩
  have pi : {q | actualPathInternalCover hr exactClass a b q} = {q | WeakArrayCover r a b q} :=
    Set.ext fun q => ⟨fun h => pLow q (pOut q h),pUp q⟩
  exact ⟨congrArg sInf pe, congrArg sInf pi⟩

end InvariantsUniversality.LastLayer1581
end
end

#print axioms InvariantsUniversality.LastLayer1581.sortedPureCover_gives_actualPathInternal
#print axioms InvariantsUniversality.LastLayer1581.weakCover_gives_actualPathInternal
#print axioms InvariantsUniversality.LastLayer1581.printed_1581_exact_path_arm_width
