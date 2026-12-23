module
public import JointGroupsArbitraryCyclicStagesExact
public import JointGroupsPairingExact
public import JointGroupsBoundedCodeExact
public import JointGroupsCyclicSizeExact

@[expose] public section
open scoped Cardinal DirectSum commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def WeakTableReceives {a b : Cardinal.{u}} (A : TableCode a.ord.ToType a)
    (B : TableCode b.ord.ToType b) : Prop :=
  ∃ (f : A.rows ↪ B.rows) (g : A.cols ↪ B.cols) (p : a.ord.ToType ↪ b.ord.ToType),
    ∀ i j, B.val (f i) (g j) = p (A.val i j)

def WeakTableCover {I : Type u} (J : ExceptionIdeal I) (a b : I → Cardinal.{u})
    (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i (A : TableCode (a i).ord.ToType (a i)) (B : TableCode (b i).ord.ToType (b i)) =>
    WeakTableReceives A B) q

def AllClassTwoCover {I : Type u} (J : ExceptionIdeal I) (a b : I → Cardinal.{u})
    (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i (G : ClassTwoCode (a i)) (H : ClassTwoCode (b i)) =>
    G.val.receives H.val) q

section WeakGuest
variable {a : Cardinal.{u}} (A : TableCode a.ord.ToType a)

def weakColor (p : a.ord.ToType) : a.ord.ToType →₀ ℤ := Finsupp.single p 1

theorem weakColor_injective : Function.Injective (@weakColor a) :=
  Finsupp.single_left_injective (by decide : (1 : ℤ) ≠ 0)

def weakGuestForm :
    (⨁ _ : A.rows, IntCyclic 0) →+ (⨁ _ : A.cols, IntCyclic 0) →+ (a.ord.ToType →₀ ℤ) :=
  @formsOnCyclicSums A.rows A.cols (Classical.decEq _) (Classical.decEq _) _ _
    (fun _ => 0) (fun _ => 0) (fun i j => weakColor (A.val i j))

abbrev WeakGuestGroup := PairingGroup (weakGuestForm A)

theorem weakGuestGroup_card (ha : ℵ₀ ≤ a) : Cardinal.mk (WeakGuestGroup A) ≤ a := by
  have hI : Cardinal.mk A.rows ≤ a := (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a)
  have hJ : Cardinal.mk A.cols ≤ a := (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a)
  have hQ : Infinite a.ord.ToType := Cardinal.infinite_iff.mpr ((Cardinal.mk_ord_toType a).symm ▸ ha)
  have hD : Cardinal.mk (a.ord.ToType →₀ ℤ) ≤ a := by
    rw [Cardinal.mk_finsupp_lift_of_infinite,Cardinal.lift_id',Cardinal.mk_ord_toType,
      Cardinal.mk_int,Cardinal.lift_aleph0,max_eq_left ha]
  let e : WeakGuestGroup A ≃
      ((⨁ _ : A.rows, IntCyclic 0) × (⨁ _ : A.cols, IntCyclic 0)) × (a.ord.ToType →₀ ℤ) :=
    ⟨fun x => ((x.left,x.right),x.center),fun x => ⟨x.1.1,x.1.2,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  simp only [Cardinal.mk_congr e,Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul'
    ((mul_le_mul' (cyclicSum_card_le _ ha hI) (cyclicSum_card_le _ ha hJ)).trans_eq (Cardinal.mul_eq_self ha))
    hD).trans_eq (Cardinal.mul_eq_self ha)

def weakGuestCode (ha : ℵ₀ ≤ a) : ClassTwoCode a :=
  ⟨normalGroup (WeakGuestGroup A) (weakGuestGroup_card A ha),
    normalGroup_classTwo _ PairingGroup.classTwo⟩

def zeroOrderUnit {I : Type u} (i : I) : ⨁ _ : I, IntCyclic 0 :=
  letI : DecidableEq I := Classical.decEq I
  DirectSum.of (fun _ : I => IntCyclic 0) i (intCyclicOne 0)

theorem zeroOrderUnit_injective {I : Type u} : Function.Injective (zeroOrderUnit (I:=I)) := by
  let : DecidableEq I := Classical.decEq I
  have H : intCyclicOne 0 ≠ 0 := fun h => by
    -- The quotient kills only zero, so the class of one is nonzero.
    change QuotientAddGroup.mk' (AddSubgroup.zmultiples (0 : ℤ)) 1 = 0 at h
    rw [show AddSubgroup.zmultiples (0 : ℤ) = ⊥ by
      ext x; rw [AddSubgroup.mem_zmultiples_iff]; simp [eq_comm]] at h
    exact one_ne_zero ((QuotientAddGroup.eq_zero_iff _).mp h)
  exact DFinsupp.single_left_injective (fun _ => H)

def weakRow (i : A.rows) : WeakGuestGroup A := ⟨zeroOrderUnit i,0,0⟩
def weakCol (j : A.cols) : WeakGuestGroup A := ⟨0,zeroOrderUnit j,0⟩

theorem weakRow_injective : Function.Injective (weakRow A) :=
  fun _ _ h => zeroOrderUnit_injective (congrArg PairingGroup.left h)

theorem weakCol_injective : Function.Injective (weakCol A) :=
  fun _ _ h => zeroOrderUnit_injective (congrArg PairingGroup.right h)

theorem weakUnits_commutator (i : A.rows) (j : A.cols) :
    ⁅weakRow A i,weakCol A j⁆ =
      PairingGroup.centerEmbedding (weakGuestForm A) (Multiplicative.ofAdd (weakColor (A.val i j))) := by
  rw [PairingGroup.commutator_coordinates]
  refine PairingGroup.extensionality rfl rfl ?_
  change weakGuestForm A (zeroOrderUnit i) (zeroOrderUnit j) - weakGuestForm A 0 0 = _
  rw [map_zero,sub_zero]
  have he := @formsOnCyclicSums_generator A.rows A.cols (Classical.decEq _) (Classical.decEq _) _ _
    (fun _ : A.rows => 0) (fun _ : A.cols => 0)
    (fun i j => weakColor (A.val i j)) i j
  change weakGuestForm A (zeroOrderUnit i) (zeroOrderUnit j) = weakColor (A.val i j)
  have hw : clippedValue 0 0 (weakColor (A.val i j)) = weakColor (A.val i j) := by simp [clippedValue]
  exact he.trans hw
end WeakGuest

def weakHostTable {b : Cardinal.{u}} (H : ClassTwoCode b) : TableCode b.ord.ToType b :=
  letI := H.val.group
  ⟨H.val.verts,H.val.verts,fun a c => (⁅a,c⁆ : H.val.verts).val⟩

theorem weakHostTable_recovers {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (A : TableCode a.ord.ToType a)
    (H : ClassTwoCode b) (h : (weakGuestCode A ha).val.receives H.val) :
    WeakTableReceives A (weakHostTable H) := by
  let : Group H.val.verts := H.val.group
  let : Group (weakGuestCode A ha).val.verts := (weakGuestCode A ha).val.group
  let : Group (normalGroup (WeakGuestGroup A) (weakGuestGroup_card A ha)).verts :=
    (normalGroup (WeakGuestGroup A) (weakGuestGroup_card A ha)).group
  let g := h.choose.comp (normalGroupIso (weakGuestGroup_card A ha)).toMonoidHom
  have hg : Function.Injective g := h.choose_spec.comp (normalGroupIso (weakGuestGroup_card A ha)).injective
  refine ⟨⟨fun i => g (weakRow A i),hg.comp (weakRow_injective A)⟩,
    ⟨fun j => g (weakCol A j),hg.comp (weakCol_injective A)⟩,
    ⟨fun p => (g (PairingGroup.centerEmbedding _ (Multiplicative.ofAdd (weakColor p)))).val,?_⟩,?_⟩
  · exact Subtype.val_injective.comp (hg.comp (PairingGroup.centerEmbedding_injective.comp weakColor_injective))
  · intro i j
    change (⁅g (weakRow A i),g (weakCol A j)⁆ : H.val.verts).val = _
    rw [← map_commutatorElement,weakUnits_commutator]
    rfl

theorem all_classTwo_cover_reads_weak {I : Type u} (J : ExceptionIdeal I)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (q : Cardinal.{u}) :
    AllClassTwoCover J a b q → WeakTableCover J a b q :=
  joint_cover_of_coding J (fun i A => weakGuestCode A (ha i)) (fun _ H => weakHostTable H)
    (fun i A H => weakHostTable_recovers (ha i) A H) q

#print axioms all_classTwo_cover_reads_weak
end
end IU.Root.Ch17.JointGroups
