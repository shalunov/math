module
public import JointGroupsUnrestrictedInternalExact
public import UniformArrayWeakExact
public import JointGroupsBoundedTensorPaddingExact

@[expose] public section
open scoped Cardinal DirectSum Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem intCyclicOne_nonzero_of_two {m : ℕ} (hm : 2 ≤ m) : intCyclicOne m ≠ 0 := by
  intro h
  change QuotientAddGroup.mk' (AddSubgroup.zmultiples (m : ℤ)) 1 = 0 at h
  have hmem := (QuotientAddGroup.eq_zero_iff _).mp h
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hd : (m : ℤ) ∣ (1 : ℤ) := ⟨k,by
    have h' : k * (m : ℤ) = 1 := hk
    rw [mul_comm]
    exact h'.symm⟩
  have hN : m ∣ (1 : ℕ) := Int.natCast_dvd_natCast.mp hd
  have h := Nat.dvd_one.mp hN
  omega

section Paint
variable {a : Cardinal.{u}} (m : ℕ) (T : Array 2 a (Slot a))

abbrev MarkedColorSpace := Slot a →₀ IntCyclic m
abbrev MarkedInputSpace := ⨁ _ : Slot a, IntCyclic m

theorem markedColorSpace_killed (x : MarkedColorSpace (a:=a) m) : m • x = 0 := by
  ext p
  exact intCyclic_nsmul m (x p)

theorem markedInputSpace_killed (x : MarkedInputSpace (a:=a) m) : m • x = 0 := by
  apply DFinsupp.ext
  intro p
  exact intCyclic_nsmul m (x p)

def commutatorPaint (z : Slot a) : MarkedColorSpace (a:=a) m :=
  Finsupp.single z (intCyclicOne m)

def weakPaintForm : MarkedInputSpace (a:=a) m →+ MarkedInputSpace (a:=a) m →+ MarkedColorSpace (a:=a) m :=
  @formsOnCyclicSums (Slot a) (Slot a) (Classical.decEq _) (Classical.decEq _) _ _
    (fun _ => m) (fun _ => m) (fun i j => commutatorPaint m (T (twoRecord i j)))

abbrev WeakPaintGroup := PairingGroup (weakPaintForm m T)

def markedInputGen (x : Slot a) : MarkedInputSpace (a:=a) m :=
  letI : DecidableEq (Slot a) := Classical.decEq _
  DirectSum.of (fun _ => IntCyclic m) x (intCyclicOne m)

def weakPaintRow (i : Slot a) : WeakPaintGroup m T := ⟨markedInputGen m i,0,0⟩
def weakPaintCol (j : Slot a) : WeakPaintGroup m T := ⟨0,markedInputGen m j,0⟩

theorem weakPaint_commutator (i j : Slot a) :
    ⁅weakPaintRow m T i,weakPaintCol m T j⁆ =
      PairingGroup.centerEmbedding (weakPaintForm m T) (Multiplicative.ofAdd (commutatorPaint m (T (twoRecord i j)))) := by
  rw [PairingGroup.commutator_coordinates]
  refine PairingGroup.extensionality ?_ ?_ ?_
  · rfl
  · rfl
  change weakPaintForm m T (markedInputGen m i) (markedInputGen m j) - weakPaintForm m T 0 0 = _
  rw [map_zero,sub_zero]
  have h := @formsOnCyclicSums_generator (Slot a) (Slot a) (Classical.decEq _) (Classical.decEq _) _ _
    (fun _ => m) (fun _ => m) (fun i j => commutatorPaint m (T (twoRecord i j))) i j
  change weakPaintForm m T (markedInputGen m i) (markedInputGen m j) = commutatorPaint m (T (twoRecord i j))
  have hK : (m : ℤ) • commutatorPaint m (T (twoRecord i j)) = 0 := by
    simpa only [natCast_zsmul] using markedColorSpace_killed m (commutatorPaint m (T (twoRecord i j)))
  have hc : clippedValue m m (commutatorPaint m (T (twoRecord i j))) =
      commutatorPaint m (T (twoRecord i j)) := by simp [clippedValue,hK]
  exact h.trans hc

theorem weakPaintGroup_card (ha : ℵ₀ ≤ a) : Cardinal.mk (WeakPaintGroup m T) ≤ a := by
  have hI : Cardinal.mk (MarkedInputSpace (a:=a) m) ≤ a :=
    cyclicSum_card_le _ ha (Cardinal.mk_ord_toType a).le
  let : Infinite (Slot a) := Cardinal.infinite_iff.mpr ((Cardinal.mk_ord_toType a).symm ▸ ha)
  have hK : Cardinal.lift.{u} (Cardinal.mk (IntCyclic m)) ≤ a := by
    let : Countable (IntCyclic m) := intCyclic_countable m
    have hh := Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α:=IntCyclic m))
    exact (hh.trans_eq Cardinal.lift_aleph0).trans ha
  have hF : Cardinal.mk (MarkedColorSpace (a:=a) m) ≤ a := by
    obtain hs | hN := subsingleton_or_nontrivial (IntCyclic m)
    · let : Subsingleton (IntCyclic m) := hs
      have h1 : Cardinal.mk (MarkedColorSpace (a:=a) m) ≤ 1 := by simp
      exact h1.trans (Cardinal.one_le_aleph0.trans ha)
    · let : Nontrivial (IntCyclic m) := hN
      rw [MarkedColorSpace,Cardinal.mk_finsupp_lift_of_infinite,Cardinal.lift_id',Cardinal.mk_ord_toType]
      exact max_le le_rfl hK
  let e : WeakPaintGroup m T ≃
      (MarkedInputSpace (a:=a) m × MarkedInputSpace (a:=a) m) × MarkedColorSpace (a:=a) m :=
    ⟨fun x => ((x.left,x.right),x.center),fun x => ⟨x.1.1,x.1.2,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Cardinal.mk_congr e]
  exact slot_card_pair ha (slot_card_pair ha hI hI) hF

theorem weakPaint_derived_killed : ExponentDivides m (commutator (WeakPaintGroup m T)) := by
  intro x
  obtain ⟨d,hd⟩ := PairingGroup.commutator_le_centerEmbedding (t:=weakPaintForm m T) x.property
  apply Subtype.ext
  change x.val ^ m = 1
  have hk : d ^ m = 1 := markedColorSpace_killed m d.toAdd
  rw [← hd,← map_pow,hk,map_one]

theorem weakPaint_exponent {e : ℕ} (he : m ∣ e) (hc : m ∣ e.choose 2) :
    ExponentDivides e (WeakPaintGroup m T) := by
  intro x
  apply PairingGroup.extensionality
  · rw [PairingGroup.pow_left]
    exact nsmul_zero_of_dvd (markedInputSpace_killed m x.left) he
  · rw [PairingGroup.pow_right]
    exact nsmul_zero_of_dvd (markedInputSpace_killed m x.right) he
  · rw [PairingGroup.pow_center,nsmul_zero_of_dvd (markedColorSpace_killed m x.center) he,
      nsmul_zero_of_dvd (markedColorSpace_killed m _) hc,zero_add]
    rfl

def weakPaintGroupCode (ha : ℵ₀ ≤ a) : BoundedGroup a :=
  normalGroup _ (weakPaintGroup_card m T ha)
end Paint

section Read
variable {a b : Cardinal.{u}} (H : BoundedGroup b)
local instance arbitraryCommReadingGroup : Group H.verts := H.group

def arbitraryCommArg (x : Slot b) : H.verts :=
  letI : Nonempty H.verts := ⟨1⟩
  Function.invFun Subtype.val x

theorem arbitraryCommArg_val (x : H.verts) : arbitraryCommArg H x.val = x := by
  let : Nonempty H.verts := ⟨1⟩
  exact Function.leftInverse_invFun Subtype.val_injective x

def arbitraryCommArray : Array 2 b (Slot b) :=
  fun v => (⁅arbitraryCommArg H (v 0),arbitraryCommArg H (v 1)⁆ : H.verts).val

theorem weakPaintArray_recovers (ha : ℵ₀ ≤ a) {m : ℕ} (hm : 2 ≤ m) (T : Array 2 a (Slot a))
    (h : (weakPaintGroupCode m T ha).receives H) : WeakArrayReceives T (arbitraryCommArray H) := by
  let : Group (weakPaintGroupCode m T ha).verts := (weakPaintGroupCode m T ha).group
  let : Group (normalGroup (WeakPaintGroup m T) (weakPaintGroup_card m T ha)).verts :=
    (normalGroup (WeakPaintGroup m T) (weakPaintGroup_card m T ha)).group
  obtain ⟨e,he⟩ := h
  let E := e.comp (normalGroupIso (weakPaintGroup_card m T ha)).toMonoidHom
  have hE := he.comp (normalGroupIso (weakPaintGroup_card m T ha)).injective
  let l : Fin 2 → Slot a → Slot b := twoRecord (fun i => (E (weakPaintRow m T i)).val)
    (fun j => (E (weakPaintCol m T j)).val)
  let o : Slot a ↪ Slot b :=
    ⟨fun p => (E (PairingGroup.centerEmbedding _ (Multiplicative.ofAdd (commutatorPaint m p)))).val,
      Subtype.val_injective.comp (hE.comp (PairingGroup.centerEmbedding_injective.comp
        (Finsupp.single_left_injective (intCyclicOne_nonzero_of_two hm))))⟩
  refine ⟨l,o,fun w => ?_⟩
  change (⁅arbitraryCommArg H (E (weakPaintRow m T (w 0))).val,
    arbitraryCommArg H (E (weakPaintCol m T (w 1))).val⁆ : H.verts).val = o (T w)
  rw [arbitraryCommArg_val,arbitraryCommArg_val,← map_commutatorElement,weakPaint_commutator,twoRecord_eta]
  rfl
end Read

#print axioms weakPaintArray_recovers
end
end IU.Root.Ch17.JointGroups
