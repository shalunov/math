module
public import JointGroupsPrimeTableExact

@[expose] public section
open scoped Cardinal DirectSum commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem primeColorOne_ne_zero {p : ℕ} (hp : p.Prime) :
    (cyclicToPrimeColor.{u} hp.pos (intCyclicOne p)).val ≠ 0 := by
  intro h
  have h' : cyclicToPrimeColor.{u} hp.pos (intCyclicOne p) = 0 := Subtype.ext h
  have h₁ := (cyclicToPrimeColor.{u} hp.pos).injective (h'.trans (map_zero _).symm)
  have hc : (1 : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := (QuotientAddGroup.eq_zero_iff 1).mp h₁
  have hdiv : (p : ℤ) ∣ 1 := Int.mem_zmultiples_iff.mp hc
  have hnat : p ∣ 1 := by exact_mod_cast hdiv
  exact hp.ne_one (Nat.dvd_one.mp hnat)

section Guest
variable {a : Cardinal.{u}} {p : ℕ} (hp : p.Prime) (A : BitTable a)

def primeBitMark (i : A.rows) (j : A.cols) : PrimeColor.{u} p :=
  if (A.val i j).down then cyclicToPrimeColor hp.pos (intCyclicOne p) else 0

def primeRequestForm : PrimeAxis A.rows p →+ PrimeAxis A.cols p →+ PrimeCircle.{u} :=
  @formsOnCyclicSums _ _ (Classical.decEq _) (Classical.decEq _) _ _
    (fun _ => p) (fun _ => p) (fun r c => (primeBitMark hp A r c).val)

abbrev PrimeRequestSlice := PrimeSlice (E:=SmallDivisible a) p (primeRequestForm hp A) (primeAxes_nsmul p)

theorem primeRequestSlice_card (ha : ℵ₀ ≤ a) : Cardinal.mk (PrimeRequestSlice hp A) ≤ a :=
  primeSlice_size p (primeRequestForm hp A) (primeAxes_nsmul p) ha
    (cyclicSum_card_le _ ha ((Cardinal.mk_subtype_le A.rows).trans_eq (Cardinal.mk_ord_toType a)))
    (cyclicSum_card_le _ ha ((Cardinal.mk_subtype_le A.cols).trans_eq (Cardinal.mk_ord_toType a)))
    ((@Cardinal.mk_le_aleph0 PrimeCircle.{u} primeCircle_countable).trans ha)
    (smallDivisible_card ha).le

def primeRequestCode (ho : Odd p) (ha : ℵ₀ ≤ a) : PrimeTensorCode a p :=
  primeSliceCode p (primeRequestForm hp A) (primeAxes_nsmul p) ho (primeAxes_nsmul p)
    (primeColor_card hp.pos).le (primeRequestSlice_card hp A ha)

def primeRequestRow (i : A.rows) : PrimeRequestSlice hp A :=
  ⟨⟨primeUnit p i,0,(0,0)⟩,nsmul_zero _⟩

def primeRequestCol (j : A.cols) : PrimeRequestSlice hp A :=
  ⟨⟨0,primeUnit p j,(0,0)⟩,nsmul_zero _⟩

theorem primeRequestRow_injective : Function.Injective (primeRequestRow hp A) :=
  fun _ _ h => primeUnit_injective hp.two_le (congrArg (fun z : PrimeRequestSlice hp A => z.val.left) h)

theorem primeRequestCol_injective : Function.Injective (primeRequestCol hp A) :=
  fun _ _ h => primeUnit_injective hp.two_le (congrArg (fun z : PrimeRequestSlice hp A => z.val.right) h)

theorem primeRequestForm_unit (i : A.rows) (j : A.cols) :
    primeRequestForm hp A (primeUnit p i) (primeUnit p j) = (primeBitMark hp A i j).val := by
  have hEval := @formsOnCyclicSums_generator A.rows A.cols
    (Classical.decEq _) (Classical.decEq _) PrimeCircle.{u} _
    (fun _ => p) (fun _ => p) (fun r c => (primeBitMark hp A r c).val) i j
  change primeRequestForm hp A (primeUnit p i) (primeUnit p j) =
    clippedValue p p (primeBitMark hp A i j).val at hEval
  rw [hEval]
  have hk : (p : ℤ) • (primeBitMark hp A i j).val = 0 := by
    rw [natCast_zsmul]
    exact mem_killedBy.mp (primeBitMark hp A i j).property
  simp [clippedValue,hk]

theorem primeRequestCommutator (i : A.rows) (j : A.cols) :
    ⁅primeRequestRow hp A i,primeRequestCol hp A j⁆ ≠ 1 ↔ (A.val i j).down = true := by
  let T := primeRequestForm hp A
  let S := PrimeRequestSlice hp A
  have hxy : ((⁅primeRequestRow hp A i,primeRequestCol hp A j⁆ : S).val :
      PairingGroup (passiveTensor (E:=SmallDivisible a) T)) =
      ⟨0,0,((primeBitMark hp A i j).val,0)⟩ := by
    change ⁅(primeRequestRow hp A i).val,(primeRequestCol hp A j).val⁆ = _
    rw [PairingGroup.commutator_coordinates]
    refine PairingGroup.extensionality ?_ ?_ ?_
    · rfl
    · rfl
    change (T (primeUnit p i) (primeUnit p j),0) - (T 0 0,0) = _
    rw [primeRequestForm_unit hp A,map_zero]
    change ((primeBitMark hp A i j).val,0) - (0 : PrimeCircle.{u} × SmallDivisible a) = _
    exact sub_zero _
  have hz : (⁅primeRequestRow hp A i,primeRequestCol hp A j⁆ : S) = 1 ↔
      (primeBitMark hp A i j).val = 0 := by
    constructor
    · intro h
      exact congrArg (fun x : PairingGroup (passiveTensor (E:=SmallDivisible a) T) => x.center.1)
        (hxy.symm.trans (congrArg Subtype.val h))
    · intro h
      exact Subtype.ext (hxy.trans (PairingGroup.extensionality rfl rfl (by rw [h]; rfl)))
  rw [ne_eq,hz]
  cases h : (A.val i j).down <;> simp [primeBitMark,h,primeColorOne_ne_zero hp]

end Guest

def readPrimeHost {b : Cardinal.{u}} (H : BoundedGroup b) : BitTable b :=
  letI := H.group
  ⟨H.verts,H.verts,fun x y => ⟨decide (⁅x,y⁆ ≠ 1)⟩⟩

theorem table_received_from_primeRequest {a b : Cardinal.{u}} {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (ha : ℵ₀ ≤ a) (A : BitTable a) (H : BoundedGroup b)
    (h : (primeRequestCode hp A ho ha).val.receives H) :
    TableReceives A (readPrimeHost H) := by
  let : Group H.verts := H.group
  let : Group (primeRequestCode hp A ho ha).val.verts := (primeRequestCode hp A ho ha).val.group
  let : Group (normalGroup (PrimeRequestSlice hp A) (primeRequestSlice_card hp A ha)).verts :=
    (normalGroup _ (primeRequestSlice_card hp A ha)).group
  let f := h.choose.comp (normalGroupIso (primeRequestSlice_card hp A ha)).toMonoidHom
  have hf : Function.Injective f := h.choose_spec.comp (normalGroupIso (primeRequestSlice_card hp A ha)).injective
  refine ⟨⟨fun i => f (primeRequestRow hp A i),hf.comp (primeRequestRow_injective hp A)⟩,
    ⟨fun j => f (primeRequestCol hp A j),hf.comp (primeRequestCol_injective hp A)⟩,fun i j => ?_⟩
  apply ULift.ext
  change decide (⁅f (primeRequestRow hp A i),f (primeRequestCol hp A j)⁆ ≠ 1) = (A.val i j).down
  have hI : ⁅f (primeRequestRow hp A i),f (primeRequestCol hp A j)⁆ ≠ 1 ↔
      (A.val i j).down = true := by
    rw [← map_commutatorElement,← map_one f]
    exact (not_congr hf.eq_iff).trans (primeRequestCommutator hp A i j)
  cases hv : (A.val i j).down <;> simp [hI,hv]

#print axioms primeRequestCommutator
#print axioms table_received_from_primeRequest
end
end IU.Root.Ch17.JointGroups
