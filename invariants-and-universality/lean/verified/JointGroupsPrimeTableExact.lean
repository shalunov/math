module
public import JointGroupsPrimeReceiverExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev BitTable (b : Cardinal.{u}) := TableCode (ULift.{u} Bool) b
abbrev PrimeAxis (I : Type u) (p : ℕ) := ⨁ _ : I, IntCyclic p

def primeUnit {I : Type u} (p : ℕ) (i : I) : PrimeAxis I p :=
  letI : DecidableEq I := Classical.decEq I
  DirectSum.of (fun _ : I => IntCyclic p) i (intCyclicOne p)

theorem directSum_unit_eq {I : Type u} [de : DecidableEq I] (p : ℕ) (i : I) :
    DirectSum.of (fun _ : I => IntCyclic p) i (intCyclicOne p) = primeUnit p i := by
  have hh : de = Classical.decEq I := Subsingleton.elim _ _
  cases hh
  rfl

theorem primeUnit_injective {I : Type u} {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (primeUnit (I:=I) p) := by
  apply DFinsupp.single_left_injective
  intro i h
  have hc : (1 : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := (QuotientAddGroup.eq_zero_iff 1).mp h
  have hdiv : (p : ℤ) ∣ 1 := Int.mem_zmultiples_iff.mp hc
  have h₁ : p ∣ 1 := by exact_mod_cast hdiv
  exact (by omega : p ≠ 1) (Nat.dvd_one.mp h₁)

def primeWord (p : ℕ) (c : PrimeColor.{u} p) : PrimeColor.{u} p → ULift.{u} Bool :=
  fun z => ULift.up (decide (z = c))

theorem primeWord_injective (p : ℕ) : Function.Injective (primeWord.{u} p) := by
  intro x y h
  have hz := congrArg (fun F : PrimeColor.{u} p → ULift.{u} Bool => (F x).down) h
  change decide (x = x) = decide (x = y) at hz
  exact of_decide_eq_true (hz.symm.trans (by simp))

def readPrimeWord (p : ℕ) : (PrimeColor.{u} p → ULift.{u} Bool) → PrimeColor.{u} p :=
  Function.invFun (primeWord p)

theorem readPrimeWord_correct (p : ℕ) (x : PrimeColor.{u} p) :
    readPrimeWord p (primeWord p x) = x :=
  Function.leftInverse_invFun (primeWord_injective p) x

abbrev PrimeTableLeft {b : Cardinal.{u}} (p : ℕ) (H : BitTable b) := PrimeColor.{u} p → H.rows

theorem primeTableLeft_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) {p : ℕ} (hp : 0 < p) (H : BitTable b) :
    Cardinal.mk (PrimeTableLeft p H) ≤ b := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,primeColor_card hp]
  exact (Cardinal.power_le_power_right ((Cardinal.mk_subtype_le H.rows).trans_eq (Cardinal.mk_ord_toType b))).trans
    (Cardinal.power_nat_le hb)

def primeTableForm {b : Cardinal.{u}} (p : ℕ) (H : BitTable b) :
    PrimeAxis (PrimeTableLeft p H) p →+ PrimeAxis H.cols p →+ PrimeCircle.{u} :=
  @formsOnCyclicSums _ _ (Classical.decEq _) (Classical.decEq _) _ _
    (fun _ => p) (fun _ => p) (fun r c => (readPrimeWord p (fun k => H.val (r k) c)).val)

def primeAskingTable {I : Type u} {a : Cardinal.{u}} {p : ℕ} (hp : 0 < p) (ha : ℵ₀ ≤ a)
    (hI : Cardinal.mk I ≤ a) (F : I → I → PrimeColor.{u} p) : BitTable a :=
  let hR : Cardinal.mk (I × PrimeColor.{u} p) ≤ a := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,primeColor_card hp]
    exact (mul_le_mul' hI (Cardinal.natCast_le_aleph0.trans ha)).trans_eq (Cardinal.mul_eq_self ha)
  tableFrom (toOrdinalSlots hR) (toOrdinalSlots hI) (fun r c => primeWord p (F r.1 c) r.2)

theorem primeAskingTable_receives {I : Type u} {a b : Cardinal.{u}} {p : ℕ} (hp : 0 < p)
    (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) (F : I → I → PrimeColor.{u} p) (H : BitTable b)
    (h : TableReceives (primeAskingTable hp ha hI F) H) :
    ∃ (l : I ↪ PrimeTableLeft p H) (r : I ↪ H.cols), ∀ i j,
      primeTableForm p H (primeUnit p (l i)) (primeUnit p (r j)) = (F i j).val := by
  obtain ⟨f,g,hf⟩ := tableFrom_receiving_labels h
  let l : I ↪ PrimeTableLeft p H :=
    ⟨fun i k => f (i,k),fun _ _ hh => congrArg Prod.fst (f.injective (congrFun hh 0))⟩
  refine ⟨l,g,fun i j => ?_⟩
  have he : (fun k => H.val (l i k) (g j)) = primeWord p (F i j) := funext (fun k => hf (i,k) j)
  have hEval := @formsOnCyclicSums_generator (PrimeTableLeft p H) H.cols
    (Classical.decEq _) (Classical.decEq _) PrimeCircle.{u} _
    (fun _ => p) (fun _ => p) (fun r c => (readPrimeWord p (fun k => H.val (r k) c)).val) (l i) (g j)
  change primeTableForm p H (primeUnit p (l i)) (primeUnit p (g j)) =
    clippedValue p p (readPrimeWord p (fun k => H.val (l i k) (g j))).val at hEval
  rw [hEval,he,readPrimeWord_correct]
  have hk : (p : ℤ) • (F i j).val = 0 := by
    rw [natCast_zsmul]
    exact mem_killedBy.mp (F i j).property
  simp [clippedValue,hk]

theorem primeBinaryTensor_receives {A : Type u} [AddCommGroup A] {I : Type u} {p : ℕ} (hp : 0 < p)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) (e : PrimeAxis I p ≃+ A)
    (t : A →+ A →+ PrimeCircle.{u}) (H : BitTable b)
    (F : I → I → PrimeColor.{u} p)
    (hF : ∀ i j, (F i j).val = t (e (primeUnit p i)) (e (primeUnit p j)))
    (h : TableReceives (primeAskingTable hp ha hI F) H) :
    ∃ (l : A →+ PrimeAxis (PrimeTableLeft p H) p) (r : A →+ PrimeAxis H.cols p),
      Function.Injective l ∧ ∀ x y, primeTableForm p H (l x) (r y) = t x y := by
  obtain ⟨l,r,hm⟩ := primeAskingTable_receives hp ha hI F H h
  let l' := cyclicReindex l (n:=fun _ => p) (m:=fun _ => p) (fun _ => rfl)
  let r' := cyclicReindex r (n:=fun _ => p) (m:=fun _ => p) (fun _ => rfl)
  have hTensor :
      formPullback l' r' (primeTableForm p H) = formPullback e.toAddMonoidHom e.toAddMonoidHom t := by
    apply cyclicSums_form_ext (fun _ => p) (fun _ => p)
    intro i j
    change primeTableForm p H (l' (primeUnit p i)) (r' (primeUnit p j)) =
      t (e (primeUnit p i)) (e (primeUnit p j))
    unfold l' r' primeUnit
    rw [cyclicReindex_one,cyclicReindex_one]
    simpa only [directSum_unit_eq] using (hm i j).trans (hF i j)
  refine ⟨l'.comp e.symm.toAddMonoidHom,r'.comp e.symm.toAddMonoidHom,
    (cyclicReindex_injective _ _).comp e.symm.injective,fun x y => ?_⟩
  have HH := congrArg (fun T => T (e.symm x) (e.symm y)) hTensor
  change primeTableForm p H (l' (e.symm x)) (r' (e.symm y)) = t (e (e.symm x)) (e (e.symm y)) at HH
  rwa [e.apply_symm_apply,e.apply_symm_apply] at HH

#print axioms primeBinaryTensor_receives
end
end IU.Root.Ch17.JointGroups
