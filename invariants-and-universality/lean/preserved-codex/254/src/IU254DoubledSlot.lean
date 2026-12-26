import IU254FreshSlot
import IU254ActivePatches

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

variable {L : Type*}

abbrev Parameters (L : Type*) := CellBase L × SlotProduct L

/-- The relation P from L1078–1083. Each column has its own finite
exceptional set of rows. -/
def sameP (x y : CellBase L) : Prop :=
  ∀ j, {m : ℕ | x (j,m) ≠ y (j,m)}.Finite

noncomputable def slotTranslate (s : SlotIndex L) (d : Parameters L) : Parameters L :=
  (fun i k => Bool.xor (d.1 i k) (slotShift s d.2 i k),d.2)

theorem continuous_slotTranslate (s : SlotIndex L) : Continuous (slotTranslate s) := by
  apply Continuous.prodMk _ continuous_snd
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  have h : Continuous (fun q : Bool × Bool => Bool.xor q.1 q.2) :=
    continuous_of_discreteTopology
  have h1 : Continuous (fun d : Parameters L => d.1 i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous (fun d : Parameters L => slotShift s d.2 i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp
      ((continuous_slotShift s).comp continuous_snd))
  exact h.comp (h1.prodMk h2)

theorem slotTranslate_sameP (s : SlotIndex L) (d : Parameters L) :
    sameP d.1 (slotTranslate s d).1 := by
  intro j
  apply (finite_singleton s.1.2).subset
  intro m h
  by_contra hn
  apply h
  funext k
  have he : (j,m) ≠ s.1 := fun e => hn (mem_singleton_iff.2 (congrArg Prod.snd e))
  simp only [slotTranslate,slotShift_outside s d.2 (j,m) k (Or.inl he),Bool.xor_false]

variable {Y ι κ : Type*}

theorem ideal_at_slot {J : CellBase L → Set (Set Y)}
    (hInv : ∀ x y, sameP x y → J x = J y) (s : SlotIndex L) (d : Parameters L) :
    J d.1 = J (slotTranslate s d).1 :=
  hInv _ _ (slotTranslate_sameP s d)

noncomputable def doubleColumns (s : SlotIndex L) (cols : Parameters L → ι → CellBase L)
    (d : Parameters L) (i : ι × Bool) : CellBase L :=
  cols (if i.2 then slotTranslate s d else d) i.1

def doubleRoster (S : κ → Finset ι) (j : κ) : Finset (ι × Bool) := S j ×ˢ Finset.univ

def doublePrefixes (p : κ → ι → Word) (j : κ) (i : ι × Bool) := p j i.1

theorem continuous_doubleColumns (s : SlotIndex L) {cols : Parameters L → ι → CellBase L}
    (hc : ∀ i, Continuous (fun d => cols d i)) (i : ι × Bool) :
    Continuous (fun d => doubleColumns s cols d i) := by
  rcases i with ⟨i,b⟩
  cases b
  · exact hc i
  · exact (hc i).comp (continuous_slotTranslate s)

variable [TopologicalSpace Y]

theorem doubled_slot_read (s : SlotIndex L) (W : Set ((CellBase L × Y) × Witness))
    (cols : Parameters L → ι → CellBase L) (S : κ → Finset ι)
    (U : κ → Set Y) (p : κ → ι → Word) (a : Ordinal.{0}) (j : κ) (d : Parameters L) :
    patch W (doubleColumns s cols) (doubleRoster S) U (doublePrefixes p) a j d =
      patch W cols S U p a j d ∩ patch W cols S U p a j (slotTranslate s d) :=
  patch_double W cols S U p a j d (slotTranslate s d)

theorem doubled_slot_test (s : SlotIndex L) (J : CellBase L → Set (Set Y))
    (W : Set ((CellBase L × Y) × Witness)) (cols : Parameters L → ι → CellBase L)
    (S : κ → Finset ι) (U : κ → Set Y) (p : κ → ι → Word) (a : Ordinal.{0}) :
    patchTest J Prod.fst W (doubleColumns s cols) (doubleRoster S) U (doublePrefixes p) a =
      {d | ∀ j, patch W cols S U p a j d ∩
        patch W cols S U p a j (slotTranslate s d) ∉ J d.1} := by
  ext d
  simp only [patchTest,mem_ofPred_eq,doubled_slot_read]

#print axioms slotTranslate_sameP
#print axioms doubled_slot_test

end InvariantsUniversality.LeastSupports.IdealField
