import RawExtension

/-! Read the raw host hypotheses in the public first-order membership
syntax. eval ranges over every W-name. Ground language symbols, arities,
and the finitely many places of a tuple use their original indices. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name EastonBV.SetFormula FirstOrder FirstOrder.Language Cardinal
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B]

def fixed2 (x y : Name B) : Fin 2 → Name B :=
  Fin.cons x (Fin.cons y Fin.elim0)

/-- Slots A, J. Some member of A exists and a graph on J covers A. -/
def sizeCode : SetFormula 2 :=
  boolAnd (SetFormula.some (.member 0 1)) (SetFormula.some bankEnumeration)

theorem sizeCode_read (A : Name B) (κ : Cardinal.{u}) :
    eval sizeCode (fixed2 A (check (ordPreset κ.ord))) = smallValue A κ := by
  rw [sizeCode, eval_boolAnd, eval_some, eval_some]
  refine congrArg₂ (· ⊓ ·) rfl (iSup_congr fun G => ?_)
  exact (bankEnumeration_read G A (check (ordPreset κ.ord))).trans (inf_comm _ _)

/-- Slots k, s. The fibre at k has exactly one value. -/
def keyCode : SetFormula 2 :=
  boolAnd (SetFormula.some (hasNamedPair 1 0 2))
    (.all (.all (.impl (boolAnd (hasNamedPair 2 1 3) (hasNamedPair 2 0 3)) (.equal 1 0))))

theorem keyCode_read (i S : Name B) :
    eval keyCode (fixed2 i S) =
      (⨆ y, mem (pair i y) S) ⊓
      (⨅ x, ⨅ y, (mem (pair i x) S ⊓ mem (pair i y) S) ⇨ beq x y) := by
  simp only [keyCode, eval_boolAnd, eval_some, eval, hasNamedPair_read]
  rfl

theorem reads_code (I : Type u) (s : Name B) :
    (⨅ i : I, eval keyCode (fixed2 (check (label i)) s)) = reads I s := by
  simp only [keyCode_read, reads, atKey]
  apply le_antisymm
  · exact le_inf (iInf_mono fun _ => inf_le_left) (iInf_mono fun _ => inf_le_right)
  · exact le_iInf fun i => inf_le_inf (iInf_le _ i) (iInf_le _ i)

/-- Slots A, tuple, G. There is exactly one output in A for this input. -/
def outputCode : SetFormula 3 :=
  boolAnd (boundedSome 0 (hasNamedPair 2 0 3))
    (.all (.all (.impl (boolAnd
      (boolAnd (.member 1 2) (hasNamedPair 3 1 4))
      (boolAnd (.member 0 2) (hasNamedPair 3 0 4))) (.equal 1 0))))

theorem outputCode_read (A t G : Name B) :
    eval outputCode (fixed3 A t G) =
      (⨆ y, mem y A ⊓ mem (pair t y) G) ⊓
      ⨅ y, ⨅ z, ((mem y A ⊓ mem (pair t y) G) ⊓
        (mem z A ⊓ mem (pair t z) G)) ⇨ beq y z := by
  simp only [outputCode, eval_boolAnd, eval_boundedSome, eval, hasNamedPair_read]
  rfl

/-- The checked ground domain and the named carrier bound the graph. -/
def mapCode : SetFormula 3 := boolAnd (totalGraphAt 0 1 2) (bankFunctionAt 0 1 2)

variable {L : Language.{u,u}}

theorem mapCode_read (S : Components L B) (M : Type u) (E : Name B) :
    eval mapCode (fixed3 S.A (checked B M) E) = S.maps M E := by
  rw [mapCode, eval_boolAnd, totalGraphAt_read, bankFunctionAt_read]
  rfl

/-- Read the graph of fields, the output on every raw input tuple
in the named domain, and the size and nonemptiness of that domain. -/
def hostCode (L : Language.{u,u}) (κ : Cardinal.{u}) (s : Name B) : B :=
  let S := decode L s
  (⨅ i : Keys L, eval keyCode (fixed2 (check (label i)) s)) ⊓
    (⨅ n, ⨅ f : L.Functions n, ⨅ x : Fin n → Name B, (⨅ i, mem (x i) S.A) ⇨
      eval outputCode (fixed3 S.A (tuple x) (S.functions f))) ⊓
    eval sizeCode (fixed2 S.A (check (ordPreset κ.ord)))

theorem hostCode_read (L : Language.{u,u}) (κ : Cardinal.{u}) (s : Name B) :
    hostCode L κ s = hostValue L κ s := by
  simp only [hostCode, reads_code, outputCode_read, sizeCode_read]
  rfl

end IU1632.Raw

#print axioms IU1632.Raw.sizeCode_read
#print axioms IU1632.Raw.keyCode_read
#print axioms IU1632.Raw.reads_code
#print axioms IU1632.Raw.outputCode_read
#print axioms IU1632.Raw.mapCode_read
#print axioms IU1632.Raw.hostCode_read
