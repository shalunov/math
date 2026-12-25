import IUGregoryActualAdmissibleProofEvidencePool
import Mathlib.Tactic.FinCases

open Function
universe leafD

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula
open AdmissibleHenkin

/-- Bounded literal index/proof-support read. The target root is
supplied as a coordinate; it cannot be chosen by a truth oracle. -/
def rawTargetLeafRowF {n : ℕ} (no args root row : Fin n) : DeltaFormula n :=
  bindActualPair row fun up sign packet =>
    (DeltaFormula.equal sign (up no)).and (actualPair packet (up root) (up args))

theorem realize_rawTargetLeafRowF {D : Type leafD} (R : D→D→Prop)
    {n : ℕ} (no args root row : Fin n) (v : Fin n→D) :
    (rawTargetLeafRowF no args root row).realize R v ↔
      ∃ packet,ModelsSetPair R (v row) (v no) packet ∧ ModelsSetPair R packet (v root) (v args) := by
  unfold rawTargetLeafRowF
  have exactRead :
      (bindActualPair row fun up sign packet =>
        (DeltaFormula.equal sign (up no)).and (actualPair packet (up root) (up args))).realize R v ↔
      ∃ sign packet,ModelsSetPair R (v row) sign packet ∧
        sign=v no ∧ ModelsSetPair R packet (v root) (v args) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s sign t packet
    simp only [DeltaFormula.realize,realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last]
  rw [exactRead]
  constructor
  · rintro ⟨_,packet,hr,rfl,hp⟩
    exact ⟨packet,hr,hp⟩
  · rintro ⟨packet,hr,hp⟩
    exact ⟨v no,packet,hr,rfl,hp⟩

def rawTargetLeafTailF {n : ℕ} (q : DeltaFormula 5)
    (param width root tail : Fin n) : DeltaFormula n :=
  bindActualPair tail fun up y z => q.relabelSlots ![up param,up width,up root,y,z]

theorem realize_rawTargetLeafTailF {D : Type leafD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width root tail : Fin n) (v : Fin n→D) :
    (rawTargetLeafTailF q param width root tail).realize R v ↔
      ∃ y z,ModelsSetPair R (v tail) y z ∧ q.realize R ![v param,v width,v root,y,z] := by
  unfold rawTargetLeafTailF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s y t z
  rw [realize_relabelSlots]
  apply Iff.of_eq
  apply congrArg (q.realize R)
  funext i
  fin_cases i <;> simp [Function.comp_apply]

def rawTargetLeafReadsF {n : ℕ} (q : DeltaFormula 5)
    (param width no args evidence root : Fin n) : DeltaFormula n :=
  bindActualPair evidence fun up row tail =>
    (rawTargetLeafTailF q (up param) (up width) (up root) tail).and
      (rawTargetLeafRowF (up no) (up args) (up root) row)

theorem realize_rawTargetLeafReadsF {D : Type leafD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args evidence root : Fin n) (v : Fin n→D) :
    (rawTargetLeafReadsF q param width no args evidence root).realize R v ↔
      RawTargetLeafReads R (fun p y z=>q.realize R ![v param,v width,p,y,z])
        (v no) (v args) (v evidence) (v root) := by
  unfold rawTargetLeafReadsF
  have exactRead :
      (bindActualPair evidence fun up row tail =>
        (rawTargetLeafTailF q (up param) (up width) (up root) tail).and
          (rawTargetLeafRowF (up no) (up args) (up root) row)).realize R v ↔
      ∃ row tail,ModelsSetPair R (v evidence) row tail ∧
        (∃ y z,ModelsSetPair R tail y z ∧ q.realize R ![v param,v width,v root,y,z]) ∧
        ∃ packet,ModelsSetPair R row (v no) packet ∧ ModelsSetPair R packet (v root) (v args) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s row t tail
    simp only [DeltaFormula.realize,realize_rawTargetLeafTailF,realize_rawTargetLeafRowF,
      Fin.snoc_castSucc,Fin.snoc_last]
  rw [exactRead]
  constructor
  · rintro ⟨row,tail,he,⟨y,z,ht,hq⟩,packet,hr,hp⟩
    exact ⟨row,tail,y,z,packet,he,ht,hr,hp,hq⟩
  · rintro ⟨row,tail,y,z,packet,he,ht,hr,hp,hq⟩
    exact ⟨row,tail,he,⟨y,z,ht,hq⟩,packet,hr,hp⟩

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawTargetLeafReadsF
