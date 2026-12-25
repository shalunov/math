import IUGregoryActualPhysicalHCOriginalNodeReads
import IUGregoryActualLiteralFormulaPhysicalCode
import IUGregoryActualOriginalMarkedSymbolTest

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

namespace PhysicalHCReading
variable {A : Type u} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)
variable (ns : ℕ→A) (hN : ∀ n,M.val (ns n)=HCUniverse.numeral n)

include hN in
/-- The literal original physical sentence satisfies the intended
numeric symbol discipline, not just unconstrained local typedness.
Each genuine descendant is followed through its actual set body;
dummy slots are the pure-equality support, never new symbols. -/
theorem literalPhysicalCode_originalSymbols {D : RawBank}
    (hD : D.ValidDirectParser E (M.nums ns)
      (M.nums ns 0) (M.nums ns 1) (M.nums ns 2) (M.nums ns 3)) {n : ℕ} (p : Formula n) :
    ∀ {a : A},M.val a=p.physicalSetCode →
      D.UsesOnlySymbols (RawBank.OriginalNumeralSymbol (M.nums ns)) n (M.raw a+4) := by
  induction p with
  | @equal n j k =>
    intro a ha
    have hA := M.physical_atom_of_eq ns hN 0 ![j,k] ha
    have head := (hD.2 n (M.raw a)).1 _ _ _ hA
    apply RawBank.UsesOnlySymbols.of_local
    · intro m l e he
      rw [head] at he
      have hk := Instruction.relation.inj he
      exact Or.inr ⟨hk.2.1.symm,hk.1.symm⟩
    · intro m j hj
      simp [RawBank.Depends,head] at hj
  | @relation n k l args =>
    intro a ha
    have hA := M.physical_atom_of_eq ns hN (l+1) args ha
    have head := (hD.2 n (M.raw a)).1 _ _ _ hA
    apply RawBank.UsesOnlySymbols.of_local
    · intro m sym e he
      rw [head] at he
      exact Or.inl ⟨l,(Instruction.relation.inj he).2.1⟩
    · intro m j hj
      simp [RawBank.Depends,head] at hj
  | @neg n p ih =>
    intro a ha
    obtain ⟨b,hb,hp⟩ := M.physical_body_of_eq ns hN 1 p.physicalSetCode ha
    have head := (hD.2 n (M.raw a)).2.1 _ hp
    apply RawBank.UsesOnlySymbols.of_local
    · intro m l e he
      rw [head] at he
      cases he
    · intro m j hj
      rw [RawBank.Depends,head] at hj
      cases hj
      exact ih hb
  | @existsOne n p ih =>
    intro a ha
    obtain ⟨b,hb,hp⟩ := M.physical_body_of_eq ns hN 2 p.physicalSetCode ha
    have head := (hD.2 n (M.raw a)).2.2.1 _ hp
    apply RawBank.UsesOnlySymbols.of_local
    · intro m l e he
      rw [head] at he
      cases he
    · intro m j hj
      rw [RawBank.Depends,head] at hj
      cases hj
      exact ih hb
  | @conjunction n ps ih =>
    intro a ha
    let cs := fun j : ℕ=>(ps j).physicalSetCode
    obtain ⟨b,hb,hp⟩ := M.physical_body_of_eq ns hN 3 (HCUniverse.listed cs) ha
    obtain ⟨head,hChildren⟩ := (hD.2 n (M.raw a)).2.2.2.1 _ hp
    apply RawBank.UsesOnlySymbols.of_local
    · intro m l e he
      rw [head] at he
      cases he
    · intro m j hj
      rw [RawBank.Depends,head] at hj
      obtain ⟨k,hk⟩ := hj
      rw [hChildren k] at hk
      by_cases live : rawMem E k (M.raw b)
      · rw [ite_eq_left live] at hk
        cases hk
        obtain ⟨i,x,ex,hx⟩ := (M.physical_listed_of_eq cs hb).2 k live
        rw [← ex]
        exact ih i hx
      · rw [ite_eq_right live] at hk
        cases hk
        exact RawBank.support_usesOnlySymbols hD.1 (by decide)

end PhysicalHCReading

end InvariantsUniversality.GregoryFragment
