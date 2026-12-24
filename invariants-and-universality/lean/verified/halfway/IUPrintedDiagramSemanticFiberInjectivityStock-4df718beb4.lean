import IUPrintedPairAddressParentRecordStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def Shape.SameRawParent {a : Ordinal.{u}} {r : Rank a} (c : Shape r) (i j : ℕ) : Prop :=
  match c with
  | .successor _ _ (some p) => p.parent i=p.parent j
  | _ => True

/-- Semantic injectivity only needs raw-row distinction within each
physical parent fiber at addressed ranks: equality of the parents
is already part of the value. At no-parent ranks this is full raw
injectivity. No Borel or comparison-selection hypothesis is used. -/
theorem injectivePrefixValues_of_fiber_injective {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x : Diagram D) (b : Ordinal.{u})
    (h : ∀ (r : Rank a),r.1<b→∀ i j,x r i=x r j → (D.shape r).SameRawParent i j→i=j) :
    injectivePrefixValues D b x := by
  intro r
  let wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
  induction r using wf.induction with
  | h r ind =>
    intro hr i j hE
    have hI (p : Before r) (k l : ℕ) : vertexEq D x x p.1 k l ↔ l=(Equiv.refl ℕ) k := by
      constructor
      · exact fun h=> (ind p.1 p.2 (p.2.trans hr) k l h).symm
      · intro he
        have h' : l=k := he
        rw [h']
        exact (alphabetNameEq_actual D x x p.1 k k).mp
          (alphabetNameEq_refl D L hc x (.actual p.1 k))
    have X := (shapeEq_iff_incidence (D.shape r) (fun p=>vertexEq D x x p.1)
      (fun _=>Equiv.refl _) hI (x r i) (x r j) i j).mp ((vertexEq_unfold D x x r i j).mp hE)
    have K (c : Shape r) (f g : c.Entry) (hC : ShapeIncidence c (fun _=>Equiv.refl _) f g i j) :
        f=g ∧ c.SameRawParent i j := by
      cases c with
      | base => exact ⟨hC,trivial⟩
      | successor p hs pa =>
        refine ⟨funext hC.1,?_⟩
        cases pa with
        | none => trivial
        | some k => exact hC.2.symm
      | limit hl p e =>
        refine ⟨funext fun n=>?_,trivial⟩
        have E := (e n).injective (hC n)
        exact (congrFun E (Fin.last n)).symm
    exact h r hr i j (K _ _ _ X).1 (K _ _ _ X).2

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.injectivePrefixValues_of_fiber_injective
