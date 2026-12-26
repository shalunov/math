import IU1643Proper
import IU1643Scope
import FixedAndMovingOutputs
import ExtensionCases

/-! Corollary 16.4.3, label uni:answers, lines 3661–3695.
The set-theoretic constructions below use Type 0 for ground labels.
The existing decoder and comparison theorems keep their universe parameter.
There is no declaration asserting satisfaction of full ZFC in the extension. -/

namespace InvariantsUniversality.FixedMoving
open Cardinal Order InvariantsUniversality.MissingColors
open InvariantsUniversality.Chapter1 InvariantsUniversality.Chapter18
open scoped Cardinal
universe u

namespace Iteration
open FOL

/-- First missing model-theoretic step at the very extension constructed
by this development. This definition is neither an assumption nor a proof. -/
def ExtensionZFC {D : Book} {M : Set V} {G : Set P} (g : Ground D M G) :=
  Model (extensionM g) ZFC

def HechlerPair (D : Book) :=
  Function.Surjective D ∧ #P = succ ℵ₁ ∧
  (∀ S : Set P, (S.Pairwise fun p q => ¬ Compatible D p q) → S.Countable) ∧
  (∀ n, #(H n) < Komega.{0}) ∧
  ∀ S : Set V, S.Countable → ∃ M G, ∃ h : Ground D M G,
    S ⊆ M ∧ Domains M ∧ Countable ↥(world h) ∧ Countable ↥(extensionM h) ∧
    Model (world h) GroundTheory ∧ IUActualGroundForcing.ModelsGround (world h) ∧
    IUActualGroundForcing.Generic (internal h) (filterM h) ∧
    world h ⊂ extensionM h ∧ IUActualGroundForcing.filterSet (internal h) (filterM h) ∈ extensionM h ∧
    (∀ x y : V, y ∈ extensionM h → x ∈ y → x ∈ extensionM h) ∧
    ExtensionCardinals h ∧ ExtensionPowers h ∧ ExtensionBounds h

theorem proper_hechler (a : GCH) : ∃ D, HechlerPair D := by
  obtain ⟨D,b,c⟩ := hechler_realization a
  refine ⟨D,b,size_order,ccc D,smallH,fun S s => ?_⟩
  obtain ⟨M,G,h,t,d,w,f,_,u,v⟩ := c S s
  exact ⟨M,G,h,t,d,world_countable h,extension_countable h,world_model h,w,f,
    proper_extension h,u,fun _ _ => transitive_extension h,v⟩

end Iteration

/-- The negative branch is in the GCH ground universe. The second
branch gives a genuine proper generic extension with the power-set and
domination witnesses, on the traces of the specified ground carriers.
Identifying the internal decoder theorem there is still outstanding. -/
theorem gch_and_hechler (a : Iteration.GCH) :
    (¬ FOL.Proof FOL.GroundTheory FOL.F.bot) ∧
    (Komega.{0}.IsStrongLimit ∧ Cardinal.lift.{0} printedBoundingNumber = ℵ₁ ∧
      ¬ EndTableUniversal Komega.{0} ℵ₁ ∧ RectangleSize Komega.{0} (2 ^ Komega.{0})) ∧
    ∃ D, Iteration.HechlerPair D :=
  ⟨FOL.ground_consistent a,gch_case a,Iteration.proper_hechler a⟩

/-- All clauses of the printed statement over infinite cardinals,
including two literal syntactic negations. The separate consistency
discussion in the printed proof is scoped by gch_and_hechler. -/
theorem fixed_and_moving_outputs_syntax :
    (¬ FOL.Proof FOL.ZFC (FOL.comparison false)) ∧
    (¬ FOL.Proof FOL.ZFC (FOL.comparison true)) ∧
    (∀ k : Cardinal.{u}, k.IsSingular →
      succ k.ord.cof < k ∧ RadiusObstruction k ∧ ¬ Sierpinski (Label k) ∧
      ∀ (J : Type u) (D : J → Label k × Label k → Label k),
        ListCovers (Label (succ k.ord.cof)) (Label (succ k.ord.cof)) D → k < #J) ∧
    (Komega.{u}.IsStrongLimit →
      (EndTableUniversal Komega.{u} ℵ₁ ↔ ℵ₁ < Cardinal.lift.{u} printedBoundingNumber) ∧
      (ℵ₁ < Cardinal.lift.{u} printedBoundingNumber → RectangleSize Komega.{u} 1) ∧
      (Cardinal.lift.{u} printedBoundingNumber ≤ ℵ₁ →
        RectangleSize Komega.{u} (2 ^ Komega.{u}))) ∧
    ((¬ ∀ k : Cardinal.{u}, ℵ₀ ≤ k → CommonSierpinski (Label k) → ModelUniversal (Label k)) ∧
      (¬ ∀ k : Cardinal.{u}, ℵ₀ ≤ k → ModelUniversal (Label k) → CommonSierpinski (Label k)) ∧
      (∀ k : Cardinal.{u}, ℵ₀ ≤ k → k ^ ℵ₀ = k →
        CommonSierpinski (Label k) → ModelUniversal (Label k))) :=
  ⟨FOL.zfc_nonprovability.1,FOL.zfc_nonprovability.2,fixed_and_moving_outputs.{u}⟩

end InvariantsUniversality.FixedMoving
