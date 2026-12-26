import IU1643DTruth
import IU1643Result

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

open InvariantsUniversality.Chapter1 InvariantsUniversality.Chapter18

structure Run where
  D : Book
  M : Set V
  G : Set P
  h : Ground D M G

structure Certified (r : Run) : Prop where
  construction : HechlerPair r.D
  domains : Domains r.M
  smallGround : Countable ↥(world r.h)
  smallExtension : Countable ↥(extensionM r.h)
  theory : Model (world r.h) GroundTheory
  fragment : IUActualGroundForcing.ModelsGround (world r.h)
  generic : IUActualGroundForcing.Generic (internal r.h) (filterM r.h)
  proper : world r.h ⊂ extensionM r.h
  genericSet : IUActualGroundForcing.filterSet (internal r.h) (filterM r.h) ∈ extensionM r.h
  transitive : ∀ x y : V, y ∈ extensionM r.h → x ∈ y → x ∈ extensionM r.h
  cardinals : ExtensionCardinals r.h
  powers : ExtensionPowers r.h
  domination : ExtensionBounds r.h
  negative : Negative r.h
  positive : Positive r.h

/-- One call to the existing construction with a countable union
of decoder parameters, for the same two structures in every field. -/
theorem same_model (a : GCH) :
    (¬ Proof GroundTheory F.bot) ∧
    (Komega.{0}.IsStrongLimit ∧ Cardinal.lift.{0} printedBoundingNumber = ℵ₁ ∧
      ¬ EndTableUniversal Komega.{0} ℵ₁ ∧ RectangleSize Komega.{0} (2 ^ Komega.{0})) ∧
    ∃ r, Certified r := by
  obtain ⟨cons,gch,D,pair⟩ := gch_and_hechler a
  obtain ⟨S,hS,host⟩ := decoder_seed gch.1 pair.1
  obtain ⟨M,G,h,seed,d,c1,c2,m,t,g,p,f,v,k,y,b⟩ := pair.2.2.2.2
    ((S ∪ groundData) ∪ chartData) ((hS.union small_ground).union small_charts)
  simp only [Set.union_subset_iff] at seed
  obtain ⟨⟨sub,w⟩,chart⟩ := seed
  have no : ¬ Single none baseAxes := fun s => gch.2.2.1 (ambient_single.mp s)
  obtain ⟨neg',pos⟩ := paired_truth a h w chart d k y b no gch.2.2.2.2 (host _ _ h sub)
  exact ⟨cons,gch,⟨D,M,G,h⟩,pair,d,c1,c2,m,t,g,p,f,v,k,y,b,neg',pos⟩

def chosen (a : GCH) : Run := (same_model a).2.2.choose

theorem chosen_certified (a : GCH) : Certified (chosen a) := (same_model a).2.2.choose_spec

/-- A typed interface for the independent extension theorem. -/
theorem two_zfc_models (a : GCH) (z : ExtensionZFC (chosen a).h) :
    let h := (chosen a).h
    Certified (chosen a) ∧ Model (world h) ZFC ∧ Model (extensionM h) ZFC ∧
    Negative h ∧ Positive h := by
  have cert := chosen_certified a
  obtain ⟨o,cl,m⟩ := cert.theory
  exact ⟨cert,⟨o,cl,fun p hp => m p (Or.inl hp)⟩,z,cert.negative,cert.positive⟩

end
end InvariantsUniversality.FixedMoving.Decoder
