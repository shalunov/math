import B2JointAssembly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

open IU13B1.Large

theorem originalGames.conclusion [Countable V.obj] {φ ψ : Formula}
    (h : allLiteralTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    {δ' : (extension M g).obj} {a' : actualAlphabet (extension M g) δ'}
    {tasks : Set (copyRequest (extension M g))}
    (w : originalGames (extension M g) a' tasks)
    (b : branchAnswers (extension M g) tasks) :
    sameWorldBT (extension M g) ∧ IU13B.ModelBT.Conclusion (extension M g) :=
  finalDecisions.conclusion h sys hc M g (w.prepared b)

/-- Construct the ground run, final model and the actual move alphabet
    first. Both comparisons and all tests then use that very same model.
    The open arguments are tree production, local game translations and
    branches for their specific requests. -/
theorem original_play_run [Countable V.obj] (w : Woodin V δ) (h : hasMarkedTails V) :
    ∃ G, ∃ z : Generic (first V) G,
      let W := Ext z
      CH W ∧ allLiteralTails W ∧ ∃ P L T D φ ψ, ∃ sys : Construction.System W P L T D φ ψ,
        GroundResults sys ∧ ∃ G', ∃ g : Generic (internalOrder sys.iter.orderOn) G',
          let M := Cross.graph sys.iter.orderOn
          let E := extension M g
          let δ' := (checkInclusion M g).j (ck z δ)
          Woodin E δ' ∧ E.mem E.omegaTwo δ' ∧ E.sub E.omegaOne δ' ∧ Countable E.obj ∧
          FinalResults sys M g ∧ allLiteralTails E ∧
          ∃ a : actualAlphabet E δ', ∀ tasks, originalGames E a tasks → branchAnswers E tasks →
            sameWorldBT E ∧ IU13B.ModelBT.Conclusion E := by
  obtain ⟨G,z,ch,u,P,L,T,D,φ,ψ,sys,j,G',g,p,b,c,t,m,v⟩ := prepared_run w h
  obtain ⟨a⟩ := actualAlphabet.make p
  exact ⟨G,z,ch,u,P,L,T,D,φ,ψ,sys,j,G',g,p,b,woodinCapacity p b,c,t,m,
    a,fun _ x y => v (x.prepared y)⟩


end IU13B2.Dyadic.InternalTree.Loom
