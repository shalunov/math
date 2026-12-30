import B2OriginalGames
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

open IU13B1.Large Construction

def transferCases (V : ZFCModel.{0}) (δ : V.obj) (θ : SilverLanguage.Formula (Fin 2)) :=
  (∃ b, V.mem b δ ∧ V.AtMost (pres V).carrier b) ∧
  ∃ G, ∃ z : Generic (first V) G,
    let W := Ext z
    Woodin W (ck z δ) ∧ CH W ∧ Countable W.obj ∧
    ∃ P L T D φ ψ, ∃ sys : Construction.System W P L T D φ ψ, GroundResults sys ∧
    ∃ X, ∃ d : DenseOn W P L X,
      let N := Cross.graph (restricted_order sys.iter.orderOn d)
      let M := Cross.graph sys.iter.orderOn
      W.AtMost N.carrier W.omegaTwo ∧ (∃ b, W.mem b (ck z δ) ∧ W.AtMost N.carrier b) ∧
      ∃ I, ∃ m : Generic (internalOrder (restricted_order sys.iter.orderOn d)) I,
        ∃ g : Generic (internalOrder sys.iter.orderOn) (Up W P L I),
          let E := extension M g
          let e := checkInclusion M g
          let δ' := e.j (ck z δ)
          segment W (Up W P L I) X = I ∧ SameExtension N m M g ∧
          Woodin E δ' ∧ E.mem E.omegaTwo δ' ∧ E.sub E.omegaOne δ' ∧
          Countable E.obj ∧ FinalResults sys M g ∧
          (IU13B.ModelBT.Conclusion E ∨ missingGround V θ ∨
            (∃ x B b w J, V.Ordinal b ∧ V.sub B b ∧ silverAt V θ B w ∧
              stackedMark (pres V) z M g B b J x ∧ badWitness E θ x) ∨
            (silverHolds E (silverEvery θ) ∧ lossInRun (pres V) z M g θ))

theorem run_analysis [Countable V.obj] {δ : V.obj} (a : Woodin V δ)
    {θ : SilverLanguage.Formula (Fin 2)} (s : silverHolds V (silverEvery θ)) :
    transferCases V δ θ := by
  obtain ⟨u,G,z,w,_,_,ch,_,P,L,T,D,φ,ψ,sys,r,_,_,X,d,q,t,I,m,g,h,j,_,p,b,c,v⟩ := woodin_run a
  have co : Countable (Ext z).obj := extension_countable (pres V) z
  let M := Cross.graph sys.iter.orderOn
  refine ⟨u,G,z,w,ch,co,P,L,T,D,φ,ψ,sys,r,X,d,q,t,I,m,g,h,j,p,b,woodinCapacity p b,c,v,?_⟩
  by_cases k : IU13B.ModelBT.Conclusion (extension M g)
  · exact .inl k
  right
  by_cases l : missingGround V θ
  · exact .inl l
  right
  rcases newWitnessOrFailure (pres V) z M g θ s with n|y|y
  · exact (l n).elim
  · exact .inr ⟨y,original_games (pres V) z sys ch M g θ s l k⟩
  exact .inl y

end IU13B2.Dyadic.InternalTree.Loom
