import IU13BMountPolicyTurns
import IU13BMountPolicyWinning
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
variable {K₀ O₀ : M.obj}

structure Scheme (M : ZFCModel.{0}) (b : GStarAtoms M) (d₀ : Book M)
    (Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g : M.obj) : Prop where
  mount : Mounted M b Payload Marks rankX d₀
  clk : GStarBinaryClock M Clock
  data : RawTables M b d₀ I Z O₀ append raw
  legal : M.Rel I Z E (TypeEdge M d₀.Ranked b.types b.arity b.subtype b.high b.cap M.empty)
  graph : Board M d₀.H I Z Clock d₀.Length d₀.A E raw P T J
  policies : Regions M P T J G K F A f S B g

/-- Both strategies are computed in M by recursion on its own ordinal ranks
and choice on a set of actual histories. II plays first in each round,
and the owner of the last move alternates with the round number. -/
theorem select_policies (b : GStarAtoms M) (rankX : M.obj)
    (clk : GStarBinaryClock M Clock)
    (pm : M.Map Payload b.types (M.power X))
    (auth : ∀ u s t, b.node u s t ↔ ActualPayloadNode M Payload Marks u s t) :
    ∃ d₀ : Book M, ∃ I Z O₀ append raw E P T J G K F A f S B g,
      Scheme M b d₀ Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g ∧
      let h := M.ordered M.empty M.empty
      let start := M.ordered M.empty h
      M.mem h d₀.H ∧ M.mem start T ∧
      ((M.mem start A ∧ M.mem start G ∧ ¬M.mem start S) ∨ (M.mem start S ∧ ¬M.mem start G)) := by
  obtain ⟨d₀,mount⟩ := actual_book b rankX pm auth
  obtain ⟨I,Z,O₀,append,raw,dat⟩ := mount.raw_tables
  obtain ⟨E,leg⟩ := type_graph b d₀.Ranked I Z
  obtain ⟨P,T,J,gr⟩ := board M d₀.H I Z Clock d₀.Length d₀.A E raw
  obtain ⟨G,K,F,A,f,S,B,g,ρ⟩ := regions M P T J
  refine ⟨d₀,I,Z,O₀,append,raw,E,P,T,J,G,K,F,A,f,S,B,g,⟨mount,clk,dat,leg,gr,ρ⟩,?_⟩
  intro h start
  have hh := (mount.histories h).mpr ⟨M.empty,M.empty,M.laws.infinity.1.1,Calculus.empty_map M _,rfl⟩
  obtain ⟨hp,ht⟩ := gr.history hh
  refine ⟨hh,ht,?_⟩
  by_cases hg : M.mem start G
  · exact .inl ⟨(ρ.openDomain _).mpr ⟨hg,ht⟩,hg,fun hs => ((ρ.safe _).mp hs).2 hg⟩
  exact .inr ⟨(ρ.safe _).mpr ⟨hp,hg⟩,hg⟩

end Policies
end Arena
end IU13B1.Neeman
