import B2SpanRanks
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

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E C : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

theorem comparisonPacket.no_span_gap [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝓙)
    (a : allLiteralTails V) (u : graphSpans V) :
    ¬secondChallenge M γ T U d e K L B X 𝓙 S := by
  intro gap
  obtain ⟨p,_,b,F,J,H,I,_,v,j,i,_,z⟩ := c.tuple_gate gap
  obtain ⟨W,A',i',κ,χ,mark,h⟩ := u.tape a M d J I K L b
  have fork (q) (r : IU11121.Forcing.Refines O q p) : ∃ r s, bitFork M q b r s := by
    obtain ⟨r,s,b',_⟩ := z q r
    exact ⟨r,s,b'⟩
  obtain ⟨τ,A,D,l⟩ := stripLetters.make V κ
  obtain ⟨P,r⟩ := rankTree.make V d τ κ K J A D
  obtain ⟨Q,q⟩ := rankTree.make V d τ κ L I A D
  obtain ⟨ξ,w⟩ := V.cartesian V.omega χ
  rcases c.fork_sign v j i h.cap l r q ⟨h.strip,h.length⟩ w with y|y
  · exact mark.no_split h l w (.inl r) fork y
  exact mark.no_split h l w (.inr q) fork y

theorem graphSpans.projections [Countable V.obj] (u : graphSpans V) (a : allLiteralTails V) :
    allSignedProjections V := by
  intro R r O M
  obtain ⟨γ,T,U,d,e,K,L,B,β,X,Z,J,π,κ,ξ,P,Q,c,g,l⟩ := r.actual_axes a M
  refine ⟨ξ,P,Q,⟨π,κ,γ,T,U,g⟩,?_⟩
  intro S h
  exact ⟨(l h).2.1.mpr (c.no_span_gap a u),(l h).2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
