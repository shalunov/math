import B2CutPacket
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
variable {κ δ i j n m J E G d e w z : V.obj}

theorem comparisonPacket.crossing_name [Countable V.obj] {J : V.obj → Prop}
    (c : comparisonPacket M R γ T U d e K L B β X Z J)
    (h : secondChallenge M γ T U d e K L B X J S) :
    ∃ p ∈ S, ∃ b F N H I, V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
      fullSystem V d F e N K ∧ fullSystem V d H e I L ∧
      (∀ {S' : Set V.obj} (g : Generic O S'), p ∈ S' →
        freshGap (checkInclusion M g) γ T U (extension M g).empty (g.name b)) ∧
      ∀ Z' W, V.Product V.omega V.omega Z' → V.Product V.omega Z' W →
        ∀ A α H, sharpEMCodes V A (decisionRoot M d N I K L b W) →
          V.Ordinal α → V.sub A α →
          forcingTail V (sharpLiteralConstructible V A) H (fun y => y = A) α →
          crossingTest V A α H := by
  obtain ⟨p,t,b,F,N,H,I,bx,pg,f,l,r⟩ := c.refuses_root h
  refine ⟨p,t,b,F,N,H,I,bx,pg,f,l,?_,?_⟩
  · intro S' g pt
    rw [←forcedEmpty M g]
    exact (forcesGap.truth c.trees.1 M g).mpr ⟨p,pt,pg⟩
  intro Z' W m n A α H cm o s a
  exact packetBarrier.crossing_iff.mp ((r _ _ m n).barrier cm o s a)

end IU13B2.Dyadic.InternalTree.Loom
