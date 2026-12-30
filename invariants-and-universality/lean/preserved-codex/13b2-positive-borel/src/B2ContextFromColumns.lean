import B2TallAcceptedInputs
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

variable {I : V.obj} {𝓙 : V.obj → Prop}

theorem silverContext.from_tail
    (m : Marked V α X R β f B T u (decisionRoot M π J I K L b W))
    (a : sharpEMTailTest V B 𝓙)
    (g : V.Product V.omega V.omega Z) (g' : V.Product V.omega Z W) :
    ∃ i κ χ j U O₀ C₀ E₀ S₀, silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ 𝓙 := by
  obtain ⟨δ,Y,o,t,l⟩ := (sharp_marked_actual_packet_in m).1
  obtain ⟨i₁,j₁,t₁,t₂⟩ := silverJoint a m.addresses.square.1 m.addresses.ord
  obtain ⟨i₂,j₂,t₃,t₄⟩ := silverJoint a V.omega_ord o
  have gd := sharp_actual_em_tail_sound a
  obtain ⟨i,r,e₁,e₂⟩ := silverJoint a (gd.ord _ j₁) (gd.ord _ j₂)
  have hi := (gd.ord _ r).1
  obtain ⟨κ,χ,s₁⟩ := silverStrip.make a r
  obtain ⟨j,U,O₀,C₀,E₀,S₀,s₂⟩ := silverFrame.make a s₁
  have oj := s₂.cut.1.1
  have dj := oj.1 _ s₂.high _ ((gd.ord _ s₁.cap).1 _ s₁.above _ (hi _ e₂ _ t₄))
  have u₀ := sharp_actual_em_order_last s₂.cut.1.2
  obtain ⟨_,_,mark,y⟩ := a.1
  have tr := (sharp_actual_em_history_mark mark oj (y _ s₂.top).2.1 u₀).1
  exact ⟨i,κ,χ,j,U,O₀,C₀,E₀,S₀,s₂,⟨Z,g,g'⟩,
    sharp_marked_last_monotone o oj t u₀ (.inr dj) _ l,tr,α,X,R,β,f,T,u,hi _ e₁ _ t₁,
    hi _ e₁ _ t₂,hi _ e₂ _ t₃,m⟩

def rejectsColumns (V : ZFCModel.{0}) (x : V.obj) :=
  ∀ A, sharpEMCodes V A x → ∀ J, ¬sharpEMTailTest V A J

theorem comparisonPacket.excludes_columns [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝓙)
    (h : secondChallenge M γ T U d e K L B X 𝓙 S) :
    ∃ p ∈ S, ∃ b F N H I, V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
      fullSystem V d F e N K ∧ fullSystem V d H e I L ∧
      ∀ Z W, V.Product V.omega V.omega Z → V.Product V.omega Z W →
        rejectsColumns V (decisionRoot M d N I K L b W) := by
  obtain ⟨p,y,b,F,N,H,I,x,v,j,i,_,z⟩ := c.tuple_gate h
  refine ⟨p,y,b,F,N,H,I,x,v,j,i,?_⟩
  rintro Z' W g g' A ⟨α,Y,R₀,δ',f',T',u',m⟩ J t
  obtain ⟨_,_,_,_,_,_,_,_,_,a⟩ := silverContext.from_tail m t g g'
  apply c.no_context v j i _ a
  intro q e'
  obtain ⟨r,s,b',_⟩ := z q e'
  exact ⟨r,s,b'⟩

end IU13B2.Dyadic.InternalTree.Loom
