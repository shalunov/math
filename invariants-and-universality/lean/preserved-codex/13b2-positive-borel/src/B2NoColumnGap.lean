import B2ContextFromColumns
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

theorem internalColumns.tails (l : internalColumns V) : hasMarkedTails V := by
  intro B γ o b
  obtain ⟨J,t⟩ := l B γ o b
  exact ⟨J,sharp_actual_em_tail_sound t⟩

theorem rejectsColumns.obstructs (r : rejectsColumns V x) (h : allLiteralTails V) :
    ∃ A γ J, sharpEMCodes V A x ∧ V.Ordinal γ ∧ V.sub A γ ∧
      forcingTail V (sharpLiteralConstructible V A) J (fun y => y = A) γ ∧
      crossingTest V A γ J ∧ (∀ L, ¬sharpEMTailTest V A L) ∧
        (∀ α H, ¬tallColumns V A α H) := by
  obtain ⟨α,X,R,β,f,B,T,u,J,m,_,a⟩ := h.everySet x
  have c : sharpEMCodes V B x := ⟨α,X,R,β,f,T,u,m⟩
  have s : rejectedRoot V x := fun _ q _ => r _ q _
  exact ⟨B,β,J,c,m.addresses.ord,m.bounded,a,
    packetBarrier.crossing_iff.mp (s.barrier c m.addresses.ord m.bounded a),
    r B c,fun _ _ z => r B c _ z.internal_tail⟩

theorem originalSign.column_alternative [Countable V.obj] (u : originalSign V R)
    (h : allLiteralTails V) (M : Presentation O) :
    (∃ ξ P Q, projectionWitness M R ξ P Q) ∨
      ∃ γ T U d e K L B β X Z 𝓙, comparisonPacket M R γ T U d e K L B β X Z 𝓙 ∧
        ∃ S, ∃ _ : Generic O S, ∃ p ∈ S, ∃ b F N H I Z' W,
          V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
          fullSystem V d F e N K ∧ fullSystem V d H e I L ∧
          V.Product V.omega V.omega Z' ∧ V.Product V.omega Z' W ∧
          rejectsColumns V (decisionRoot M d N I K L b W) := by
  obtain ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝓙,π,κ,ξ,P,Q,c,x,w⟩ := u.actual_axes h M
  by_cases a : ∃ S, ∃ _ : Generic O S, secondChallenge M γ T U d e K L B X 𝓙 S
  · obtain ⟨S,g,y⟩ := a
    obtain ⟨p,v,b,F,N,H,I,t,l,r,s,z⟩ := c.excludes_columns y
    obtain ⟨Z₀,o⟩ := V.cartesian V.omega V.omega
    obtain ⟨W,m⟩ := V.cartesian V.omega Z₀
    exact .inr ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝓙,c,S,g,p,v,b,F,N,H,I,Z₀,W,t,l,r,s,o,m,z _ _ o m⟩
  refine .inl ⟨ξ,P,Q,⟨π,κ,γ,T,U,x⟩,?_⟩
  intro S g
  exact ⟨(w g).2.1.mpr (fun v => a ⟨S,g,v⟩),(w g).2.2⟩

theorem originalSign.column_projections [Countable V.obj] (u : originalSign V R)
    (h : internalColumns V) (M : Presentation O) :
    ∃ ξ P Q, projectionWitness M R ξ P Q := by
  apply (u.column_alternative h.tails.ground M).resolve_right
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩
  obtain ⟨A,β,_,_,o,b,_,_,q,_⟩ := r.obstructs h.tails.ground
  obtain ⟨J,z⟩ := h A β o b
  exact q J z

end IU13B2.Dyadic.InternalTree.Loom
