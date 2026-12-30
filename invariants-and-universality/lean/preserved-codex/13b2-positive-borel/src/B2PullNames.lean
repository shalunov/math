import B2SingleMark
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

variable {O' : IU11121.Forcing.Order (extension M g).toSets}
variable {S' : Set (extension M g).obj} {N' : Presentation O'} {h' : Generic O' S'}
variable {J : V.obj → Prop}

theorem pull_parameter (M : Presentation O) (g : Generic O S)
    {Ω : IU11121.Forcing.Order (extension M g).toSets} {G : Set (extension M g).obj}
    (N : Presentation Ω) (h : Generic Ω G) (x : (extension N h).obj) :
    ∃ D b, V.Ordinal b ∧ V.sub D b ∧ ∀ J, groundGood V D J → stackedMark M g N h D b J x := by
  obtain ⟨a,Y,R,γ,f,A,U,v,m⟩ := encode_root (extension N h) x
  obtain ⟨B,β,o,s,α,T,Q,H,z⟩ := single_mark N h m.addresses.ord m.bounded
  obtain ⟨_,D,c,b,F,W,Z,l,d,_,_,t⟩ := prepare_mark M g B β o s
  refine ⟨D,b,l,d,?_⟩
  intro J j
  obtain ⟨u,p⟩ := t J j
  obtain ⟨k,e⟩ := z _ p.literal
  exact ⟨a,Y,R,γ,f,A,U,v,B,α,β,T,k,Q,H,c,F,u,W,Z,m,(sharp_marked_actual_packet_in m).1,p,e⟩

theorem stackedMark.atPair {X π : (extension N' h').obj}
    (p : stackedMark M g N' h' D b J X)
    (d : Grid (extension N' h') π) (s : mountedSigns (extension N' h') X) :
    ∃ f l R N, finalPair N' h' X π f l R N := by
  obtain ⟨a,Y,R₀,γ,f₀,A,U,v,B,α,β,T,k,Q,H,c,F,u,W,Z,m,r,_,e⟩ := p
  obtain ⟨f,l,R,N,t,h⟩ := e.games d s
  exact ⟨f,l,R,N,a,Y,R₀,γ,f₀,A,U,v,B,α,β,T,k,_,Q,H,m,r,e,t,h⟩

theorem stackedMark.newParameter {X : (extension N' h').obj}
    (p : stackedMark M g N' h' D b J X) :
    let E := extension N' h'
    ∃ a Y R γ f A U v L, Marked E a Y R γ f A U v X ∧
      sharpLiteralConstructible E A X ∧ forcingTail E (sharpLiteralConstructible E A)
        L (fun z => z = A) γ := by
  obtain ⟨a,Y,R,γ,f,A,U,v,_,_,_,_,_,_,_,_,_,_,_,_,m,r,_,e⟩ := p
  exact ⟨a,Y,R,γ,f,A,U,v,_,m,r,e.literal⟩

end IU13B2.Dyadic.InternalTree.Loom
