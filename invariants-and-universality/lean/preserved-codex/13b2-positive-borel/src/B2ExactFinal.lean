import B2CutStrategy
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

def actualPairFailure (M : Presentation O) (g : Generic O S) :=
  let E := extension M g
  ∃ X, vertical E X ∧ closedTests E X ∧ mountedSigns E X ∧
    ∀ A γ, E.Ordinal γ → E.sub A γ → ∀ π, Grid E π →
      ∃ B α β T k J Q H f l R N, iteratedMark M g A γ B α β T k J Q H ∧
        (¬won E R ∨ ¬won E N) ∧
        missedInside E (sharpMarkedGenericImage M g B) Q H π X f l R N ∧
        ∀ i, checkedTail M g J k i → ∃ Z, imageCut E (sharpMarkedGenericImage M g B)
          (packetValue M g T) i Z ∧ missedInside E (fun x => E.mem x Z) Q H π X f l R N

theorem failures_in_every_cut [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : allLiteralTails V)
    (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (n : ¬sameWorldBT (extension M g)) : actualPairFailure M g := by
  obtain ⟨X,_,e,t,w,l⟩ := missing_pair sys hc M g n
  refine ⟨X,e,t,w,?_⟩
  intro A γ o a π d
  obtain ⟨B,α,β,T,k,J,Q,H,v⟩ := h.exactNext M g A γ o a
  obtain ⟨f,r,R,N,j,b⟩ := v.games d w
  have miss := l _ _ _ _ _ _ _ _ d j
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,v,miss,j.miss miss,?_⟩
  intro i c
  obtain ⟨Z,y,q⟩ := b i c
  exact ⟨_,y,q.miss miss⟩

theorem actual_final_run [Countable V.obj] {δ : V.obj} (w : Woodin V δ)
    (h : allLiteralTails V) :
    ∃ G, ∃ z : Generic (first V) G,
      let W := Ext z
      CH W ∧ allLiteralTails W ∧ ∃ P L T D φ ψ, ∃ sys : Construction.System W P L T D φ ψ,
        GroundResults sys ∧ ∃ G', ∃ g : Generic (internalOrder sys.iter.orderOn) G',
          let M := Cross.graph sys.iter.orderOn
          let E := extension M g
          let δ' := (checkInclusion M g).j (ck z δ)
          Woodin E δ' ∧ E.mem E.omegaTwo δ' ∧ Countable E.obj ∧ FinalResults sys M g ∧
          allLiteralTails E ∧ (sameWorldBT E ∨ actualPairFailure M g) := by
  obtain ⟨_,_,z,_,_,_,ch,_,P,L,T,D,φ,ψ,sys,a,_,_,_,_,_,_,_,_,g,_,_,_,p,b,c,u⟩ := woodin_run w
  have : Countable (Ext z).obj := extension_countable (pres V) z
  have t := h.push (pres V) z
  let M := Cross.graph sys.iter.orderOn
  refine ⟨_,z,ch,t,P,L,T,D,φ,ψ,sys,a,_,g,p,b,c,u,t.push M g,?_⟩
  exact or_iff_not_imp_left.mpr (failures_in_every_cut t sys ch M g)

end IU13B2.Dyadic.InternalTree.Loom
