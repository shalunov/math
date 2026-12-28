import RelayBoundBoard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem ciWitnesses (B F a n : Nat) : codesIn (fun V _ s =>
    ByWitness V (s B) (s F) (s a) (s n)) := by
  apply ciChange (ciBex F (ciBex (F+1) (ciFeed (B+2) (a+2) (n+2) 1 0)))
  intro V H h r m
  exact ⟨fun ⟨p,i,q,j,x,y,s⟩ => ⟨p,q,x,y,i,j,s⟩,
    fun ⟨p,q,x,y,i,j,s⟩ => ⟨p,i,q,j,x,y,s⟩⟩

theorem ciTapeBits (o J B F π g t : Nat) : codesIn (fun V _ s =>
    tapeBits V (s o) (s J) (s B) (s F) (s π) (s g) (s t)) := by
  apply ciChange (ciForeachEntry g (ciBall (o+2) (ciIff (ciDataBit (π+3) (t+3) 2 0) (ciAnd (ciMem 1 (J+3)) (ciWitnesses (B+3) (F+3) 1 0)))))
  intro V H h r m
  exact ⟨fun l i a n k => l i a k n,fun l i a k n => l i a n k⟩

theorem ciBoundFault (o f x y j n : Nat) : codesIn (fun V _ s =>
    Fault V (s o) (V.power (s o)) (s f) V.empty V.empty (s x) (s y) (s j) (s n)) := by
  apply ciChange (ciBex o (ciBex (o+1) (ciSome (ciSome (ciSome
    (ciAnd (ciRealOf 2 (o+5)) (ciAnd (ciRealOf 1 (o+5))
      (ciAnd (ciTag 0 4 3 2 1) (ciAnd (ciEntry (f+5) 0 (n+5))
        (ciAnd (ciMatches (x+5) 2 3) (ciAnd (ciNot (ciMem 4 (j+5)))
          (ciNot (ciMatches (y+5) 1 4)))))))))))))
  intro V H h r m
  constructor
  · rintro ⟨i,p,k,q,u,_,v,_,z,_,a,b,d,e,l,g,t⟩
    exact ⟨i,k,u,v,z,p,q,a,b,d,e,l,.inl g,t⟩
  rintro ⟨i,k,u,v,z,p,q,a,b,rfl,e,l,g,t⟩
  have d := (Fragment.components h (h _ (m f) _ e)).1
  have c := Fragment.components h (Fragment.components h (Fragment.components h d).2).2
  exact ⟨i,p,k,q,u,c.1,v,c.2,_,d,a,b,rfl,e,l,
    g.resolve_right (fun w => V.laws.empty_spec _ w.1),t⟩

theorem ciBoundPass (o f x y t : Nat) : codesIn (fun V _ s =>
    Pass V (s o) (V.power (s o)) (s f) V.empty V.empty (s x) (s y) (s t)) :=
  (ciBex o (ciNot (ciBex (t+1) (ciBoundFault (o+2) (f+2) (x+2) (y+2) 1 0))))

end IU13B2.Dyadic.InternalTree.Loom
