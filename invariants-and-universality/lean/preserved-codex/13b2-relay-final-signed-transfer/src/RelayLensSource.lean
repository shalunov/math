import RelayBenchLift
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


theorem ciStemMark (k y n : Nat) :
    codesIn (fun V _ r => MarkStem V (r k) (r y) (r n)) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciOrdered (y+2) 1 0)
    (ciSome (ciSome (ciAnd (ciOrdered 2 1 0)
      (ciBex 1 (ciEntry (k+5) 0 (n+5)))))))))
  intro V H h r m
  constructor
  · rintro ⟨p,_,a,_,e,s,_,b,_,j,v,t,z⟩
    exact ⟨p,s,b,v,e.trans (congrArg (V.ordered p) j),t,z⟩
  rintro ⟨p,s,b,v,e,t,z⟩
  obtain ⟨p₀,a₀⟩ := Fragment.components h (e ▸ m y :
    V.mem (V.ordered p (V.ordered s b)) H)
  obtain ⟨s₀,b₀⟩ := Fragment.components h a₀
  exact ⟨_,p₀,_,a₀,e,_,s₀,_,b₀,rfl,v,t,z⟩

theorem ciLit (A C R Z i n p F : Nat) :
    codesIn (fun V _ r => shines V (r A) (r C) (r R) (r Z) (r i) (r n) (r p) (SetOf V (r F))) :=
  ciBex C (ciAnd (ciEntry (R+1) (p+1) 0) (ciBex (F+1)
    (ciAnd (ciMem 0 (A+2)) (ciFeed (Z+2) (i+2) (n+2) 1 0))))

theorem ciStrand (i C F p v : Nat) :
    codesIn (fun V _ r => Fiber V (r i) (r C) (SetOf V (r F)) (r p) (r v)) :=
  ciAnd (ciMem p C) (ciAnd (ciEntry p i v) (ciBex F (ciPrefix (p+1) (i+1) 0)))

end IU13B2.Dyadic.InternalTree.Loom
