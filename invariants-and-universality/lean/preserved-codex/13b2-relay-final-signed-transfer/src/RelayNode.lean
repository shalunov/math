import RelayComparison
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

theorem ciFrame (o c S a f B s m n w u v : Nat) : codesIn (fun V _ r =>
    InternalTree.Frame V (r o) (r c) (r S) (r a) (r f) (r B) (r s) (r m) (r n) (r w) (r u) (r v)) := by
  apply ciChange (ciAnd (ciMem s S) (ciAnd (ciMem m o) (ciAnd (ciMem n o) (ciAnd (ciMem w o) (ciAnd (ciSub n w)
      (ciAnd (ciMap u m c) (ciAnd (ciMap v m c) (ciAnd (ciPad w u) (ciAnd (ciPad w v) (ciAnd
      (ciDistinct m u) (ciAnd (ciConsistent a f m n w u v) (ciReject o c a B s m n u
      v))))))))))))
  intro V H _ r _
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
  intro p
  exact ⟨p.stem,p.arity,p.level,p.width,p.longer,p.inputs,p.labels,p.padX,p.padY,
    p.distinct,p.agrees,p.reject⟩

theorem ciNode (o c S a f B z : Nat) : codesIn (fun V _ r =>
    Node V (r o) (r c) (r S) (r a) (r f) (r B) (r z)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciBox (z+6) 5 4 3 2 1 0) (ciFrame (o+6)
      (c+6) (S+6) (a+6) (f+6) (B+6) 5 4 3 2 1 0))))))))
  intro V H h r k
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,p⟩
    exact ⟨_,_,_,_,_,_,p⟩
  rintro ⟨_,_,_,_,_,_,t,e⟩
  obtain ⟨g,b,d,y₀,i,j⟩ := fields_inside h ((congrArg (fun x => V.mem x H) t).mp (k z))
  exact ⟨_,g,_,b,_,d,_,y₀,_,i,_,j,t,e⟩

theorem ciStep (x y : Nat) : codesIn (fun V _ r =>
    InternalTree.Step V (r x) (r y)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciBox
      (x+10) 9 8 7 6 5 4) (ciAnd (ciBox (y+10) 9 8 3 2 1 0) (ciAnd (ciSucc 7 3) (ciAnd (ciSub 6 2)
      (ciAnd (ciSame 8 6 5 1) (ciSame 8 6 4 0))))))))))))))))
  intro V H h r k
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,p⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,t,e,u⟩
  obtain ⟨g,b,d,y₀,i,j⟩ := fields_inside h ((congrArg (fun x => V.mem x H) t).mp (k x))
  obtain ⟨_,_,l,m,n,v⟩ := fields_inside h ((congrArg (fun x => V.mem x H) e).mp (k y))
  exact ⟨_,g,_,b,_,d,_,y₀,_,i,_,j,_,l,_,m,_,n,_,v,t,e,u⟩

end IU13B2.Dyadic.InternalTree.Loom
