import RelayBoundSuccess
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

theorem ciFeed (T i a n j : Nat) :
    codesIn (fun V _ r => Wire V (r T) (r i) (r a) (r n) (r j)) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciOrdered 1 (i+2) (a+2)) (ciAnd (ciOrdered 0 (n+2) (j+2)) (ciEntry (T+2) 1 0)))))
  intro V H h r m
  constructor
  · exact fun ⟨x,_,y,_,b⟩ => ⟨x,y,b⟩
  rintro ⟨x,y,b⟩
  have t := Fragment.components h (h _ (m T) _ b.2.2)
  exact ⟨x,t.1,y,t.2,b⟩

theorem ciRaw (o π T i a F d j k n : Nat) : codesIn (fun V _ r =>
    rawSignal V (r o) (r π) (r T) (r i) (r a) (r F) (r d) (r j) (r k) (r n)) :=
  (ciBex o (ciAnd (ciBex (F+1) (ciFeed (T+2) (i+2) (a+2) 1 0)) (ciPosition (π+1) (d+1) (j+1) (k+1) (n+1) 0)))

theorem ciSuccess (o z u π T i a F t : Nat) : codesIn (fun V _ r =>
    Success V (r o) (r z) (r u) (r π) (r T) (r i) (r a) (r F) (r t)) := by
  apply ciChange (ciAnd
    (ciBall o (ciImp (ciRaw (o+1) (π+1) (T+1) (i+1) (a+1) (F+1) (z+1) (z+1) (z+1) 0) (ciDataBit (π+1) (t+1) (a+1) 0)))
    (ciBall o (ciBex (o+1) (ciNot (ciBex (o+2) (ciAnd (ciDataBit (π+3) (t+3) (a+3) 0) (ciRaw (o+3) (π+3) (T+3) (i+3) (a+3) (F+3) (u+3) 2 1 0)))))))
  exact fun _ _ _ _ _ => success_iff

theorem ciComputes (o z u π X Y T t F i : Nat) : codesIn (fun V _ r =>
    Computes V (r o) (r z) (r u) (r π) (r X) (r Y) (r T) (r t) (r F) (r i)) :=
  (ciAnd (ciMem i X) (ciBall o (ciImp (ciEntry (Y+1) (i+1) 0) (ciSuccess (o+1) (z+1) (u+1) (π+1) (T+1) (i+1) 0 (F+1) (t+1)))))

theorem ciComputed (o z u π X Y T L t F : Nat) : codesIn (fun V _ r =>
    Computed V (r o) (r z) (r u) (r π) (r X) (r Y) (r T) (r L) (r t) (r o) (r F)) := by
  apply ciChange (ciAnd (ciSub F o) (ciBall o (ciIff (ciMem 0 (F+1)) (ciComputes (o+1) (z+1) (u+1) (π+1) (X+1) (Y+1) (T+1) (t+1) (F+1) 0))))
  exact fun _ _ _ _ _ =>
    ⟨fun ⟨b,t⟩ => ⟨b,⟨fun _ i => i,fun _ _ _ i _ => i⟩,t⟩,fun ⟨b,_,t⟩ => ⟨b,t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
