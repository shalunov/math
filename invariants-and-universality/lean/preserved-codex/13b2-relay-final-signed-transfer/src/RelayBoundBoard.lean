import RelayBoundWires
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

theorem ciRealOf (w o : Nat) : codesIn (fun V _ r => V.mem (r w) (V.power (r o))) :=
  ciChange (ciSub w o) fun V _ _ _ _ => (V.laws.power_spec _ _).symm

theorem ciPresent (F : Nat) : codesIn (fun V _ s => ∃ i, V.mem i (s F)) :=
  ciChange (ciBex F (ciTruth True)) fun _ _ _ _ _ =>
    exists_congr fun _ => and_iff_left True.intro

theorem ciTraceBits (o π d r X Y n F : Nat) : codesIn (fun V _ s =>
    traceBits V (s o) (s π) (s d) (s r) (s X) (s Y) (s n) (s F)) :=
  ciAnd (ciMem n F) (ciAnd
    (ciBall F (ciAnd (ciMem 0 (o+1)) (ciMem 0 (X+1))))
    (ciAnd (ciPresent F) (ciAnd
      (ciBall F (ciBall (o+1) (ciImp (ciMem 0 (X+2)) (ciImp (ciDataBit (π+2) (Y+2) 1 0) (ciMem 0 (F+2))))))
      (ciAnd
        (ciBall F (ciBall (F+1) (ciBex (F+2) (ciAnd (ciDataBit (π+3) (Y+3) 0 2) (ciDataBit (π+3) (Y+3) 0 1)))))
        (ciBall d (ciBex (F+1) (ciDataBit (π+2) (r+2) 1 0)))))))

theorem ciReaderBoard (o a b r t u w v : Nat) : codesIn (fun V _ s =>
    readerBoard V (s o) (s a) (s b) (V.power (s o)) (readerOf V s r) (s t) (s u) (s w) (s v)) :=
  ciAnd (ciAnd (ciComputed o a b r (r+1) (r+2) (r+3) (r+4) t u)
    (ciAnd (ciTraceBits o (r+5) (r+6) (r+7) (r+8) (r+9) (r+11) u)
    (ciAnd (ciRealOf w o)
      (ciBall o (ciIff (ciMem 0 (w+1)) (ciBex (u+1) (ciDataBit (r+5+2) (r+10+2) 1 0)))))))
    (ciAnd (ciRealOf v o) (ciBall o (ciIff (ciMem 0 (v+1)) (ciDataBit (r+1) (t+1) (r+15+1) 0))))

end IU13B2.Dyadic.InternalTree.Loom
