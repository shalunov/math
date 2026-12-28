import RelayPad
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

theorem ciOut (o c s i x v : Nat) :
    codesIn (fun V _ r => Out V (r o) (r c) (r s) (r i) (r x) (r v)) :=
  (ciAnd (ciMem v c) (ciBex o (ciBex (c+1) (ciAnd (ciRow (s+2) (i+2) 1 0 (v+2)) (ciMatches (x+2)
      0 1)))))

theorem ciTests (o c s t x y : Nat) :
    codesIn (fun V _ r => IU13B2.Dyadic.Tests V (r o) (r c) (r s) (r t) (r x) (r y)) :=
  (ciBall o (ciImp (ciNot (ciBex (c+1) (ciOut (o+2) (c+2) (t+2) 1 (x+2) 0))) (ciBall (c+1) (ciImp
      (ciOut (o+2) (c+2) (s+2) 1 (x+2) 0) (ciMatches (y+2) 0 1)))))

theorem ciCompare (o c f s K t Y : Nat) :
    codesIn (fun V _ r => Compare V (r o) (r c) (r f) (r s) (r K) (r t) (r Y)) :=
  (ciAnd (ciSub t s) (ciAnd (ciSub Y K) (ciBall Y (ciBex (c+1) (ciAnd (ciEntry (f+2) 1 0)
      (ciTests (o+2) (c+2) (s+2) (t+2) 1 0))))))

theorem ciReject (o c a B s m n u v : Nat) : codesIn (fun V _ r =>
    InternalTree.Reject V (r o) (r c) (r a) (r B) (r s) (r m) (r n) (r u) (r v)) := by
  apply ciChange (ciAll (ciAll (ciAll (ciImp (ciMem 0 (B+3)) (ciImp (ciOrdered 0 2 1) (ciAnd (ciNot (ciCompare
      (o+3) (c+3) (a+3) (s+3) 1 2 1)) (ciImp (ciSub (s+3) 2) (ciImp (ciShort 2 (n+3)) (ciSome (ciSome
      (ciSome (ciAnd (ciMem 2 (m+6)) (ciAnd (ciEntry (u+6) 2 1) (ciAnd (ciEntry (v+6) 2 0) (ciNot
      (ciTests (o+6) (c+6) 5 (s+6) 1 0))))))))))))))))
  intro V H h r k
  constructor
  · intro q t K p l d
    subst p
    have z := h _ (k B) _ l
    obtain ⟨b,e⟩ := Fragment.components h z
    obtain ⟨g,w⟩ := q _ b _ e _ z l rfl
    refine ⟨g,fun i j => ?_⟩
    obtain ⟨_,_,_,_,_,_,w'⟩ := w i j
    exact ⟨_,_,_,w'⟩
  intro q t _ K _ p _ l d
  obtain ⟨g,w⟩ := q _ _ _ l d
  refine ⟨g,fun i j => ?_⟩
  obtain ⟨_,_,_,i',p',q',l'⟩ := w i j
  exact ⟨_,h _ (k m) _ i',_,(entry_inside h (k u) p').2,_,(entry_inside h (k v) q').2,
    i',p',q',l'⟩

end IU13B2.Dyadic.InternalTree.Loom
