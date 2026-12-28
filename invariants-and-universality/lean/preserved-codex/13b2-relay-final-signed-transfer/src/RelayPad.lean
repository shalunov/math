import RelayColumn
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

theorem entry_inside (h : V.isTrans H) (u : V.mem f H) (a : V.atPair f x y) :
    V.mem x H ∧ V.mem y H :=
  Fragment.components h (h _ u _ a)

theorem ciPad (w u : Nat) :
    codesIn (fun V _ r => Pad V (r w) (r u)) := by
  apply ciChange (ciAll (ciAll (ciImp (ciEntry (u+2) 1 0) (ciSub 0 (w+2)))))
  intro V H h r k
  constructor
  · intro l i x p
    obtain ⟨a,b⟩ := entry_inside h (k u) p
    exact l _ a _ b p
  exact fun l i _ x _ => l i x

theorem ciDistinct (m u : Nat) :
    codesIn (fun V _ r => Distinct V (r m) (r u)) := by
  apply ciChange (ciAll (ciAll (ciAll (ciImp (ciMem 2 (m+3)) (ciImp (ciMem 1 (m+3)) (ciImp (ciEntry (u+3) 2 0)
      (ciImp (ciEntry (u+3) 1 0) (ciEq 2 1))))))))
  intro V H h r k
  constructor
  · intro l i j x a b p q
    exact l _ (h _ (k m) _ a) _ (h _ (k m) _ b) _ (entry_inside h (k u) p).2 a b p q
  exact fun l i _ j _ x _ => l i j x

theorem ciSame (m w u v : Nat) :
    codesIn (fun V _ r => Same V (r m) (r w) (r u) (r v)) := by
  apply ciChange (ciAll (ciAll (ciAll (ciImp (ciMem 2 (m+3)) (ciImp (ciEntry (u+3) 2 1) (ciImp (ciEntry (v+3) 2
      0) (ciMatches 1 0 (w+3))))))))
  intro V H h r k
  constructor
  · intro l i x y a p q
    exact l _ (h _ (k m) _ a) _ (entry_inside h (k u) p).2 _ (entry_inside h (k v) q).2 a p q
  exact fun l i _ x _ y _ => l i x y

theorem ciConsistent (a f m n w u v : Nat) : codesIn (fun V _ r =>
    InternalTree.Consistent V (r a) (r f) (r m) (r n) (r w) (r u) (r v)) := by
  apply ciChange (ciAll (ciAll (ciAll (ciAll (ciAll (ciAll (ciImp (ciMem 5 (m+6)) (ciImp (ciEntry (u+6) 5 4)
      (ciImp (ciEntry (v+6) 5 3) (ciImp (ciEntry (a+6) 2 1) (ciImp (ciEntry (f+6) 2 0) (ciImp (ciMem
      0 (n+6)) (ciImp (ciMatches 4 2 (w+6)) (ciMatches 3 1 (n+6)))))))))))))))
  intro V H h r k
  constructor
  · intro l i x y z t j a' p q g e j'
    obtain ⟨d,b⟩ := entry_inside h (k a) g
    exact l _ (h _ (k m) _ a') _ (entry_inside h (k u) p).2 _ (entry_inside h (k v) q).2
      _ d _ b _ (h _ (k n) _ j') a' p q g e j'
  exact fun l i _ x _ y _ z _ t _ j _ => l i x y z t j

theorem ciShort (t n : Nat) : codesIn (fun V _ r => InternalTree.Short V (r t) (r n)) := by
  apply ciChange (ciAll (ciAll (ciAll (ciAll (ciImp (ciRow (t+4) 3 2 1 0) (ciAnd (ciSub 3 (n+4)) (ciSub 2
      (n+4))))))))
  intro V H h r k
  constructor
  · intro l i j x y a
    obtain ⟨b,d⟩ := Fragment.components h (h _ (k t) _ a)
    obtain ⟨e,f⟩ := Fragment.components h d
    exact l _ b _ e _ (Fragment.components h f).1 _ (Fragment.components h f).2 a
  exact fun l i _ j _ x _ y _ => l i j x y

end IU13B2.Dyadic.InternalTree.Loom
