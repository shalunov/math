import RelayBox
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

theorem at_inside (h : V.isTrans H) (d : V.mem b H)
    (a : InternalTree.At V b s m n w u v) :
    V.mem n H ∧ V.mem w H ∧ V.mem u H ∧ V.mem v H := by
  obtain ⟨_,_,i,rfl⟩ := a
  exact (fields_inside h (Fragment.components h (h _ d _ i)).2).2.2

theorem ciAxis (side : Bool) (u v i x : Nat) : codesIn (fun V _ r =>
    V.atPair (axis (V := V) side (r u) (r v)) (r i) (r x)) := by
  cases side
  · exact ciEntry u i x
  exact ciEntry v i x

theorem ciDigit (side : Bool) (b s m i z : Nat) : codesIn (fun V _ r =>
    Digit V side (r b) (r s) (r m) (r i) (r z)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciAt (b+5) (s+5) (m+5) 2 4 1 0) (ciAnd (ciAxis
      side 1 0 (i+5) 3) (ciAnd (ciMem (z+5) 4) (ciMem (z+5) 3)))))))))
  intro V H h r k
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,a,l,y⟩
    exact ⟨_,_,⟨_,_,_,a,l⟩,y⟩
  rintro ⟨w,x,⟨n,u,v,a,l⟩,y⟩
  obtain ⟨d,e,j,t⟩ := at_inside h (k b) a
  have f : V.mem (axis (V := V) side u v) H := by
    cases side
    · exact j
    exact t
  exact ⟨_,e,_,(Fragment.components h (h _ f _ l)).2,_,d,_,j,_,t,a,l,y⟩

noncomputable def digitRequest (side : Bool) : Formula :=
  request (ciDigit side 1 2 3 4 0)

theorem PrefixView.columns [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀) (j : ∀ s, digitRequest s ∈ l) :
    Columns E (readDomain e D G₀) := by
  intro side b s m i w z a n
  have c := v.accept (ciDigit side 1 2 3 4 0) (j side)
  exact c _ v.realized.2.2.1 (push b (push s (push m (E.env i))))
    (in_push _ (in_push _ (in_push _ (fun _ => n) a) z) w)

end IU13B2.Dyadic.InternalTree.Loom
