import RelayLedgerRequest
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

theorem request_iff {mode : Bool} (u : fetchParam mode V F t (packets V X f p))
    (j : V.atPair f a k) (r : V.atPair p a v) (m : V.sub H X) (c : followsTo V X F f H a)
    (o : V.Ordinal a) (q : ∀ b, V.atPair f b k → b = a) (w : graphCS V p) :
    slotRequest mode V (V.ordered (V.ordered F t) k) y ↔ readsBefore V H a v y := by
  refine ⟨?_,request_in u j r m c⟩
  rintro ⟨F',t',k',X',f',p',u',z,a',v',H',i,e,l,rfl,d,b,m',c',r'⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) i
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain ⟨rfl,h⟩ := ordered_inj (M := V) (fetch_unique u l)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
  obtain rfl := q _ d
  obtain rfl := w.2.1 _ _ _ b r
  exact (agreesTo.read (followsTo.unique o m' m c' c)).mp r'

theorem request_output {mode : Bool} (it : Iteration V P L T D₀)
    (z : readsSlots it (slotRequest mode) x q)
    (d : V.atPair q a w) (l : Cut V P a Q)
    (M : Presentation (internalOrder (cut_order it.orderOn l)))
    (g : Generic (internalOrder (cut_order it.orderOn l)) G)
    {t X f p b v H : (extension M g).obj}
    (key : g.name x = (extension M g).ordered (filterObj M g) t)
    (u : fetchParam mode (extension M g) (filterObj M g) t (packets (extension M g) X f p))
    (j : (extension M g).atPair f b ((checkInclusion M g).j a))
    (r : (extension M g).atPair p b v) (m : (extension M g).sub H X)
    (c : followsTo (extension M g) X (filterObj M g) f H b)
    (o : (extension M g).Ordinal b)
    (k : ∀ i, (extension M g).atPair f i ((checkInclusion M g).j a) → i = b)
    (s : graphCS (extension M g) p)
    (h : ∃ n, permitted V T a G n ∧ readsBefore (extension M g) H b v (g.name n)) :
    readsBefore (extension M g) H b v (g.name w) := by
  have i := z _ _ d _ l M g
  dsimp only at i
  rw [key] at i
  have y := fun y => request_iff (y := y) u j r m c o k s
  obtain ⟨n,n₀,n₁⟩ := h
  exact (y _).mp (i.2 ⟨n,n₀,(y _).mpr n₁⟩)

end IU13B2.Dyadic.InternalTree.Loom
