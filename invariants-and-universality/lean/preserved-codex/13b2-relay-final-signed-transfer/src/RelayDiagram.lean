import RelayLive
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

def diagramRow (V : ZFCModel.{0}) (A f L i j : V.obj) :=
  ∃ x y p a b, V.mem x A ∧ V.mem y A ∧ V.mem p A ∧
    V.atPair f x a ∧ V.atPair f y b ∧ V.atPair f p j ∧
    i = V.ordered a b ∧ Bisim V L p x y

theorem dDiagramRow (V : ZFCModel.{0}) (A f L i j : Nat) :
    V.D (fun s => diagramRow V (s A) (s f) (s L) (s i) (s j)) := by
  unfold diagramRow
  repeat first | apply dBisim | apply D.some | apply D.both | apply D.atom | apply D.atPair
               | apply D.orderedEq

theorem diagram_row (d : Collapse V H A U f forms) (m : V.mem x A) (n : V.mem y A)
    (h : V.mem p A) :
    diagramRow V A f L (V.ordered (V.app f x) (V.app f y)) (V.app f p) ↔ Bisim V L p x y := by
  constructor
  · rintro ⟨u,v,t,a,b,i,j,k,l,q,s,r,w⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
    have a₀ := d.injective _ _ m i (map_at d.maps.1 l).symm
    have b₀ := d.injective _ _ n j (map_at d.maps.1 q).symm
    have p₀ := d.injective _ _ h k (map_at d.maps.1 s).symm
    exact a₀.symm ▸ b₀.symm ▸ p₀.symm ▸ w
  intro w
  exact ⟨_,_,_,_,_,m,n,h,(d.maps.1.2 _ m).2,(d.maps.1.2 _ n).2,(d.maps.1.2 _ h).2,rfl,w⟩

def agreementTable (V : ZFCModel.{0}) (A f L R : V.obj) :=
  ∀ x y p, V.mem x A → V.mem y A → V.mem p A →
    (V.atPair R (V.ordered (V.app f x) (V.app f y)) (V.app f p) ↔ Bisim V L p x y)

theorem agreement_table (d : Collapse V H A U f forms) (L : V.obj) :
    ∃ R, agreementTable V A f L R := by
  obtain ⟨T,t⟩ := V.cartesian U U
  obtain ⟨R,r⟩ := V.relate T U (push A (push f (V.env L)))
    (fun s => diagramRow V (s 2) (s 3) (s 4) (s 0) (s 1)) (by apply dDiagramRow)
  refine ⟨R,fun x y p m n h => (r.2 _ _ ?_ (d.maps.1.2 _ h).1).trans (diagram_row d m n h)⟩
  exact (t _).mpr ⟨_,_,(d.maps.1.2 _ m).1,(d.maps.1.2 _ n).1,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
