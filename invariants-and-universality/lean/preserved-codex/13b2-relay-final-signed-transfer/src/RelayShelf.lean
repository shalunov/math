import RelayLiteral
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

theorem shelf_hands (W : Stock V) (h : FirstTrace.Fragment V H) (x : Portion V H (C V) X)
    (d : V.mem K H) (e : handShelf V H V.omega X K) : Portion V H W.hands K := by
  intro s
  constructor
  · intro i
    have a := h.transitive _ d _ i
    obtain ⟨m,q⟩ := (e _ a).mp i
    exact ⟨a,(W.handsets _).mpr ⟨fun _ j => ((x _).mp (m _ j)).2,(inside_finite h a).mp q⟩⟩
  rintro ⟨a,i⟩
  obtain ⟨m,q⟩ := (W.handsets _).mp i
  exact (e _ a).mpr ⟨fun _ j => (x _).mpr ⟨h.transitive _ a _ j,m _ j⟩,
    (inside_finite h a).mpr q⟩

theorem shelf_product (h : FirstTrace.Fragment V H) (v : ValidStems W S)
    (p : Portion V H W.hands K) (r : V.Product S K Q) : Portion V H W.Q Q := by
  intro z
  constructor
  · intro i
    obtain ⟨_,_,b,c,rfl⟩ := (r _).mp i
    obtain ⟨m,n⟩ := (v _).mp b
    exact ⟨h.ordered (valid_inside h v b) ((p _).mp c).1,
       (stock_pair W _ _).mpr ⟨m,((p _).mp c).2,n⟩⟩
  rintro ⟨a,i⟩
  obtain ⟨_,_,⟨m,u,t⟩,rfl⟩ := split_stock W i
  exact (r _).mpr ⟨_,_,(v _).mpr ⟨m,t⟩,(p _).mpr ⟨(Fragment.components h.transitive a).2,u⟩,rfl⟩

def carrierInside (V : ZFCModel.{0}) (H : V.obj) (W : Stock V) :=
  ∃ S K Q, ValidStems W S ∧ V.mem S H ∧ Portion V H W.hands K ∧ V.mem K H ∧
    Portion V H W.Q Q ∧ V.mem Q H ∧ V.Product S K Q

theorem inside_carrier (W : Stock V) (r : FirstTrace.Roster V U X P)
    (y : shelves V U V.omega V.empty) : carrierInside V U W := by
  obtain ⟨⟨S,i,s⟩,⟨K,j,t⟩⟩ := y _ r.space (fun a b =>
    (r.points a).trans ((and_iff_right b).trans (V.laws.power_spec _ _)))
  obtain ⟨Q,d,w⟩ := r.1.product i j
  have v := shelf_stems W r.1 r.points i s
  have z := shelf_hands W r.1 r.points j t
  exact ⟨_,_,_,v,i,z,j,shelf_product r.1 v z w,d,w⟩

end IU13B2.Dyadic.InternalTree.Loom
