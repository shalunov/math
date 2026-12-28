import RelayOffsetEvery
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

def exposedValue (V : ZFCModel.{0}) (a B p y : V.obj) :=
  ∃ v, V.atPair p a v ∧ interpret V B v = y

theorem exposed_graph (V : ZFCModel.{0}) (X T a B : V.obj) :
    ∃ D, V.Rel X T D (exposedValue V a B) := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V X
  obtain ⟨_,f,l⟩ := Read.evaluate t B
  obtain ⟨D,r⟩ := V.relate X T (push a (V.env f)) (fun s =>
    ∃ v, V.atPair (s 0) (s 2) v ∧ V.atPair (s 3) v (s 1)) (by int16410)
  refine ⟨D,r.1,?_⟩
  intro p y i j
  have step (v) (b : V.atPair p a v) :
      V.atPair f v (interpret V B v) := by
    have z := (Fragment.components t (t _ (t _ m _ i) _ b)).2
    have e : V.app f v = interpret V B v := (interprets V B v).choose_spec _ _ _ l z
    exact e ▸ (l.map.2 _ z).2
  refine (r.2 p y i j).trans ?_
  constructor
  · rintro ⟨v,b,d⟩
    exact ⟨v,b,(map_at l.map (step _ b)).symm.trans (map_at l.map d)⟩
  rintro ⟨v,b,rfl⟩
  exact ⟨v,b,step v b⟩

theorem exposed_read (M : Presentation O) (g : Generic O G) (h : graphCS V p)
    {y : (extension M g).obj} :
    exposedValue (extension M g) ((checkInclusion M g).j a) (filterObj M g)
      ((checkInclusion M g).j p) y ↔ ∃ v, V.atPair p a v ∧ g.name v = y := by
  let e := checkInclusion M g
  constructor
  · rintro ⟨z,b,i⟩
    obtain ⟨j,v,m,q,rfl⟩ := lifted_pair e p _ _ b h.1
    obtain rfl := e.inj _ _ q
    exact ⟨v,m,(interpret_name M g v).symm.trans i⟩
  rintro ⟨v,m,rfl⟩
  exact ⟨_,(e.graph _ _ _).mpr m,interpret_name M g v⟩

end IU13B2.Dyadic.InternalTree.Loom
