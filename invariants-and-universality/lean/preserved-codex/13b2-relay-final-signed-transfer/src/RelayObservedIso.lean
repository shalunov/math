import RelayObservedInitial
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

theorem iso_generic_pull (e : Inclusion V E) (t : Function.Surjective e.j)
    (W : Stock V) (U : Stock E) {Z : Set E.obj}
    (g : Generic (tripleOrder U) Z) : Generic (tripleOrder W) {x | e.j x ∈ Z} := by
  obtain ⟨M⟩ := triple_presentation W
  obtain ⟨y,i⟩ := g.nonempty
  obtain ⟨x,rfl⟩ := t y
  have a (p) (m : e.j p ∈ Z) := (M.valid _).mpr ((iso_stock e t W U p).mpr (g.valid _ m))
  refine meets_generic M ⟨a,⟨x,i⟩,?_,?_,?_⟩
  · exact fun _ _ b _ w => g.weaker _ b _ ((iso_stock_order e t W U _ _).mp ((M.edge _ _).mp w))
  · intro p q h k
    obtain ⟨z,l,v,w⟩ := g.directed _ h _ k
    obtain ⟨r,rfl⟩ := t z
    exact ⟨r,l,(M.edge _ _).mpr ((iso_stock_order e t W U _ _).mpr v),
      (M.edge _ _).mpr ((iso_stock_order e t W U _ _).mpr w)⟩
  intro D d
  obtain ⟨z,m,u⟩ := g.ground (e.j D)
  obtain ⟨p,rfl⟩ := t z
  rcases u with l|l
  · exact ⟨p,(e.mem _ _).mp l,m⟩
  obtain ⟨q,k,v⟩ := d.2 _ (a _ m)
  exact (l _ ((iso_stock_order e t W U _ _).mp ((M.edge _ _).mp v)) ((e.mem _ _).mpr k)).elim

theorem seen_map (e : Inclusion V E) (j : Inclusion E W₀)
    {H : E.obj} {l : Inclusion V W₀} (eq : ∀ x, j.j (e.j x) = l.j x)
    (h : Visible e H G) : Visible l (j.j H) G := by
  intro y
  refine (j.members _ _).trans ?_
  constructor
  · rintro ⟨z,i,rfl⟩
    obtain ⟨p,q,rfl⟩ := (h _).mp i
    exact ⟨p,q,(eq p).symm⟩
  rintro ⟨p,q,rfl⟩
  exact ⟨_,(h _).mpr ⟨_,q,rfl⟩,eq p⟩

end IU13B2.Dyadic.InternalTree.Loom
