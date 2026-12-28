import RelayBeamFull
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

variable {d : Cross.Stage V P L T D₀ X Y i}
variable {θ ζ : Formula} {Γ : V.obj}

theorem stage_above (g : Generic (internalOrder d.it.orderOn) G)
    (b : Fiber V i Y (segment V G X) p u) (m : V.mem q Y)
    (l : V.atPair L p q) (k : V.atPair q i v) :
    Fiber V i Y (segment V G X) q v := by
  obtain ⟨x,w⟩ := prefix_exists V q i
  obtain ⟨z,n,s⟩ := b.2.2
  have h := ((d.right _).mp b.1).1
  have t := ((d.right _).mp m).1
  obtain ⟨j,u',_⟩ := d.it.projections.restrict _ d.here _ _ t w
  have e := d.it.transitive _ _ _ h t j l u'
  have f := (d.it.projections.restrict _ d.here _ _ h s).2.2.1 _ j (prefix_early w) e
  exact ⟨m,k,x,(d.before_meets g).weak _ _ n ((d.left _).mpr ⟨j,prefix_early w⟩) f,w⟩

theorem Fixtures.shines (h : Fixtures V Q L k S)
    (c : Cut V Q i X) (b : Cut V Q (V.succ i) Y)
    (w : Mounted d N₀ Y₀ U₀ S₀)
    (g : Generic (internalOrder d.it.orderOn) G)
    {W : Stock (d.world g)} (t : DyadicTables T D₀ i d.site (d.before g) W)
    (f : Fiber V i Y (segment V G X) p u) (n₀ : V.mem n V.omega) :
    let e := checkInclusion d.site (d.before g)
    MarkStem (d.world g) (e.j k) ((d.before g).name u) (e.j n) ↔
      shines V X Y L S i n p (segment V G X) := by
  intro e
  have a := h.read c b w g
  constructor
  · intro m
    obtain ⟨x,r,j⟩ := (a _ _ f _ n₀).mp m
    exact ⟨p,f.1,d.it.orderOn.refl _ ((d.right _).mp f.1).1,x,r,r.2,j⟩
  rintro ⟨q,m,l,y,j,y₀,r⟩
  obtain ⟨v,z⟩ := h.slot ((b _).mp m).1 ((c _).mp y₀).1 d.here n₀ r
  have o := stage_above (d := d) g f m l z
  obtain ⟨u',i',a'⟩ := fiber_below d o f.1 l f.2.2
  obtain rfl := Rise.functional d f.1 f.2.1 i'.2.1
  exact mark_step (W := W) ⟨t.names _ (permit d f),t.names _ (permit d o),
    (t.compares _ _ (permit d f) (permit d o)).mpr a'⟩
      ((a _ _ o _ n₀).mpr ⟨y,j,r⟩)

end IU13B2.Dyadic.InternalTree.Loom
