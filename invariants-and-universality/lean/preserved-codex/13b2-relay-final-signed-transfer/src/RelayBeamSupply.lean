import RelayBeamShine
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

def sheetPool (V : ZFCModel.{0}) (i Y H : V.obj) :=
  V.isTrans H ∧ V.mem Y H ∧ ∀ D, V.mem D H → V.sub D Y →
    ∃ N, V.mem N H ∧ Rise.Sheet V i Y Y D N

theorem sheetPool.make (V : ZFCModel.{0}) (i Y : V.obj) :
    ∃ H, sheetPool V i Y H ∧ allSubsets V H := by
  obtain ⟨S,z⟩ := Rise.sheets V i Y Y
  obtain ⟨H,j,k⟩ := high_enough V (V.pair Y S)
  have y := k.algebra.trans _ j Y ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have s := k.algebra.trans _ j S ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  refine ⟨_,⟨k.algebra.trans,y,fun D _ _ => ?_⟩,k.subsets⟩
  obtain ⟨_,n,m⟩ := z D
  exact ⟨_,k.algebra.trans _ s _ n,m⟩

theorem Fixtures.supply (h : Fixtures V Q L k S)
    (c : Cut V Q i X) (b : Cut V Q (V.succ i) Y)
    (w : Mounted d N₀ Y₀ U₀ S₀)
    (g : Generic (internalOrder d.it.orderOn) G)
    {W : Stock (d.world g)} (t : DyadicTables T D₀ i d.site (d.before g) W)
    (p : sheetPool V i Y H)
    {H' : (d.world g).obj} (o : HighEnough (d.world g) H')
    (a : ∀ x, V.mem x H → (d.world g).mem ((d.before g).name x) H') :
    let e := checkInclusion d.site (d.before g)
    fulfilled V H Y L i (segment V G X) (d.world g) H' (d.before g).name ∧
    beacon V H X Y L S i k (segment V G X) (d.world g) H' e (d.before g).name := by
  intro e
  refine ⟨⟨?_,?_,?_⟩,?_,fun _ _ f _ n => h.shines c b w g t f n⟩
  · intro x v f Q m r
    obtain rfl := (real_unique o.algebra o.subsets o.omega m r).symm
    have l := (Fragment.components p.1 (p.1 _ (p.1 _ p.2.1 _ f.1) _ f.2.1)).2
    exact (full_valid W o.algebra o.subsets m (a _ l)).mpr (t.names _ (permit d f))
  · intro x y v u f f' z
    exact Rise.back d g W t f f' (reflect_compatible W o.algebra o.subsets o.omega
      (t.names _ (permit d f)) (t.names _ (permit d f')) z)
  · intro D j f
    obtain ⟨N,n,z⟩ := p.2.2 D j f.1
    exact ⟨N,n,z,full_dense W o.algebra o.subsets o.omega (a _ n)
      (Rise.sheet_dense d g W t f z)⟩
  obtain ⟨N,n,z⟩ := p.2.2 _ p.2.1 (refl _)
  exact ⟨N,n,z,full_cover g t z o⟩

end IU13B2.Dyadic.InternalTree.Loom
