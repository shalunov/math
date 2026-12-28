import RelayOldColumns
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

def Residual (V : ZFCModel.{0}) (P a : V.obj) (G : Set V.obj) (e : Inclusion V E) (X : E.obj) :=
  ∀ y, E.mem y X ↔ ∃ p, InFibre V P a G p ∧ e.j p = y

theorem residual_set (it : Iteration V P L T D₀) (j : V.mem a V.omegaTwo)
    (c : Cut V P a Q) (e : Inclusion V E) {B : E.obj} (h : Visible e B G)
    (g : Meets V Q L G) :
    ∃ X, Residual V P a G e X := by
  obtain ⟨R,r⟩ := V.relate P Q (V.env a)
    (fun u => Bank13B2.Prefix V (u 0) (u 2) (u 1)) (by unfold Bank13B2.Prefix; int16410)
  change V.Rel P Q R (fun p q => Bank13B2.Prefix V p a q) at r
  obtain ⟨X,b⟩ := E.cut (e.j P) (push B (E.env (e.j R)))
    (fun u => ∃ t, E.mem t (u 1) ∧ E.atPair (u 2) (u 0) t) (by int16410)
  refine ⟨X,fun y => (b _).trans ?_⟩
  constructor
  · rintro ⟨x,t,i,k⟩
    obtain ⟨p,m,rfl⟩ := (e.members _ _).mp x
    obtain ⟨q,u,rfl⟩ := (h _).mp i
    exact ⟨p,⟨m,q,u,(r.2 _ _ m (g.inside _ u)).mp ((e.graph _ _ _).mp k)⟩,rfl⟩
  rintro ⟨p,⟨m,q,u,l⟩,rfl⟩
  have z := (it.projections.restrict _ j _ _ m l).1
  exact ⟨(e.mem _ _).mpr m,e.j q,(h _).mpr ⟨q,u,rfl⟩,
    (e.graph _ _ _).mpr ((r.2 _ _ m ((c _).mpr ⟨z,prefix_early l⟩)).mpr l)⟩

theorem Residual.old {X : E.obj} (w : Residual V P a G e X) (p : V.obj) :
    E.mem (e.j p) X ↔ InFibre V P a G p := by
  rw [w]
  constructor
  · rintro ⟨q,m,t⟩
    exact e.inj _ _ t ▸ m
  exact fun h => ⟨p,h,rfl⟩

theorem Residual.orderOn {X : E.obj} (w : Residual V P a G e X) (o : OrderOn V P L) :
    OrderOn E X (e.j L) := by
  constructor
  · intro p m
    obtain ⟨p',i,rfl⟩ := (w _).mp m
    exact (e.graph _ _ _).mpr (o.refl p' i.1)
  intro x y z m n l b d
  obtain ⟨p,i,rfl⟩ := (w _).mp m
  obtain ⟨q,j,rfl⟩ := (w _).mp n
  obtain ⟨r,k,rfl⟩ := (w _).mp l
  exact (e.graph _ _ _).mpr (o.transitive p q r i.1 j.1 k.1
    ((e.graph _ _ _).mp b) ((e.graph _ _ _).mp d))

end IU13B2.Dyadic.InternalTree.Loom
