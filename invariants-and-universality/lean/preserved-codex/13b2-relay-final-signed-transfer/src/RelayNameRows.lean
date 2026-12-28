import RelayReadSignal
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

def namesRows (V : ZFCModel.{0}) (A f Y N τ : V.obj) :=
  (∀ u t, V.atPair τ u t → V.mem t Y ∧ ∃ p, V.mem p A ∧ V.atPair N p t ∧
    Checked V Y (V.app f p) u) ∧
  ∀ p t, V.mem p A → V.mem t Y → V.atPair N p t → ∃ u, V.atPair τ u t ∧ Checked V Y (V.app f p) u

theorem name_rows (c : Collapse V H A U f forms) (Y N : V.obj) :
    ∃ τ, namesRows V A f Y N τ := by
  obtain ⟨T,h,l⟩ := IU11121.Extension.family (x := U) (fun x _ => labels_total V Y x)
  obtain ⟨τ,r⟩ := V.relate (V.sUnion (V.sUnion T)) Y (push A (push N (push f (V.env T))))
    (fun s => ∃ p i, V.mem p (s 2) ∧ V.atPair (s 3) p (s 1) ∧ V.atPair (s 4) p i ∧ V.atPair (s 5) i (s 0))
    (by int16410)
  refine ⟨τ,?_,?_⟩
  · intro u t b
    obtain ⟨_,_,q,k,e⟩ := r.1 _ b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨_,_,m,x,y,z⟩ := (r.2 _ _ q k).mp b
    exact ⟨k,_,m,x,T,h,map_at c.maps.1 y ▸ z⟩
  intro p t m i j
  obtain ⟨_,u⟩ := l _ (c.maps.1.2 _ m).1
  exact ⟨_,(r.2 _ _ (IU11121.Extension.second_bound u) i).mpr
    ⟨_,_,m,j,(c.maps.1.2 _ m).2,u⟩,T,h,u⟩

theorem rows_visible (d : namesRows V A f M.carrier N τ)
    (g : Generic O G) (a : ∀ p, V.mem p A → (p ∈ I ↔ ∃ t ∈ G, V.atPair N p t)) :
    Visible (checkInclusion M g) (g.name τ) (ownFilter V A f I) := by
  intro v
  refine (g.members _ _).trans ?_
  constructor
  · rintro ⟨u,t,h,w,rfl⟩
    obtain ⟨_,_,m,k,l⟩ := d.1 _ _ w
    exact ⟨_,⟨_,m,(a _ m).mpr ⟨_,h,k⟩,rfl⟩,check_eq M g l⟩
  rintro ⟨_,⟨_,m,j,rfl⟩,rfl⟩
  obtain ⟨_,i,r⟩ := (a _ m).mp j
  obtain ⟨_,k,h⟩ := d.2 _ _ m ((M.valid _).mpr (g.valid _ i)) r
  exact ⟨_,_,i,k,(check_eq M g h).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
