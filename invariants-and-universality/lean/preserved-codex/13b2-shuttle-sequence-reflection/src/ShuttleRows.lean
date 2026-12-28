import ShuttlePort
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def rowName (V : ZFCModel.{0}) (P T F N : V.obj) :=
  ∀ u p, V.atPair N u p ↔ V.mem p P ∧
    ∃ i, V.mem i V.omega ∧ V.atPair T i u ∧ V.mem p (V.app F i)

theorem row_name (P T : V.obj) (w : V.Map F V.omega X) :
    ∃ N, rowName V P T F N := by
  obtain ⟨N,h⟩ := V.relate (V.sUnion (V.sUnion T)) P (push V.omega (push T (V.env F)))
    (fun s => ∃ i y, V.mem i (s 2) ∧ V.atPair (s 3) i (s 0) ∧ V.atPair (s 4) i y ∧ V.mem (s 1) y)
    (by int16410)
  change V.Rel _ _ N (fun u p => ∃ i y, V.mem i V.omega ∧ V.atPair T i u ∧ V.atPair F i y ∧ V.mem p y) at h
  refine ⟨N,?_⟩
  intro u p
  constructor
  · intro m
    obtain ⟨_,_,x,y,r⟩ := h.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
    obtain ⟨i,z,b,k,j,t⟩ := (h.2 _ _ x y).mp m
    exact ⟨y,i,b,k,(map_at w j).symm ▸ t⟩
  rintro ⟨b,i,m,k,j⟩
  exact (h.2 _ _ (second_bound k) b).mpr ⟨i,_,m,k,(w.2 _ m).2,j⟩

theorem row_live (c : Collapse V H A U f forms) (t : V.mem T A)
    (b : V.mem N A) (d : rowName V P T F N) (v p : V.obj) :
    V.atPair (V.app f N) v p ↔
      ∃ x, V.mem x A ∧ V.mem x P ∧ V.app f x = p ∧
        ∃ i, V.mem i V.omega ∧ V.atPair (V.app f T) i v ∧ V.mem x (V.app F i) := by
  constructor
  · intro y
    obtain ⟨w,x,w₀,x₀,h,rfl,rfl⟩ := unpack_packet c b y
    obtain ⟨l,i,k,j,q⟩ := (d _ _).mp h
    have u := (c.graph_entry t (c.hull.digits _ k) w₀).mpr j
    exact ⟨x,x₀,l,rfl,i,k,c.digit k ▸ u,q⟩
  rintro ⟨x,x₀,x₁,rfl,i,k,j,q⟩
  obtain ⟨a,w,a₀,w₀,h,y,rfl⟩ := unpack_packet c t j
  obtain rfl := c.injective _ _ a₀ (c.hull.digits _ k) (y.trans (c.digit k).symm)
  exact (c.graph_entry b w₀ x₀).mpr ((d _ _).mpr ⟨x₁,_,k,h,q⟩)

end IU13B2.Dyadic.InternalTree.Loom
