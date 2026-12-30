import RelayLineRecover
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

def inTile (V : ZFCModel.{0}) (o e c b Y A k z : V.obj) :=
  V.mem z A ∧ ∃ x y, z = V.ordered x y ∧ inLineBand V o e c b Y k x ∧ inLineBand V o e c b Y k y

theorem tile_exists (h : lineModel V X b Y) (u : V.Product Y Y H)
    (c : closedBT V) (v : lineVertical V Y b A) (t : lineTests V Y b A)
    (s : sigmaOn V H S) (o : ∀ A, linePlaneOpen V H b A → V.mem A S) (m : V.mem k V.omega) :
    ∃ B, V.mem B S ∧ ∀ z, V.mem z B ↔ inTile V V.omega V.empty (C V) b Y A k z := by
  obtain ⟨U,w⟩ := isBand.exists V b Y k
  have a := w.isOpen h m
  by_cases p : ∃ x, V.mem x U
  · obtain ⟨_,i⟩ := p
    obtain ⟨_,d⟩ := bandClamp.make h w m i
    obtain ⟨_,q⟩ := bandRelation.exists h U A
    obtain ⟨D,l,e⟩ := q.recover h u a d (q.borel c h a d v t) s o
    obtain ⟨Z,j⟩ := V.cartesian U U
    obtain ⟨B,r⟩ := V.cut D (V.env Z) (fun g => V.mem (g 0) (g 1)) (by int16410)
    change ∀ z, V.mem z B ↔ V.mem z D ∧ V.mem z Z at r
    refine ⟨B,s.meet _ _ _ l (o _ (line_rectangle u j a a)) r,?_⟩
    intro z
    rw [r,j]
    constructor
    · rintro ⟨f,x,y,i₁,i₂,rfl⟩
      exact ⟨(e _ _ i₁ i₂).mp f,_,_,rfl,(w _).mp i₁,(w _).mp i₂⟩
    rintro ⟨f,x,y,rfl,i₁,i₂⟩
    have x₀ := (w _).mpr i₁
    have y₀ := (w _).mpr i₂
    exact ⟨(e _ _ x₀ y₀).mpr f,_,_,x₀,y₀,rfl⟩
  refine ⟨_,o V.empty ⟨fun _ e => (V.laws.empty_spec _ e).elim,
    fun _ _ _ _ e => (V.laws.empty_spec _ e).elim⟩,?_⟩
  intro z
  apply iff_of_false (V.laws.empty_spec _)
  rintro ⟨_,x,_,_,i,_⟩
  exact p ⟨x,(w _).mpr i⟩

theorem closedBT.line (c : closedBT V) : lineBT V := by
  intro X b Y H h u A z v t
  refine ⟨z,?_⟩
  intro S s o
  obtain ⟨_,r⟩ := V.relate V.omega S
    (push V.omega (push V.empty (push (C V) (push b (push Y (V.env A))))))
    (fun l => ∀ w, V.mem w (l 1) ↔ inTile V (l 2) (l 3) (l 4) (l 5) (l 6) (l 7) (l 0) w)
    (by unfold inTile inLineBand mixedAt MatchesWord; int16410)
  change V.Rel V.omega S _ (fun k B => ∀ w, V.mem w B ↔ inTile V V.omega V.empty (C V) b Y A k w) at r
  obtain ⟨f,m,e⟩ := select r fun _ a => tile_exists h u c v t s o a
  apply s.gather _ _ m
  intro w
  constructor
  · intro d
    obtain ⟨x,y,i,j,g⟩ := (u _).mp (z _ d)
    obtain ⟨_,n,p⟩ := h.cover i
    obtain ⟨_,n',p'⟩ := h.cover j
    obtain ⟨k,k₀,i₁,i₂⟩ := InternalTree.larger n n'
    exact ⟨k,k₀,(e _ k₀ _).mpr ⟨d,x,y,g,p _ i₁,p' _ i₂⟩⟩
  rintro ⟨_,a,q⟩
  exact ((e _ a _).mp q).1

end IU13B2.Dyadic.InternalTree.Loom
