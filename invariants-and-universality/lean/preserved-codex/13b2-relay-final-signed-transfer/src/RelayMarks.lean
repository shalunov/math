import RelayValuationCode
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

def markAt (V : ZFCModel.{0}) (A R a f F g p v : V.obj) :=
  V.mem p A ∧ V.mem p R ∧ ∃ x i u y, V.mem x A ∧ V.mem i A ∧
    Bank13B2.Prefix V p a x ∧ V.atPair p a i ∧ V.atPair f x u ∧
      V.mem u F ∧ V.atPair f i y ∧ V.atPair g y v

def slotMarks (V : ZFCModel.{0}) (A R a f F g T N : V.obj) :=
  ∀ p v, V.atPair N p v ↔ V.mem v T ∧ markAt V A R a f F g p v

theorem marks_fo (A R a f F g T N : Nat) :
    Uniform (fun V s => slotMarks V (s A) (s R) (s a) (s f) (s F) (s g) (s T) (s N)) := by
  unfold slotMarks markAt Bank13B2.Prefix
  packetFO

theorem marks_exist (V : ZFCModel.{0}) (A R a f F g T : V.obj) :
    ∃ N, slotMarks V A R a f F g T N := by
  obtain ⟨N,n⟩ := V.relate A T (push A (push R (push a (push f (push F (V.env g))))))
    (fun s => markAt V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold markAt Bank13B2.Prefix; int16410)
  refine ⟨N,fun p v => ?_⟩
  constructor
  · intro i
    obtain ⟨_,_,m,k,h⟩ := n.1 _ i
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
    exact ⟨k,(n.2 _ _ m k).mp i⟩
  exact fun i => (n.2 _ _ i.2.1 i.1).mpr i.2

theorem mark_image (c : Collapse V H A U f forms)
    (m : Visible e G₀ (ownFilter V A f G))
    {Y g : E.obj} (d : Read.Evaluation E (e.j U) G₀ Y g)
    {T N : E.obj} (n : slotMarks E (e.j A) (e.j R) (e.j a) (e.j f) G₀ g T N)
    {F : Set E.obj} (t : ∀ y ∈ F, E.mem y T) (y : E.obj) :
    y ∈ projectedHit E N F ↔ ∃ p, activePoint V A R a G E (localValue e G₀ f) F p ∧ e.j p = y := by
  have val (i) (b : V.mem i A) : E.atPair g (e.j (V.app f i)) (localValue e G₀ f i) := by
    have h := (collapse_cover c e).mpr ⟨_,b,rfl⟩
    have z : E.app g (collapsed e f i) = localValue e G₀ f i :=
      (interprets _ _ _).choose_spec _ _ _ d h
    exact z ▸ (d.map.2 _ h).2
  have u := lift_map e c.maps.1
  have edge (x) (h : V.mem x A) := (e.graph _ _ _).mpr (c.maps.1.2 _ h).2
  constructor
  · rintro ⟨v,j,k⟩
    obtain ⟨_,p,r,x,i,_,_,m₀,m₁,b,l,k₀,h,k₁,h'⟩ := (n _ _).mp k
    obtain ⟨p',a₀,rfl⟩ := (e.members _ _).mp p
    obtain ⟨x',x₀,rfl⟩ := (e.members _ _).mp m₀
    obtain ⟨i',i₀,rfl⟩ := (e.members _ _).mp m₁
    obtain rfl := (map_at u (edge _ x₀)).symm.trans (map_at u k₀)
    obtain rfl := (map_at u (edge _ i₀)).symm.trans (map_at u k₁)
    obtain rfl := (map_at d.map (val _ i₀)).symm.trans (map_at d.map h')
    exact ⟨_,⟨a₀,(e.mem _ _).mp r,_,_,x₀,i₀,(active_prefix_image e).mp b,
      (e.graph _ _ _).mp l,(own_iff c x₀).mp ((visible_read e m _).mp h),j⟩,rfl⟩
  rintro ⟨_,⟨p₀,p₁,_,_,x₀,i₀,b,l,k₀,h⟩,rfl⟩
  exact ⟨_,h,(n _ _).mpr ⟨t _ h,(e.mem _ _).mpr p₀,(e.mem _ _).mpr p₁,
    _,_,_,_,(e.mem _ _).mpr x₀,(e.mem _ _).mpr i₀,(active_prefix_image e).mpr b,
    (e.graph _ _ _).mpr l,edge _ x₀,(visible_read e m _).mpr ((own_iff c x₀).mpr k₀),
    edge _ i₀,val _ i₀⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
