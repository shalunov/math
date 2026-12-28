import RelayBeamRule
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

variable {Y₂ π₂ T₂ L₂ X₂ P₂ Q₂ : E.obj} {W₂ : Stock E} {H₂ : Set E.obj}

theorem readAtEntry (a : Read.Evaluation E (e.j H) G₀ T₂ L₂)
    (t : V.mem v H) :
    E.mem (localRead e G₀ v) T₂ ∧ E.atPair L₂ (e.j v) (localRead e G₀ v) := by
  have x := (e.mem _ _).mpr t
  have b := a.map.2 _ x
  rw [show E.app L₂ (e.j v) = interpret E G₀ (e.j v) from
    (interprets _ _ _).choose_spec _ _ _ a x] at b
  exact b

theorem readPoints.make (a : Read.Evaluation E (e.j H) G₀ T₂ L₂)
    (v : Visible e G₀ I)
    (h : fulfilled V H C₀ R i I E Y₂ (localRead e G₀))
    (b : beacon V H A C₀ R Z i k I E Y₂ e (localRead e G₀)) :
    readPoints E Y₂ E.omega E.empty (e.j i) (e.j A) (e.j C₀) (e.j R) (e.j Z) (e.j k)
      G₀ (e.j H) T₂ L₂ := by
  intro p u x j y _ g z
  obtain ⟨p',_,rfl⟩ := (e.members _ _).mp u
  obtain ⟨x',r,rfl⟩ := (e.members _ _).mp j
  have w := (fiber_image v).mp z
  obtain rfl := (map_at a.map g).symm.trans (map_at a.map (readAtEntry a r).2)
  refine ⟨h.1 _ _ w,?_,?_⟩
  · intro n l
    obtain ⟨n',n₀,rfl⟩ := (digit e _).mp l
    exact (b.2 _ _ w _ n₀).trans (shine_image v).symm
  intro q t x m y _ l f c
  obtain ⟨q',_,rfl⟩ := (e.members _ _).mp t
  obtain ⟨x'',r',rfl⟩ := (e.members _ _).mp m
  obtain rfl := (map_at a.map l).symm.trans (map_at a.map (readAtEntry a r').2)
  exact (common_image e).mpr (h.2.1 _ _ _ _ w ((fiber_image v).mp f) c)

end IU13B2.Dyadic.InternalTree.Loom
