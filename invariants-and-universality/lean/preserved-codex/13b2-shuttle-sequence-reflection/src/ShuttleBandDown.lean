import ShuttleBandDecode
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

variable {K₀ J₀ : V.obj} {t' Y' : E.obj}
variable (b' : NetworkPins V U A f i Z X R K₀ J₀)

theorem Band.down (a : Band V U A f i) (m : V.Map f D Y)
    (e : Inclusion V E) (h : E.mem t' (C E))
    (s : ∀ x, V.mem x U → (V.mem x Z ↔ testPoint E (e.j (V.app f x)) t')) :
    ∃ t, V.mem t (C V) ∧ ∀ x, V.mem x U → (V.mem x Z ↔ testPoint V (V.app f x) t) := by
  obtain ⟨_,_,_,_,o⟩ := a.network Z
  obtain ⟨F,v⟩ := o.assign m e h s
  exact o.decode m v

theorem Band.up (a : Band V U A f i) (m : V.Map f D Y)
    (e : Inclusion V E) : Band E (e.j U) (e.j A) (e.j f) (e.j i) := by
  have y := lift_bound e a.inputs
  have z := lift_bound e a.size
  rw [e.natural] at y z
  refine ⟨y,z,(e.mem _ _).mpr a.root,?_⟩
  intro x u
  obtain ⟨x,l,rfl⟩ := (e.members _ _).mp u
  obtain ⟨L,K,R,g,w,r⟩ := a.row _ l
  have b : E.atPair (e.j f) (e.j x) (description E (e.j A) (e.j L) (e.j K) (e.j i)) := by
    simpa only [description,e.ordered] using (e.graph _ _ _).mpr ((r _).mpr rfl)
  refine ⟨_,_,_,_,w.up e,fun u => ⟨fun k => ?_,fun k => k.symm ▸ b⟩⟩
  exact (map_at (lift_map e m) k).symm.trans (map_at (lift_map e m) b)

end IU13B2.Dyadic.InternalTree.Loom
