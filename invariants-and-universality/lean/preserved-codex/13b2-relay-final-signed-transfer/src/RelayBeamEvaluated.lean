import RelayBeamEquations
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

theorem readSheets.make (a : Read.Evaluation E (e.j H) G₀ T₂ L₂)
    (c : sheetPool V i C₀ H)
    (h : fulfilled V H C₀ R i I E Y₂ (localRead e G₀))
    (b : beacon V H A C₀ R Z i k I E Y₂ e (localRead e G₀)) :
    readSheets E Y₂ E.omega E.empty (e.j i) (e.j C₀) (e.j R) (e.j H) T₂ L₂ := by
  have lift (N D) (v : Rise.Sheet V i C₀ C₀ D N) :
      drawnSheet E (e.j H) (e.j i) (e.j C₀) (e.j D) (e.j N) := by
    apply (drawn_image e).mpr
    intro x _ y _
    rw [v]
    exact ⟨fun ⟨p,t⟩ => ⟨_,c.1 _ c.2.1 _ t.1,t⟩,fun ⟨_,_,t⟩ => ⟨_,t⟩⟩
  constructor
  · intro D m d
    obtain ⟨D',v,rfl⟩ := (e.members _ _).mp m
    obtain ⟨N,n,l,t⟩ := h.2.2 _ v (raisedDense e d)
    have x := readAtEntry a n
    exact ⟨_,(e.mem _ _).mpr n,lift _ _ l,_,x.1,x.2,t⟩
  obtain ⟨N,n,l,t⟩ := b.1
  have x := readAtEntry a n
  exact ⟨_,(e.mem _ _).mpr n,lift _ _ l,_,x.1,x.2,t⟩

theorem readBench.make (a : HighEnough E Y₂) (m : E.mem (e.j H) Y₂)
    (v : Visible e G₀ I) (c : sheetPool V i C₀ H)
    (h : fulfilled V H C₀ R i I E Y₂ (localRead e G₀))
    (b : beacon V H A C₀ R Z i k I E Y₂ e (localRead e G₀)) :
    readBench E Y₂ E.omega E.empty (e.j i) (e.j A) (e.j C₀) (e.j R) (e.j Z) (e.j k)
      G₀ (e.j H) := by
  have t := image_transitive e c.1
  obtain ⟨_,u,_,j,g⟩ := evaluation_in_hull a.algebra a.subsets a.images m t G₀
  exact ⟨_,u,_,j,(readRule_iff t).mpr g,readPoints.make g v h b,readSheets.make g c h b⟩

end IU13B2.Dyadic.InternalTree.Loom
