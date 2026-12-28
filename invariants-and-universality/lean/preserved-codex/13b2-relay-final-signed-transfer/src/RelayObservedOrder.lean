import RelayLocalTwin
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

def OpenValues (e : Inclusion V E) (B : E.obj) (z : V.obj) (M : Presentation O)
    (g : Generic O G) (W : Stock (extension M g)) :=
  ∃ j : Inclusion (extension M g) E,
    (∀ x y, readsBefore E B (e.j z) (e.j x) y ↔ j.j (g.name x) = y) ∧
    Generic (tripleOrder W) {x | observedAt E B (e.j z) (j.j x)}

theorem open_stage (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G)
    (W : Stock (s.world g)) (tab : DyadicTables T D₀ a s.site (s.before g) W)
    (k : Visible e G₀ G) : OpenValues e G₀ a s.site (s.before g) W := by
  obtain ⟨j,_,t,d⟩ := observed_stage s g W tab k
  refine ⟨j,t,?_⟩
  have eq : {x | observedAt E G₀ (e.j a) (j.j x)} = s.active g W := by
    ext x
    refine (d _).trans ?_
    exact ⟨fun ⟨_,i,y⟩ => j.inj _ _ y ▸ i,fun i => ⟨_,i,rfl⟩⟩
  rw [eq]
  exact s.active_generic g W tab

theorem OpenValues.congr {g : Generic O G} {W : Stock (extension M g)} {B A : E.obj} (h : OpenValues e B z M (G := G) g W)
    (l : agreesTo E B A (e.j z)) (o : ∀ y, observedAt E B (e.j z) y ↔ observedAt E A (e.j z) y) :
    OpenValues e A z M g W := by
  obtain ⟨j,t,g⟩ := h
  refine ⟨j,fun _ _ => l.read.symm.trans (t _ _),?_⟩
  have eq : {x | observedAt E B (e.j z) (j.j x)} = {x | observedAt E A (e.j z) (j.j x)} :=
    Set.ext fun x => o (j.j x)
  rw [←eq]
  exact g

end IU13B2.Dyadic.InternalTree.Loom
