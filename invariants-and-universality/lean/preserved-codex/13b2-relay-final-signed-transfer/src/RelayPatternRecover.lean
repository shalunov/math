import RelayPatternMatch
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

theorem signedPanel.read {a : Plate V} {s : Fin 24 → V.obj}
    (c : signedPanel V l π S P L r₀ a)
    (t : V.isTrans S) (b : Diagram V π Y d r) (k : inColumn V d Y U D)
    (m : V.mem Q V.omega) (n : V.mem R V.omega) (o : ∀ j, V.mem (s j) V.omega)
    (z : matchesPanel V l π a r D Q R s) :
    V.sub S U ∧ agreesOn V l S U P L (V.app d Q) (V.app d R) r₀ (readWindow (V.app d ∘ s)) := by
  obtain ⟨_,_,p,q,i,X,y,e,j,v⟩ := c
  obtain ⟨T,f,g,a',h,w⟩ := z
  obtain ⟨Z,_,_,d'⟩ := b.subdomain g
  have r' := e.down t j
  obtain rfl := h.ground e b r' g j d'
  refine ⟨?_,?_⟩
  · intro x u
    obtain ⟨i,m,rfl⟩ := b.onto _ (d'.1 _ u)
    exact ((k.2 _).mp (a' _ ((d'.2 _).mpr ⟨m,u⟩))).2
  intro u l₀ θ l'
  choose a₀ a₁ a₂ using fun j₀ => e.onto _ (j.1 _ (l₀ j₀))
  have a₃ (n) := (j.2 _).mpr ⟨a₁ n,by rw [a₂]; exact l₀ n⟩
  choose b₀ b₁ b₂ using fun j₀ => h.forward _ (a₃ j₀)
  have eq : V.app y ∘ a₀ = u := funext a₂
  have eq' : V.app d ∘ b₀ = u := funext fun n =>
    (h.agree e b r' g (a₃ n) (b₁ n) (b₂ n)).symm.trans (a₂ n)
  have x := w a₀ b₀ (fun j₀ => ⟨a₃ _,b₁ _,b₂ j₀⟩) _ l'
  rw [b.panel_line m n o (fun j₀ => ((d'.2 _).mp (b₁ j₀)).1) k,
    e.panel_line p q i a₁ e.all,eq,eq'] at x
  exact x.trans (v u l₀ _ l')

end IU13B2.Dyadic.InternalTree.Loom
