import RelayUniformWrite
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

open IU11121.Hull

theorem digitDecision.read {u : Fin 24 → V.obj} (b : Diagram V π Y d r)
    (g₀ : Grid V π) (k : inColumn V d Y U D) (ω : V.mem V.omega U)
    (p : V.mem P D) (l' : V.mem L D) (y : V.mem q D) (o : V.mem i D)
    (m : ∀ j, V.mem (u j) D) (w : digitDecision V π r D P L q i u φ) :
    everyReading V U (V.app d P) (V.app d L) (V.app d q) (V.app d i) (V.app d ∘ u) φ := by
  intro X B n h j
  obtain ⟨g,s,t⟩ := make_diagram g₀ h.extension n (h.sub _ ω)
  obtain ⟨T,P',L',β,c,f,z,d₀,d₁,d₂⟩ := h.write g₀ t
  obtain ⟨a,e,e'⟩ := b.link t g₀ k z
  have k₀ : nextDiagram V π r D s T P' L' β c a :=
    ⟨f.real,f.congruent,f.column,f.carrier,f.order,f.filter,f.laws,f.generic,f.values,
      e,t.table_drop h.ground z f.filter⟩
  have link (v) (i : V.mem v D) :
      ∃ y, linkedIndices V π D T a v y ∧ V.app d v = V.app g y := by
    obtain ⟨y,x,b⟩ := e.forward _ i
    exact ⟨_,⟨i,x,b⟩,(e' _ _ i x).mp b⟩
  obtain ⟨q',r₀,eq⟩ := link _ y
  obtain ⟨i',t₀,ei⟩ := link _ o
  choose v r₁ u₁ using fun j => link _ (m j)
  have a₀ := (V.laws.power_spec _ _).mp f.column.1
  have b₀ : Bit V π s q' β := (t.bit _ _ (a₀ _ r₀.2.1) f.filter).mpr (by rw [←eq,d₂]; exact j)
  have k₁ := w _ _ _ _ _ _ _ _ _ v k₀
    ⟨p,f.carrier,(e' _ _ p f.carrier).mpr d₀.symm⟩
    ⟨l',f.order,(e' _ _ l' f.order).mpr d₁.symm⟩ r₀ t₀ r₁ b₀
  have a₁ : V.app d ∘ u = V.app g ∘ v := funext u₁
  rw [ei,a₁,←d₂]
  exact (t.accept f.filter (a₀ _ t₀.2.1) (fun j => a₀ _ (r₁ j).2.1)).mp k₁

end IU13B2.Dyadic.InternalTree.Loom
