import RelayInternalGridRead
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

theorem window_map {ι κ : Type} (j : ι → κ) (s : Fin 24 → ι) :
    readWindow (j ∘ s) = j ∘ readWindow s := by
  funext i
  simp only [Function.comp_apply, readWindow]
  split <;> rfl

theorem compose_pair {ι κ : Type} (j : ι → κ) (s : Nat → ι) (x y : ι) :
    j ∘ push x (push y s) = push (j x) (push (j y) (j ∘ s)) := by
  funext i
  rcases i with _|(_|_) <;> rfl

theorem slot_indices (u : V.mem P V.omega) (v : V.mem L V.omega)
    (w : ∀ i, V.mem (r₀ i) V.omega) :
    ∀ i, V.mem (push P (push L r₀) i) V.omega := by
  rintro (_|(_|j))
  · exact u
  · exact v
  exact w j

theorem numericProbe.read (a : numericProbe V l π z x y β) (g : Grid V π)
    (m : V.mem z (C V)) (v : V.mem x (C V)) (w : V.mem y (C V)) :
    sectionProbe V l π z x y β := by
  obtain ⟨r,D,P,L,B,c,H,i,s,t,b⟩ := a
  obtain ⟨U,Y,d,e,k,h⟩ := t.diagram.read
  have q := (V.laws.power_spec _ _).mp t.diagram.column.1
  have j (a) := q _ (t.enters a)
  have o := q _ t.omega
  have f := (e.omega_iff t.chart o).mp t.natural
  have l₀ (a) := (k.2 _).mp (t.enters a)
  have i₀ := window_valid (s := s) (J := fun x => V.mem x V.omega) j
  refine ⟨U,Y,_,_,_,V.app d ∘ s,size_of_range e.list e.onto,⟨h,?_,?_,?_,?_,?_,?_,?_⟩,
    (e.grid_read t.chart g (j 4)).mp b⟩
  · rw [←f]
    exact ((k.2 _).mp t.omega).2
  · exact window_valid (s := V.app d ∘ s) (J := fun x => V.mem x U) (fun a => (l₀ a).2)
  · exact (e.real_iff t.chart m (j 5)).mp t.zed
  · exact (e.real_iff t.chart v (j 6)).mp t.input
  · exact (e.real_iff t.chart w (j 7)).mp t.output
  · intro φ n
    have z₀ := (e.sat k φ _ (slot_indices (q _ t.diagram.carrier) (q _ t.diagram.order) i₀)).mp
      (t.axioms _ n)
    rw [compose_pair] at z₀
    rw [window_map]
    exact z₀
  have t₀ := (e.sat e.all _ _ (slot_indices t.diagram.filter o i₀)).mp t.accepts
  rw [compose_pair,f] at t₀
  rw [window_map]
  exact t₀

end IU13B2.Dyadic.InternalTree.Loom
