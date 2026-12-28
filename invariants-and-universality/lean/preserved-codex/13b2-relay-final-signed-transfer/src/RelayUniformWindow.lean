import RelayUniformRead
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

theorem pairedWindow {s : Fin 24 → V.obj}
    (h : forcingDiagram V π r D P L B c) (b : Diagram V π Y d r)
    (k : inColumn V d Y U D) (h₀ : forcingPair V U Y (V.app d P) (V.app d L) (V.app d B))
    (g : Grid V π) (a : allNumbers V π r H)
    (o : V.mem i D) (w : V.app d i = V.omega) (p : ∀ j, V.mem (s j) D)
    (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    realProbe V l π z x y β r D P L B c H i s ∧ gridMatch V π r H (s 4) ↔
    finiteProbe V l z x y β U Y (V.app d P) (V.app d L) (V.app d B)
      (readWindow (V.app d ∘ s)) ∧ (V.app d ∘ s) 4 = π := by
  have n := (V.laws.power_spec _ _).mp h.column.1
  have j (a) := n _ (p a)
  have t := window_valid (s := s) (J := fun x => V.mem x V.omega) j
  have e (φ) : diagramSat V π r D (requestSlots V P L (readWindow s)) φ ↔
      Sat V U (requestSlots V (V.app d P) (V.app d L) (readWindow (V.app d ∘ s))) φ := by
    unfold requestSlots
    rw [b.sat k φ _ (slot_indices (n _ h.carrier) (n _ h.order) t),compose_pair,window_map]
  have l' := b.accept (φ := (probe_formula β).choose) h.filter (n _ o) j
  rw [w] at l'
  rw [b.grid_read a g (j 4)]
  apply and_congr_left
  intro _
  constructor
  · intro e₀
    refine ⟨h₀,?_,?_,(b.real_iff a m (j 5)).mp e₀.zed,
      (b.real_iff a v (j 6)).mp e₀.input,(b.real_iff a u (j 7)).mp e₀.output,
      fun q d' => (e q).mp (e₀.axioms _ d'),l'.mp e₀.accepts⟩
    · rw [←w]; exact ((k.2 _).mp o).2
    exact window_valid (s := V.app d ∘ s) (J := fun x => V.mem x U)
      (fun j => ((k.2 _).mp (p j)).2)
  intro e₀
  exact ⟨h,a,o,(b.omega_iff a (n _ o)).mpr w,p,(b.real_iff a m (j 5)).mpr e₀.zed,
    (b.real_iff a v (j 6)).mpr e₀.input,(b.real_iff a u (j 7)).mpr e₀.output,
    fun q d' => (e q).mpr (e₀.axioms _ d'),l'.mpr e₀.accepts⟩

end IU13B2.Dyadic.InternalTree.Loom
