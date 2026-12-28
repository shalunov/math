import RelayPressValidation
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

open IU13B1.Reflection

theorem record_fin {n : Nat} {W : (Nat → V.obj) → Fin n → Prop}
    (h : ∀ i, Recordable V (fun s => W s i)) :
    Recordable V (fun s => ∀ i, W s i) := by
  induction n with
  | zero =>
    apply (Recordable.bot V).neg.congr
    intro s
    simp
  | succ n ih =>
    apply ((h 0).both (ih (W := fun s i => W s i.succ) (fun i => h i.succ))).congr
    intro s
    exact Fin.forall_fin_succ.symm

theorem record_list {W : (Nat → V.obj) → Formula → Prop}
    (l : List Formula) (h : ∀ i, Recordable V (fun s => W s i)) :
    Recordable V (fun s => ∀ i ∈ l, W s i) := by
  induction l with
  | nil =>
    apply (Recordable.bot V).neg.congr
    intro s
    simp
  | cons x l ih =>
    apply ((h x).both ih).congr
    intro s
    simp

theorem slot_rule (s : Nat → V.obj) (P L : Nat) (κ : Fin 24 → Nat) :
    s ∘ push P (push L (readWindow κ)) =
    push (s P) (push (s L) (readWindow (s ∘ κ))) := by
  funext i
  rcases i with _|(_|i)
  · rfl
  · rfl
  change s (readWindow κ i) = readWindow (s ∘ κ) i
  unfold readWindow
  split <;> rfl

theorem record_window (V : ZFCModel.{0}) (l : List Formula) (β : Prop)
    (π z x y r D P L B c H i : Nat) (κ : Fin 24 → Nat) :
    Recordable V (fun s => realProbe V l (s π) (s z) (s x) (s y) β
      (s r) (s D) (s P) (s L) (s B) (s c) (s H) (s i) (s ∘ κ)) := by
  have n : Recordable V (fun s => namesSubset V (s π) (s r) (s H) (s i) V.omega) := by
    unfold namesSubset
    repeat first | apply Recordable.nat | apply Recordable.bit | apply Recordable.every | apply Recordable.some | apply Recordable.imp | apply Recordable.iff | apply Recordable.both
  have a := record_fin (W := fun s j => V.mem (s (κ j)) (s D)) (fun j => Recordable.atom V (κ j) D)
  have b := record_list l (W := fun s q => diagramSat V (s π) (s r) (s D)
    (s ∘ push P (push L (readWindow κ))) q) (fun q => record_column V q π r D _)
  have d := record_digits V (probe_formula β).choose π r (push B (push i (readWindow κ)))
  apply ((Recordable.forcingDiagram V π r D P L B c).both
    ((Recordable.allNumbers V π r H).both ((Recordable.atom V i D).both
      (n.both (a.both ((Recordable.namesSubset V π r H (κ 5) z).both
        ((Recordable.namesSubset V π r H (κ 6) x).both
          ((Recordable.namesSubset V π r H (κ 7) y).both (b.both d))))))))).congr
  intro s
  rw [slot_rule,slot_rule]
  constructor
  · rintro ⟨a,b,c,d,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,f,g,h,i,j,k⟩
  intro m
  exact ⟨m.diagram,m.chart,m.omega,m.natural,m.enters,m.zed,m.input,m.output,m.axioms,m.accepts⟩

end IU13B2.Dyadic.InternalTree.Loom
