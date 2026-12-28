import RelaySceneTable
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

variable {P Q : act V}

theorem scene.shift (h : scene V P) (ρ : Nat → Nat) :
    scene V (fun π s => P π (s ∘ ρ)) := by
  constructor
  · have p := h.writes.withIndex (push 0 (fun i => ρ i+1))
    exact p
  exact fun π g F m => h.shows π g (F ∘ ρ) (fun i => m _)

theorem scene.allFin {n : Nat} {W : V.obj → (Nat → V.obj) → Fin n → Prop}
    (h : ∀ i, scene V (fun π s => W π s i)) :
    scene V (fun π s => ∀ i, W π s i) := by
  induction n with
  | zero => exact (scene.bot V).neg.congr fun _ _ => ⟨fun _ i => Fin.elim0 i,fun _ => not_false⟩
  | succ n ih =>
    apply ((h 0).both (ih (W := fun π s i => W π s i.succ) (fun _ => h _))).congr
    intro π s
    exact Fin.forall_fin_succ.symm

theorem scene.allList {l : List Formula} {W : V.obj → (Nat → V.obj) → Formula → Prop}
    (u : ∀ θ ∈ l, scene V (fun π s => W π s θ)) :
    scene V (fun π s => ∀ θ ∈ l, W π s θ) := by
  induction l with
  | nil => exact (scene.bot V).neg.congr (fun _ _ => by simp)
  | cons θ l ih =>
    apply ((u _ List.mem_cons_self).both (ih (fun _ m => u _ (List.mem_cons_of_mem _ m)))).congr
    intro π s
    simp

def realBlock (V : ZFCModel.{0}) {n : Nat} (u : Fin n → V.obj) :=
  ∀ i, V.mem (u i) (C V)

theorem realBlock.append {n m : Nat} {u : Fin n → V.obj} {v : Fin m → V.obj}
    (p : realBlock V u) (q : realBlock V v) : realBlock V (Fin.append u v) := by
  intro i
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]; exact p _
  | right j => rw [Fin.append_right]; exact q _

theorem realBlock.blank (V : ZFCModel.{0}) (n : Nat) :
    realBlock V (fun _ : Fin n => V.empty) :=
  fun _ => digit_is_real V.laws.infinity.1.1

theorem blockSplit {n m : Nat} (V : ZFCModel.{0})
    {W : (Fin n → V.obj) → (Fin m → V.obj) → Prop} :
    (∀ t : Fin (n+m) → V.obj, realBlock V t → W (t ∘ Fin.castAdd m) (t ∘ Fin.natAdd n)) ↔
    ∀ u v, realBlock V u → realBlock V v → W u v := by
  constructor
  · intro h u v i j
    have k := h _ (i.append j)
    rwa [show Fin.append u v ∘ Fin.castAdd m = u from funext (Fin.append_left u v),
      show Fin.append u v ∘ Fin.natAdd n = v from funext (Fin.append_right u v)] at k
  exact fun h _ k => h _ _ (fun _ => k _) (fun _ => k _)

end IU13B2.Dyadic.InternalTree.Loom
