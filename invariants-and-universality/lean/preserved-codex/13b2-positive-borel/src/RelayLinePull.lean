import RelayLineRetract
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

def lineContinuous (V : ZFCModel.{0}) (Y b f : V.obj) :=
  V.Map f Y Y ∧ ∀ U, lineOpen V Y b U →
    localOpen V (fun x => V.mem (V.app b x) Y ∧ V.mem (V.app f (V.app b x)) U)

def lineEvent (V : ZFCModel.{0}) (Y b : V.obj) (P : V.obj → Prop) :=
  ∃ U, borelOn V Y (lineOpen V Y b) U ∧ ∀ x, V.mem x Y → (V.mem x U ↔ P x)

def lineTests (V : ZFCModel.{0}) (Y b A : V.obj) :=
  ∀ f, lineContinuous V Y b f → lineEvent V Y b (fun x => V.atPair A x (V.app f x))

def lineVertical (V : ZFCModel.{0}) (Y b A : V.obj) :=
  ∀ x, V.mem x Y → lineEvent V Y b (V.atPair A x)

def lineBT (V : ZFCModel.{0}) :=
  ∀ X b Y H, lineModel V X b Y → V.Product Y Y H → ∀ A, V.sub A H →
    lineVertical V Y b A → lineTests V Y b A → borelOn V H (linePlaneOpen V H b) A

theorem localWords.pull {P : V.obj → Prop} (d : localWords V f) (m : V.Map f (C V) (C V))
    (p : localOpen V P) : localOpen V (fun x => P (V.app f x)) := by
  intro x a t
  obtain ⟨k,n,z⟩ := p _ (m.2 _ a).1 t
  obtain ⟨_,i,q⟩ := d _ a _ n
  exact ⟨_,i,fun _ c w => z _ (m.2 _ c).1 (q _ c w)⟩

theorem pullSubset (V : ZFCModel.{0}) (X f A : V.obj) :
    ∃ B, Pulls V X f A B :=
  V.cut X (push f (V.env A)) (fun r => ∃ y, V.atPair (r 1) (r 0) y ∧ V.mem y (r 2)) (by int16410)

theorem localOpen.pull {P : V.obj → Prop} (r : localOpen V P)
    (e : ∀ x, V.mem x B ↔ V.mem x (C V) ∧ P x) : COpen V B := by
  refine ⟨fun _ i => ((e _).mp i).1,?_⟩
  intro x a
  obtain ⟨i,j⟩ := (e _).mp a
  obtain ⟨_,m,d⟩ := r _ i j
  exact ⟨_,m,fun _ n s => (e _).mpr ⟨n,d _ n s⟩⟩

theorem lineOpen.event (h : lineModel V X b Y) (t : lineOpen V Y b A) :
    Event V (fun x => V.mem (V.app b x) A) := by
  obtain ⟨_,i⟩ := pullSubset V (C V) b A
  have q := (pulls_iff h.1.map).mp i
  exact (open_event (t.2.pull q)).agree fun _ a => (q _).trans (and_iff_right a)

theorem bandClamp.pull (h : lineModel V X b Y) (d : bandClamp V Y b U f)
    {P : V.obj → Prop} (q : lineEvent V Y b P) :
    Event V (fun x => P (V.app b (V.app f x))) := by
  obtain ⟨g,z,e⟩ := joinMaps d.map h.1.map
  have a : V.Map g (C V) Y := ⟨z.1,fun _ m => ⟨by rw [e _ m]; exact d.into _ m,(z.2 _ m).2⟩⟩
  obtain ⟨A,r,w⟩ := q
  obtain ⟨B,t⟩ := pullSubset V (C V) g A
  refine ⟨B,r.pull a ?_ t,?_⟩
  · intro D Q m
    refine ⟨m.1,fun y => (d.localBits.pull d.map m.2).pull ?_⟩
    intro x
    rw [(pulls_iff a).mp y]
    exact and_congr_right fun n => by rw [e _ n]
  intro x i
  rw [(pulls_iff a).mp t,and_iff_right i,e _ i,w _ (d.into _ i)]

end IU13B2.Dyadic.InternalTree.Loom
