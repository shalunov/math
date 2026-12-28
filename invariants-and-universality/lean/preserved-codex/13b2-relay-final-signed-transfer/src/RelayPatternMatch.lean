import RelayPatternBuild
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

def matchesPanel (V : ZFCModel.{0}) (l : List Formula) (π : V.obj)
    (a : Plate V) (r D P L : V.obj) (s : Fin 24 → V.obj) :=
  ∃ T f, downwardClosed V π r T ∧ V.sub T D ∧ columnLink V π a.r a.D r T f ∧
    ∀ u v : Fin 5 → V.obj, (∀ i, linkedIndices V π a.D T f (u i) (v i)) →
      ∀ θ ∈ l,
        diagramSat V π r D (entryLine v P L (readWindow s)) θ ↔
          diagramSat V π a.r V.omega (entryLine u a.p a.l (readWindow a.s)) θ

theorem Diagram.panel_line {s : Fin 24 → V.obj} {u : Fin 5 → V.obj} (b : Diagram V π Y d r)
    (m : V.mem P V.omega) (n : V.mem L V.omega) (o : ∀ j, V.mem (s j) V.omega)
    (y : ∀ j, V.mem (u j) V.omega) (k : inColumn V d Y U D) (φ : Formula) :
    diagramSat V π r D (entryLine u P L (readWindow s)) φ ↔
      Sat V U (entryLine (V.app d ∘ u) (V.app d P) (V.app d L)
        (readWindow (V.app d ∘ s))) φ := by
  rw [b.sat k _ _ (entryLine.valid (J := fun x => V.mem x V.omega) y m n
    (window_valid (J := fun x => V.mem x V.omega) o)),entryLine.map,window_map]

theorem signedPanel.write {a : Plate V} {s : Fin 24 → V.obj}
    (c : signedPanel V l π S P L r₀ a)
    (g : Grid V π) (t : V.isTrans S) (b : Diagram V π Y d r) (k : inColumn V d Y U D)
    (m : V.mem Q V.omega) (n : V.mem R V.omega) (o : ∀ j, V.mem (s j) V.omega)
    (w : V.sub S U) (z : agreesOn V l S U P L (V.app d Q) (V.app d R)
      r₀ (readWindow (V.app d ∘ s))) : matchesPanel V l π a r D Q R s := by
  obtain ⟨_,_,p,q,i,X,y,e,j,v⟩ := c
  obtain ⟨T,_,h⟩ := b.column (fun _ x => k.1 _ (w _ x))
  obtain ⟨f,h₀,l₀⟩ := e.link b g j h
  refine ⟨T,f,b.down t h,?_,h₀,?_⟩
  · intro x u
    obtain ⟨a',u'⟩ := (h.2 _).mp u
    exact (k.2 _).mpr ⟨a',w _ u'⟩
  intro u u' a' θ l'
  have eq : V.app y ∘ u = V.app d ∘ u' :=
    funext fun z => (l₀ _ _ (a' z).1 (a' z).2.1).mp (a' z).2.2
  have x (z) := (j.2 _).mp (a' z).1
  have x' (z) := (h.2 _).mp (a' z).2.1
  rw [b.panel_line m n o (fun z => (x' z).1) k,e.panel_line p q i (fun z => (x z).1) e.all,
    eq]
  exact (z _ (fun z => (x' z).2) _ l').trans (v _ (fun z => (x' z).2) _ l').symm

end IU13B2.Dyadic.InternalTree.Loom
