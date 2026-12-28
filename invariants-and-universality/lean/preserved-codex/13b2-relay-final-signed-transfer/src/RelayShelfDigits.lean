import RelayShelfOrder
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

def shelfDigits (V : ZFCModel.{0}) (π r D i : V.obj) (l : List Formula) :=
  (∀ θ ∈ labelLaws, diagramSat V π r D (V.env i) θ) ∧
    ∀ P L q, V.mem P D → V.mem L D → V.mem q D →
      diagramSat V π r D (push P (V.env L)) ciExactGraph.choose →
      ∀ θ ∈ l, digitDecision V π r D P L q i (fun _ => i) θ

theorem Diagram.exact_graph (h : Diagram V π Y d r) (s : inColumn V d Y U D)
    (t : V.isTrans U) (i : V.mem p D) (j : V.mem q D) :
    diagramSat V π r D (push p (V.env q)) ciExactGraph.choose ↔
      exactGraph V (V.app d p) (V.app d q) := by
  have m : ∀ n, V.mem (push p (V.env q) n) D := in_push _ (fun _ => j) i
  exact (h.sat s _ _ (fun n => ((s.2 _).mp (m n)).1)).trans
    (ciExactGraph.choose_spec V U t _ (fun n => ((s.2 _).mp (m n)).2))

theorem Diagram.zero_labels (h : Diagram V π Y d r) (s : inColumn V d Y U D)
    (m : V.mem i D) (w : V.app d i = V.omega) (θ : Formula) :
    diagramSat V π r D (V.env i) θ ↔ Sat V U (V.env V.omega) θ := by
  rw [h.sat s θ (V.env i) (fun _ => ((s.2 _).mp m).1)]
  change Sat V U (V.env (V.app d i)) θ ↔ _
  rw [w]

theorem Diagram.locate (h : Diagram V π Y d r) (s : inColumn V d Y U D)
    (m : V.mem x U) : ∃ i, V.mem i D ∧ V.app d i = x := by
  obtain ⟨i,u,rfl⟩ := h.onto _ (s.1 _ m)
  exact ⟨i,(s.2 _).mpr ⟨u,m⟩,rfl⟩

theorem window_constant {ι : Type} (x : ι) (n : Nat) :
    readWindow (fun _ => x) n = x := by
  unfold readWindow
  split <;> rfl

theorem shelfDigits.ready (h : Diagram V π Y d r) (s : inColumn V d Y U D)
    (t : V.isTrans U) (k : Count V U) (g : Grid V π) (n : V.mem i D) (w : V.app d i = V.omega)
    (m : shelfDigits V π r D i l) : readyFor V U l := by
  have ω := ((s.2 _).mp n).2
  rw [w] at ω
  intro P L p q o
  refine ⟨k,t,ω,p,q,o.1,fun θ j => (h.zero_labels s n w θ).mp (m.1 _ j),?_⟩
  intro X B b θ j
  obtain ⟨p',p₀,rfl⟩ := h.locate s p
  obtain ⟨q',q₀,rfl⟩ := h.locate s q
  obtain ⟨u,a⟩ := b.generic.inhabited
  obtain ⟨u',c,rfl⟩ := h.locate s (b.generic.inside _ a).1
  have y := m.2 _ _ _ p₀ q₀ c ((h.exact_graph s t p₀ q₀).mpr o) θ j
  obtain ⟨_,z⟩ := b.record
  have size := (z.recover t p q o.1 b.generic).2
  have sat := y.read h g s ω p₀ q₀ c n (fun _ => n) _ _ (ZFCModel.trans size k) b a
  have d₀ : readWindow (V.app d ∘ fun _ => i) = V.env V.omega :=
    funext fun v => (window_constant (V.app d i) v).trans w
  rwa [w,d₀] at sat

end IU13B2.Dyadic.InternalTree.Loom
