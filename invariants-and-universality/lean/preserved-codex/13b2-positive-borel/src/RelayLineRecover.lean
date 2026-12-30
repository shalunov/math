import RelayLineGraph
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

theorem linePlot.recover {P : V.obj → Prop} (h : lineModel V X b Y) (u : V.Product Y Y H)
    (p : linePlot V Y b H f g w) (s : sigmaOn V H S) (o : ∀ A, linePlaneOpen V H b A → V.mem A S)
    (e : Event V P) (d : Event V (fun x => P x ∧ V.mem (V.app w x) A)) :
    ∃ D, V.mem D S ∧ ∀ x, V.mem x (C V) → P x → (V.mem (V.app w x) D ↔ V.mem (V.app w x) A) := by
  have t : basedSigma V H S := ⟨s,o _ ⟨fun _ z => (V.laws.empty_spec _ z).elim,
    fun _ _ _ _ z => (V.laws.empty_spec _ z).elim⟩⟩
  have d' : Event V (fun x => P x ∧ ¬ V.mem (V.app w x) A) := by
    apply (e.both d.neg).agree
    intro x _
    exact and_congr_right fun a => not_congr (and_iff_right a)
  obtain ⟨B,b,r⟩ := d
  obtain ⟨B',b',r'⟩ := d'
  obtain ⟨D,j,l,m⟩ := image_separation_on t p.map (p.split h u o) b b' (by
    intro x y i k q
    exact ((r' _ (b'.1 _ k)).mp k).2 (q ▸ ((r _ (b.1 _ i)).mp i).2))
  refine ⟨D,j,?_⟩
  intro x i a
  exact ⟨fun v => Classical.byContradiction fun n => m _ ((r' _ i).mpr ⟨a,n⟩) v,
    fun v => l _ ((r _ i).mpr ⟨a,v⟩)⟩

theorem clamped_plot (h : lineModel V X b Y) (u : V.Product Y Y H)
    (d : bandClamp V Y b U r) (m : ContinuousBits V f) (n : ContinuousBits V g) :
    ∃ f' g' w, linePlot V Y b H f' g' w ∧ ∀ x, V.mem x (C V) →
      V.mem (V.app b (V.app f x)) U → V.mem (V.app b (V.app g x)) U →
      V.app w x = V.ordered (V.app b (V.app f x)) (V.app b (V.app g x)) := by
  obtain ⟨f',a,c⟩ := joinMaps m.1 d.map
  obtain ⟨g',a',c'⟩ := joinMaps n.1 d.map
  obtain ⟨w,p⟩ := linePlot.make h u a a'
    ((localWords.continuous m).join d.localBits m.1 c)
    ((localWords.continuous n).join d.localBits n.1 c') (by
      intro t i
      rw [c _ i,c' _ i]
      exact ⟨d.into _ (m.1.2 _ i).1,d.into _ (n.1.2 _ i).1⟩)
  refine ⟨_,_,_,p,?_⟩
  intro t i z z'
  rw [p.rule _ i,c _ i,c' _ i,d.same _ (m.1.2 _ i).1 z,d.same _ (n.1.2 _ i).1 z']

theorem bandRelation.recover (h : lineModel V X b Y) (u : V.Product Y Y H)
    (z : lineOpen V Y b U) (d : bandClamp V Y b U r) (t : bandRelation V b U A B)
    (a : planeBorel V B) (s : sigmaOn V H S) (o : ∀ A, linePlaneOpen V H b A → V.mem A S) :
    ∃ D, V.mem D S ∧ ∀ x y, V.mem x U → V.mem y U → (V.atPair D x y ↔ V.atPair A x y) := by
  obtain ⟨π,g₀⟩ := grid_exists V
  obtain ⟨f,g,j,m,n⟩ := projection_charts g₀
  obtain ⟨_,_,w,q,w₀⟩ := clamped_plot h u d m n
  have e := (pull_event (continuous_borel m) (z.event h)).both (pull_event (continuous_borel n) (z.event h))
  obtain ⟨D,v,c⟩ := q.recover (A := A) h u s o e (by
    apply (a.trace m n).agree
    intro x i
    rw [t.2 _ _ (m.1.2 _ i).1 (n.1.2 _ i).1,←and_assoc]
    exact and_congr_right fun l => by rw [w₀ _ i l.1 l.2]; rfl)
  refine ⟨D,v,?_⟩
  intro x y i k
  have i' := z.1 _ i
  have k' := z.1 _ k
  obtain ⟨v₀,p,r₁,r₂⟩ := j.onto g₀ (h.1.sub _ (h.sub _ i')) (h.1.sub _ (h.sub _ k'))
  have e₁ := (congrArg (V.app b) r₁).trans (h.fixed i')
  have e₂ := (congrArg (V.app b) r₂).trans (h.fixed k')
  have b₁ := e₁.symm ▸ i
  have b₂ := e₂.symm ▸ k
  have v' := c _ p ⟨b₁,b₂⟩
  rw [w₀ _ p b₁ b₂,e₁,e₂] at v'
  exact v'

end IU13B2.Dyadic.InternalTree.Loom
