import RelayImageCharts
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

theorem single_graph (d : Grid V π) (k : splitChart V π f g) (p : ContinuousBits V f)
    (m : V.Map u (C V) (C V))
    (h : Event V (fun t => V.atPair u (V.app f t) (V.app g t))) : BorelMap V u := by
  obtain ⟨B,b,r⟩ := h
  have hit (x) (w : V.mem x (C V)) : ∃ t, V.mem t B ∧ V.app f t = x := by
    obtain ⟨t,l,y,z⟩ := k.onto d w (m.2 _ w).1
    refine ⟨t,(r _ l).mpr ?_,y⟩
    dsimp only
    rw [y,z]
    exact (m.2 _ w).2
  have e (t) (a : V.mem t B) : V.app u (V.app f t) = V.app g t :=
    map_at m ((r _ (b.1 _ a)).mp a)
  refine ⟨m,?_⟩
  intro A a
  obtain ⟨Y,w⟩ := inverse V (C V) u A
  have q : Event V (fun t => V.mem t B) := ⟨B,b,fun _ _ => Iff.rfl⟩
  have z := k.2.1.2 _ a
  apply projected_event p hit b _ _ ((pulls_iff m).mp w)
  · apply (q.both z).agree
    intro t _
    exact and_congr_right fun i => by rw [e _ i]
  apply (q.both z.neg).agree
  intro t _
  exact and_congr_right fun i => by rw [e _ i]

def coincidence (V : ZFCModel.{0}) (u : V.obj) :=
  ∀ v, ContinuousBits V v → Event V (fun x => V.app u x = V.app v x)

theorem coincidence.traces (m : V.Map u (C V) (C V)) (p : coincidence V u) :
    vertical V u ∧ ContinuousTests V u := by
  constructor
  · intro x b
    apply (event_fixed (m.2 _ b).1).agree
    intro y _
    exact ⟨fun e => e.symm ▸ (m.2 _ b).2,fun w => (map_at m w).symm⟩
  intro f w B l
  obtain ⟨A,k,e⟩ := p f w
  have eq : A = B := by
    apply V.laws.ext
    intro x
    rw [l]
    constructor
    · intro i
      have q := k.1 _ i
      exact ⟨q,((e _ q).mp i) ▸ (m.2 _ q).2⟩
    rintro ⟨i,a⟩
    exact (e _ i).mpr (map_at m a)
  exact eq ▸ k

theorem total_agreement (t : DyadicAgreement V) (j : deltaGames V)
    (m : V.Map u (C V) (C V)) (p : coincidence V u) (h : mountedSigns V u) :
    BorelMap V u := by
  obtain ⟨π,d⟩ := grid_exists V
  obtain ⟨f,g,k,a,_⟩ := projection_charts d
  obtain ⟨e,w⟩ := coincidence.traces m p
  exact single_graph d k a m
    (comparisonGame.borel d t (closedTests.cantor w) e h k.1 k.2.1 j)

end IU13B2.Dyadic.InternalTree.Loom
