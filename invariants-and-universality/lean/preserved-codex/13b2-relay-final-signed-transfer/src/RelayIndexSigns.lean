import RelayIndexReader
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

def mountedSign (V : ZFCModel.{0}) (π z a b c d : V.obj) (e : Plate V) (n : V.obj)
    (mode : Prop) (x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧
      ((pairReal V π c x y ∧ (pairReal V π d x y ↔ β)) ∨
        (¬pairReal V π c x y ∧ mountedDigits V (certifiedProbe mode β) (testedLaws [])
          pulseQueries e n π z x y β)))

def mountedSigns (V : ZFCModel.{0}) (A : V.obj) :=
  ∃ π z a b c d, ∃ e : Plate V, ∃ n, Grid V π ∧
    V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧ V.mem c (C V) ∧ V.mem d (C V) ∧
    V.mem e.r (C V) ∧ V.mem e.D (C V) ∧ V.mem e.p V.omega ∧ V.mem e.l V.omega ∧
    (∀ i, V.mem (e.s i) V.omega) ∧ V.mem n V.omega ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
      (V.atPair A x y ↔ β) ↔ mountedSign V π z a b c d e n (registered V π z) x y β

theorem trace_signs [Countable V.obj] {r : GraphReader V} (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (j : V.mem J V.omegaOne) (o : V.mem V.empty J)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : TraceCondition M Q₀ R₀ A f τ p) (a : readsGraph M r Q₀ R₀ p q τ)
    (v : vertical V A) (k : groundReader M r A) : mountedSigns V A := by
  have b : TraceCondition M Q₀ R₀ A f τ q :=
    ⟨a.1.1,fun {_} g t => h.2 g (g.weaker _ t _ a.1)⟩
  have j₂ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ j
  obtain ⟨r',q',w,t,d,e,h'⟩ := equipped_reader sys c j o s M b
  obtain ⟨B,u,i⟩ := root_change s m c j o h'.1.1
  obtain ⟨π,z,a',b',c',d',g,z₀,m₁,m₂,m₃,m₄,eq⟩ := (numeric_reader M a k).upgrade a h' v u i
  obtain ⟨S,l,inc⟩ := d.box j
  have panel : ∃ a, signedPanel V pulseQueries π S M.carrier M.edges (refArgs V r' π z) a := by
    unfold refArgs probes
    rw [←window_arguments]
    exact build_panel g pulseQueries l _ _
  obtain ⟨plate,sign⟩ := panel
  obtain ⟨n,pt⟩ := sign.point l.length
  have nw := pt.1
  have n₀ := (V.laws.power_spec _ _).mp sign.2.1 _ nw
  refine ⟨π,z,a',b',c',d',plate,n,g,z₀,m₁,m₂,m₃,m₄,sign.1,sign.2.1,sign.2.2.1,
    sign.2.2.2.1,sign.2.2.2.2.1,n₀,?_⟩
  intro x y x₀ y₀ β
  have tests : testsAt M r' π z [] := fun _ _ _ _ _ j' => (List.not_mem_nil j').elim
  rw [eq x y x₀ y₀ β]
  unfold regularTest mountedSign
  rw [mounted_iff (c₀ := c) e d h' j₂ o l inc g w t sign pt tests z₀ x₀ y₀]

end IU13B2.Dyadic.InternalTree.Loom
