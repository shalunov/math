import RelayBindWires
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

variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}
variable {σ : Fin 24 → V.obj} {r : GraphReader V}

def stepGap (V : ZFCModel.{0}) (P L U B R Z S J : V.obj) :=
  ∃ i, V.mem i J ∧ ∃ A X C Y b N F,
    Cut V B i A ∧ Cut V P i X ∧ Cut V B (V.succ i) C ∧ Cut V P (V.succ i) Y ∧
    posted V V.omega P L U B R Z S i A X b N F ∧
    ¬ ∃ q K, Bank13B2.Prefix V q i b ∧ posted V V.omega P L U B R Z S (V.succ i) C Y q K F ∧
      necessary V P L q (agrees V A N K)

theorem no_stepGap (h : ¬stepGap V P L U B R Z S J) : eachStep V P L U B R Z S J := by
  intro i v A X C Y a b c d p N F w
  exact Classical.byContradiction fun z => h ⟨i,v,A,X,C,Y,p,N,F,a,b,c,d,w,z⟩

theorem failed_step [Countable V.obj] {a : Plate V}
    (h : signedPanel V pulseQueries π S N'.carrier N'.edges (refArgs V r π z) a)
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (o : V.mem V.empty J) (y₀ : quickRead V Q r.observer J)
    (w : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (g : Grid V π) (n : V.mem z (C V)) (i : V.mem x (C V)) (k : V.mem y (C V))
    (b : robustDigits V (certifiedProbe (registered V π z) β) (testedLaws l) pulseQueries a π z x y β)
    (bad : ¬ codedPossible N' r π z x y β) :
    ∃ U Y B R F q, ∃ s : Fin 24 → V.obj,
      Count V U ∧ Count V Y ∧
      finiteProbe V (decidingLaws (testedLaws l)) z x y β U Y B R F (readWindow s) ∧
      s 4 = π ∧ V.mem q F ∧ everyReading V U B R q V.omega s (certifiedProbe (registered V π z) β) ∧
      V.sub S U ∧ agreesOn V fullQueries S U N'.carrier N'.edges B R (refArgs V r π z) (readWindow s) ∧
      quickRead V B (readerOf V (readWindow s) 8).observer J ∧ Serviced V U J B R ∧
      stepGap V Q L U B R (readerOf V (readWindow s) 8).observer r.observer J := by
  obtain ⟨U,Y,B,R,F,q',s,t₀,b₀,k₀,i₀,o₀,l₀,a₀,c,f⟩ :=
    b.serves_wires (sys := sys) (c₀ := c₀) N' j o h y₀ w g n i k
  have t' := ZFCModel.trans (sub_bound b₀.pair.sub) t₀
  refine ⟨U,Y,B,R,F,q',s,t',t₀,b₀,k₀,i₀,o₀,l₀,a₀,c,f,?_⟩
  by_contra no
  have run := f.candidate_lift t' sys c₀ N' j o (no_stepGap no) c (b₀.pair.generic.inside _ i₀).2
  exact bad (aligned_vote u d v j w m g t₀ b₀ k₀ i₀ o₀ l₀ a₀ run)

end IU13B2.Dyadic.InternalTree.Loom
