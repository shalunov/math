import RelaySeamObserver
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

theorem next_within (j : V.mem J V.omegaTwo) (h : V.mem a J) :
    V.mem (V.succ a) J ∨ V.succ a = J := by
  have o := V.laws.omegaTwo_spec.1.1
  rcases o.2.2 _ _ (next_coord (o.1 _ j _ h)) j with e|e|e
  · exact .inr e
  · exact .inl e
  rcases (V.mem_succ _ _).mp e with m|m
  · exact (not_self ((ord_mem o j).1 _ h _ m)).elim
  exact (not_self (show V.mem a a by rwa [m] at h)).elim

noncomputable def pulseQueries := (ciCutWire 5 28 0 1 2).choose :: seamQueries

theorem agreesOn.quick
    (a : agreesOn V pulseQueries S U Q L B R (refArgs V r π z) (readWindow σ))
    (t : V.isTrans U) (p : V.mem B U) (q : V.mem R U)
    (w : ∀ n, V.mem (readWindow σ n) U) (k : V.sub S U)
    (h : alphabet V J S) (j : V.mem J V.omegaTwo) (d : quickRead V Q r.observer J) :
    quickRead V B (readerOf V (readWindow σ) 8).observer J := by
  intro x m n i
  let u : Fin 5 → V.obj := ![x,n,V.succ x,x,x]
  have y := h.transitive _ h.length _ m
  have e := h.transitive _ h.omega _ i
  have c : V.mem (V.succ x) S := by
    rcases next_within j m with v|v
    · exact h.transitive _ h.length _ v
    rw [v]
    exact h.length
  have v : ∀ l, V.mem (u l) S := by
    intro l
    fin_cases l
    · exact y
    · exact e
    · exact c
    · exact y
    exact y
  exact (a.extendedQuery t p q w k (ciCutWire 5 28 0 1 2)
    List.mem_cons_self u v).mpr (d x m n i)

end IU13B2.Dyadic.InternalTree.Loom
