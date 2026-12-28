import RelayWrittenWord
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

theorem Reindex.same_real [Countable V.obj]
    {forms' : List Formula} {k' χ' H' D' : V.obj}
    (w : Reindex V P L k χ H A U f D forms)
    (w' : Reindex V P L k' χ' H' A₁ U₀ f₀ D' forms')
    (sys : System V P L T D₀ φ ψ)
    (c : Cut V P (V.app f V.omegaTwo) Y)
    (j : V.mem (V.app f V.omegaTwo) A₁)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {σ : V.obj} (a : V.mem α A₁) (data : Written (Cross.graph sys.iter.orderOn) A f Y K p q τ α σ X Z)
    (u : LocalFilter V Y L A₁ I) (r : LocalFilter V P L A (projectedHit V K I))
    (incl : projectedHit V K I = Reading.Trace V A G)
    (p₀ : p ∈ projectedHit V K I)
    {B' S' : g.Domain}
    (v : Visible (checkInclusion (Cross.graph sys.iter.orderOn) g) B' (ownFilter V A₁ f₀ I))
    (l : Visible (checkInclusion (Cross.graph sys.iter.orderOn) g) S'
      (ownFilter V A f (projectedHit V K I))) :
    localValue (checkInclusion (Cross.graph sys.iter.orderOn) g) B' f₀ α = g.name τ := by
  obtain ⟨m,h⟩ := w.full_slice sys.iter _ data.old r
  obtain ⟨b,_,n,i⟩ := w'.pick.1.cuts _ _ j c
  have t := w'.cut_slice c sys.iter.orderOn (i.showOrder (cut_order sys.iter.orderOn c)) b n u
  have e := h.true_real g (fun _ x => (show _ ∈ Reading.Trace V A G from incl ▸ x).2)
    l w.prod w.pick.2.1 m data.input p₀ data.readable
  exact (t.flat_real v w'.prod w'.pick.2.1 b a data.flat
    (h.real l w.prod w.pick.2.1 m data.input p₀ data.readable)
    (fun _ k => h.digits_read l w.prod w.pick.2.1 m data.input data.checks data.digits data.bounded k)).trans e

end IU13B2.Dyadic.InternalTree.Loom
