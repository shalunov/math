import IU13BPriorActualTwo

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


def Ticket (V : ZFCModel.{0}) (F o k a μ p : V.obj) :=
  ∃ X, Initial V F k X ∧ ∃ I, I = interpret V X μ ∧
    ∃ t, V.mem t I ∧ Bank13B2.Prefix V p a t ∧
      ∀ u, V.atPair p a u → Causal.Slot V F o k I u

theorem ticketF (F o k a μ p : Nat) :
    Uniform (fun V s => Ticket V (s F) (s o) (s k) (s a) (s μ) (s p)) := by
  unfold Ticket
  apply exF
  apply con
  · apply initialF
  apply exF
  apply con
  · apply valueF
  apply exF
  apply con
  · apply memF
  apply con
  · unfold Bank13B2.Prefix
    packetFO
  apply allF
  apply toF
  · apply SyntaxAll.entryF
  apply slotF

theorem issue (M : Presentation Ω) (k a μ R : V.obj) :
    ∃ τ, ∀ {G}, ∀ g : Generic Ω G,
      let e := checkInclusion M g
      let E := extension M g
      ∀ x, g.mem x (g.name τ) ↔ E.mem x (e.j R) ∧
        Ticket E (filterObj M g) E.omega (e.j k) (e.j a) (e.j μ) x := by
  obtain ⟨F,h⟩ := filter_label M
  obtain ⟨φ,c⟩ := ticketF 1 2 3 4 5 0
  let val := fun x => (labels_total V M.carrier x).choose
  let s := push F (push (val V.omega) (push (val k) (push (val a) (V.env (val μ)))))
  obtain ⟨τ,r⟩ := TraceName.restrict M (val R) φ s
  refine ⟨τ,?_⟩
  intro G g e E x
  have old (y) : g.name (val y) = e.j y :=
    (check_eq M g (labels_total V M.carrier y).choose_spec).symm
  refine (r g x).trans ((and_congr Iff.rfl (c E _)).trans ?_)
  change (E.mem x (g.name (val R)) ∧ Ticket E (g.name F) (g.name (val V.omega))
    (g.name (val k)) (g.name (val a)) (g.name (val μ)) x) ↔ _
  rw [h g,old,old,old,old,old,e.natural]

end IU13B1.Prior
