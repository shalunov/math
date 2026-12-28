import RelayConesSearch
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

open IU11121.Hull

theorem StrongSection.names (s : StrongSection V U H π (l.map coreCut)) (o : PathOps V H)
    (m : ∀ φ ∈ nameRequests, φ ∈ l) : FragmentOps V H := by
  have c := s.use ciAbove (by simp [highLaws])
  refine ⟨o,c,?_,?_,?_⟩
  · intro P D p d
    apply s.accept ciLocal (m _ (by simp [nameRequests])) _ d (push D (V.env P))
    exact in_push _ (fun _ => p) d
  · intro P T x y p t i j
    have w := in_push _ (in_push _ (in_push (V.env y) (fun _ => j) i) t) p
    exact ⟨s.accept (ciTicket 1 2 0 3 4) (m _ (by simp [nameRequests])) _ p _ w,
      s.accept (ciPoss 1 2 0 3 4) (m _ (by simp [nameRequests])) _ p _ w,
      s.accept (ciInv 1 2 0 3 4) (m _ (by simp [nameRequests])) _ p _ w⟩
  intro P Q T N p q t n
  apply cell_cut (J := fun V _ r => Vote V (r 3) (r 4) (r 0) (r 1) (r 5)) s.basic.1 q p _
    (push P (push T (V.env N))) (in_push _ (in_push _ (fun _ => n) t) p)
  exact s.accept (ciCell (ciVote 3 4 0 1 5)) (m _ (by simp [nameRequests]))

theorem StrongSection.count (s : StrongSection V U H π (l.map coreCut))
    (m : request ciPart ∈ l) : CountOps V H ∧ UnionOps V H :=
  ⟨numbered_ops s.basic.1 (s.use ciNumbered (by simp [highLaws])),
    union_ops s.basic.1 (s.use ciNumberedRows (by simp [highLaws])) (s.accept ciPart m)⟩

end IU13B2.Dyadic.InternalTree.Loom
