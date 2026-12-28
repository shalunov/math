import RelayUniformPull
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

theorem InnerHull.switch (h : InnerHull V (ownDense :: requestNames V
      ((needList V forms).choose ++ l)) X A U f)
    (p : V.mem M.carrier A) (q : V.mem M.edges A)
    (w : LocalFilter V (V.app f M.carrier) (V.app f M.edges) U (SetOf V B)) :
    ∃ Y, SampleExtension M (localRequests V forms) forms X A U f B Y (pulledSet V A f B) := by
  obtain ⟨i,j⟩ := h.pull p q w
  have a : InnerHull V (ownDense :: localRequests V forms) X A U f := by
    refine ⟨h.transitive,h.c,fun θ m => h.honest _ ?_⟩
    rcases List.mem_cons.mp m with rfl|k
    · exact List.mem_cons_self
    apply List.mem_cons_of_mem
    rcases List.mem_append.mp k with u|v
    · exact List.mem_append_left _ u
    exact List.mem_append_right _ (List.mem_append_left _ v)
  obtain ⟨Z,z⟩ := V.cartesian U U
  have b : BallotBox M forms X A U f B (interpret V B Z) (pulledSet V A f B) :=
    ⟨a,⟨i,p,q⟩,j,Z,z,rfl⟩
  exact ⟨_,b.extension⟩

theorem entireRange.unique (a : entireRange V U B X) (b : entireRange V U B Y) : X = Y :=
  V.laws.ext X Y (fun y => (a y).trans (b y).symm)

def fixedDecision (V : ZFCModel.{0}) (U P L q : V.obj) (s : Nat → V.obj) (φ : Formula) :=
  V.mem q P ∧ ∀ B, LocalFilter V P L U (SetOf V B) → V.mem q B →
    ∃ Y, forcingPair V U Y P L B ∧ Count V Y ∧ Sat V Y (push B (push V.omega s)) φ

end IU13B2.Dyadic.InternalTree.Loom
