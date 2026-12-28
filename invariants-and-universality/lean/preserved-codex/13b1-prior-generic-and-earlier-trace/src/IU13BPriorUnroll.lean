import IU13BPriorVeto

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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {yes : Bool} {p' h' x' y' : V.obj}

theorem unroll (col : Fragment.Collapse V H A U f l₀) (old : V.mem M.carrier A)
    (u : Induced V U (V.app f M.carrier) (V.app f M.edges) G) :
    ∃ G₀ : Set V.obj, (∀ p ∈ G₀, V.mem p M.carrier) ∧ G = Collected V A f G₀ := by
  let G₀ := {p | V.mem p A ∧ V.app f p ∈ G}
  refine ⟨G₀,fun p a => (col.reflects a.1 old).mp (u.valid _ a.2),?_⟩
  ext y
  constructor
  · intro m
    obtain ⟨p,t,_,rfl⟩ := (col.graph.image old).mp (u.valid _ m)
    exact ⟨_,⟨t,m⟩,t,rfl⟩
  rintro ⟨p,m,_,rfl⟩
  exact m.2

include w₀ tr nxt in
theorem scan_iff (i : V.mem S A₁) (l : V.mem T A₁)
    (u : Induced V U₁ (V.app f₁ B₀.carrier) (V.app f₁ B₀.edges) G) (m : V.mem n V.omega) :
    Bank13B2.read V G (V.app f₁ T) n ↔ Scan V π v (Stream V b (Inner V A S f₁ G)) n := by
  obtain ⟨Q₀,sub,rfl⟩ := unroll nxt.data.collapse nxt.data.old u
  rw [unfold_inner nxt i,collapse_bits nxt l Q₀ m]
  exact table_read w₀.main.read.domain tr.realName.tape (fun _ l => sub _ l.2) m

end IU13B1.Prior
