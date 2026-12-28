import IU13BPriorUnroll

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

include w₀ tr nxt in
theorem transfer (i : V.mem S A₁) (l : V.mem T A₁)
    (u : Contrary B₀ h x p' T yes U₁ f₁) (z : Generic Ω Z)
    (hit : Reading.Hits V M.carrier M.edges A Z)
    (ad : Admits M z h τ)
    (gen : Induced V U₁ (V.app f₁ B₀.carrier) (V.app f₁ B₀.edges) G)
    {I₀ : (extension M z).obj} (vis : Visible (checkInclusion M z) I₀ G)
    (mem : V.app f₁ p' ∈ G) (eq : Inner V A S f₁ G = Reading.Trace V A Z) :
    let E := extension M z
    let e := checkInclusion M z
    sign yes (SyntaxTree.Evaluates E E.omega (E.power E.omega) (e.j h) (e.j V.empty)
      (e.j (V.succ V.one)) (e.j V.empty) (z.name τ) (e.j x)) := by
  apply u _ _ _ _ gen vis mem _ ad.1 ad.2
  intro n m
  rw [scan_iff w₀ tr nxt i l gen m,eq,stream_sub w₀.main.read.domain]
  exact w₀.main.read.digit z ((w₀.main.read.test _).mpr hit) n m

theorem sign_trace (z : Generic Ω Z) (m : p₀ ∈ Z) (hx : real V x) (hy : real V y)
    (gr : (extension M z).atPair (z.name F) (check M z x) (check M z y))
    (ev : Evaluator M h V.empty (V.succ V.one) V.empty E)
    (rel : Reliable M h p₀ τ) (tra : Short.Trace M B F E τ p₀)
    (pos : let N := extension M z
           let e := checkInclusion M z
           sign yes (SyntaxTree.Evaluates N N.omega (N.power N.omega) (e.j h) (e.j V.empty)
             (e.j (V.succ V.one)) (e.j V.empty) (z.name τ) (e.j x))) :
    sign yes (V.atPair B x y) := by
  have l := (ev z _ _ (rel.2 z m).1 (real_image (checkInclusion M z) hx)).symm.trans
    (tra Z z m x y hx hy gr)
  cases yes
  · exact fun j => pos (l.mpr j)
  exact l.mp pos

end IU13B1.Prior
