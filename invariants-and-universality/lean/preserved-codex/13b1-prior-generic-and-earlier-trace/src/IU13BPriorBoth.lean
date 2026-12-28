import IU13BPriorTwoWorlds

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

theorem beyond {N₁ : ZFCModel.{0}} (z : Generic Ω Z)
    (j : Inclusion (extension M z) N₁) (pair : Pairing V h) (hx : real V x)
    (ad : Admits M z h τ) (c : Contrary B₀ h x p' T yes U₁ f₁)
    (gen : Induced V U₁ (V.app f₁ B₀.carrier) (V.app f₁ B₀.edges) G)
    {I' : N₁.obj} (vis : Visible (compose (checkInclusion M z) j) I' G)
    (mem : V.app f₁ p' ∈ G)
    (agree : ∀ n, V.mem n V.omega → (z.mem (check M z n) (z.name τ) ↔
      Bank13B2.read V G (V.app f₁ T) n)) :
    let E := extension M z
    let e := checkInclusion M z
    sign yes (SyntaxTree.Evaluates E E.omega (E.power E.omega) (e.j h) (e.j V.empty)
      (e.j (V.succ V.one)) (e.j V.empty) (z.name τ) (e.j x)) := by
  let e := checkInclusion M z
  have vk : ValidCode (extension M z) (e.j h) (e.j V.empty) (e.j (V.succ V.one)) (z.name τ) := ad.2
  obtain ⟨valid,ev⟩ := @under_inclusion V x h (extension M z) N₁ (z.name τ) e j pair hx vk
  have r := c _ _ _ _ gen vis mem _ (real_image j ad.1) valid (fun n i =>
    (j.mem _ _).trans (agree _ i))
  cases yes
  · exact fun q => r (ev.mpr q)
  exact ev.mp r

theorem separate_words {N₁ : ZFCModel.{0}} (z : Generic Ω Z)
    (j : Inclusion (extension M z) N₁) (pair : Pairing V h) (hx : real V x) (hy : real V y)
    (m : p₀ ∈ Z)
    (gr : (extension M z).atPair (z.name F) (check M z x) (check M z y))
    (ev : Evaluator M h V.empty (V.succ V.one) V.empty E)
    (rel : Reliable M h p₀ τ) (tra : Short.Trace M B F E τ p₀)
    (no : ¬sign yes (V.atPair B x y))
    (c : Contrary B₀ h x p' T yes U₁ f₁)
    (gen : Induced V U₁ (V.app f₁ B₀.carrier) (V.app f₁ B₀.edges) G)
    {I' : N₁.obj} (vis : Visible (compose (checkInclusion M z) j) I' G)
    (mem : V.app f₁ p' ∈ G) :
    ∃ n, V.mem n V.omega ∧ ¬ (z.mem (check M z n) (z.name τ) ↔
      Bank13B2.read V G (V.app f₁ T) n) := by
  by_contra a
  exact no (sign_trace z m hx hy gr ev rel tra
    (beyond z j pair hx (rel.2 z m) c gen vis mem
      (fun n i => Classical.byContradiction fun d => a ⟨n,i,d⟩)))

end IU13B1.Prior
