import IU13BPriorLocal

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

def Carries (M : Presentation Ω) (p : V.obj) (α : Property) (env : Env V)
    (U f : V.obj) :=
  ∀ (N : ZFCModel.{0}) (e : Inclusion V N) I (G : Set V.obj),
    Induced V U (V.app f M.carrier) (V.app f M.edges) G →
    Visible e I G → V.app f p ∈ G →
    α N (fun n => interpret N I (e.j (V.app f (env n))))

theorem portable [Countable V.obj] (M : Presentation Ω)
    (pt : IU13B1.Bound.Portable α) (y : IU13B1.Bound.Forces M p α env)
    (args : List V.obj) (m : ∀ i, env i ∈ args) :
    ∃ φ T, ∀ {H A U f l₀}, Fragment.Collapse V H A U f l₀ →
      V.isTrans H → V.mem T A → φ ∈ l₀ → V.mem M.carrier A → V.mem M.edges A →
      V.mem (V.power M.carrier) A → V.mem p A → (∀ x ∈ args, V.mem x A) →
      Carries M p α env U f := by
  obtain ⟨_,W,up,make,use⟩ := pt
  let s := push M.edges (push (V.power M.carrier) (push p env))
  let l := M.edges :: V.power M.carrier :: p :: args
  have ls (i) : s i ∈ l := by
    rcases i with _|_|_|n
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    exact .tail _ (.tail _ (.tail _ (m n)))
  obtain ⟨φ,T,k⟩ := reflect_up (up V 0 1 2 (fun n => n + 3)) (dataSet V V.empty l)
  refine ⟨φ,T,?_⟩
  intro H A U f l₀ c h ta a old edge pow pa ma N e I G gen vis hp
  apply use (V.app f ∘ env) (restricted M c old edge pow gen) vis hp
  have atA : Certificate.Inside V A s := by
    rintro (_|_|_|n)
    · exact edge
    · exact pow
    · exact pa
    exact ma _ (m n)
  exact k c h ta a s atA (fun n => (data_iff l).mpr (.inr (.inr (ls n)))) (make M p env y)

end IU13B1.Prior
