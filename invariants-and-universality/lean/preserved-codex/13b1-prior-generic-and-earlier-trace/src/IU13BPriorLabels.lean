import IU13BPriorFixed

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

noncomputable def tagName (M : Presentation Ω) (x : V.obj) :=
  (labels_total V M.carrier x).choose

theorem labels (M : Presentation Ω) (ls : List V.obj) :
    ∃ φ T, ∀ {H A U f l₀}, Fragment.Collapse V H A U f l₀ →
      V.isTrans H → V.mem T A → φ ∈ l₀ → V.mem M.carrier A →
      (∀ x ∈ ls, V.mem x A) → (∀ x ∈ ls, V.mem (tagName M x) A) →
      ∀ x ∈ ls, Checked V (V.app f M.carrier) (V.app f x) (V.app f (tagName M x)) := by
  let args := M.carrier :: (ls ++ ls.map (tagName M))
  obtain ⟨φ,T,u⟩ := reflect_up (upCheck V 0 1 2) (dataSet V V.empty args)
  refine ⟨φ,T,?_⟩
  intro H A U f l₀ c h j i v b m x l
  let s := push M.carrier (push x (V.env (tagName M x)))
  have a : Certificate.Inside V A s := by
    rintro (_|_|n)
    · exact v
    · exact b _ l
    exact m _ l
  have k (n) : s n ∈ args := by
    rcases n with _|_|n
    · exact .head _
    · exact .tail _ (List.mem_append.mpr (.inl l))
    exact .tail _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,l,rfl⟩)))
  exact u c h j i s a (fun n => (data_iff args).mpr (.inr (.inr (k n))))
    (labels_total V M.carrier x).choose_spec

end IU13B1.Prior
