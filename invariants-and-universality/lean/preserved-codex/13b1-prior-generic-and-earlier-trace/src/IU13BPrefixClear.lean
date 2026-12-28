import IU13BPrefixGround

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}

open IU11121.Forcing.Syntax
variable {F' o' i' j' v' d' E₀ K₀ : V.obj}


noncomputable def err : Formula := errorF.choose

def arg {α : Type} (F o E W f j d K i v N w : α) : Nat → α :=
  push F (push o (push E (push W (push f (push j (push d (push K (push i (push v (push N (fun _ => w)))))))))))

def Checks (V : ZFCModel.{0}) (Q o E W f j d K i v F o' E' W' f' j' d' K' i' v' : V.obj) :=
  FilterCode V Q F ∧ Checked V Q o o' ∧
    Checked V Q E E' ∧
    Checked V Q W W' ∧
    Checked V Q f f' ∧
    Checked V Q j j' ∧
    Checked V Q d d' ∧
    Checked V Q K K' ∧
    Checked V Q i i' ∧
    Checked V Q v v'

def Clear (V : ZFCModel.{0}) (Q L o E W f j d K i v N p w : V.obj) :=
  ∃ F o' E' W' f' j' d' K' i' v', Checks V Q o E W f j d K i v F o' E' W' f' j' d' K' i' v' ∧
    Interpret V L (arg F o' E' W' f' j' d' K' i' v' N w) (.imp err .bot) p

theorem interpretF (L p F o E W f j d K i v N w : Nat) :
    Uniform (fun M s => Interpret M (s L) (arg (s F) (s o) (s E) (s W) (s f) (s j) (s d) (s K) (s i) (s v) (s N) (s w)) (.imp err .bot) (s p)) := by
  apply SyntaxAll.change (interpretationF (.imp err .bot) L p (arg F o E W f j d K i v N w))
  intro M s
  have e : (fun k => s (arg F o E W f j d K i v N w k)) = arg (s F) (s o) (s E) (s W) (s f) (s j) (s d) (s K) (s i) (s v) (s N) (s w) := by
    funext k
    rcases k with _|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|_)))))))))) <;> rfl
  rw [e]

theorem clearF (Q L o E W f j d K i v N p w : Nat) :
    Uniform (fun M s => Clear M (s Q) (s L) (s o) (s E) (s W) (s f) (s j) (s d) (s K)
      (s i) (s v) (s N) (s p) (s w)) := by
  unfold Clear Checks FilterCode
  repeat first | apply interpretF | apply checkedF | apply memF | apply SyntaxAll.entryF | apply con
               | apply toF | apply allF | apply exF

end IU13B1.Causal
