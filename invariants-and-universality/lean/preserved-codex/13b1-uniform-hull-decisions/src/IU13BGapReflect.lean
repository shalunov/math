import IU13BGapLocal

namespace IU13B1.Gap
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

open IU13B1.Prior


variable {α γ : SyntaxAll.Property}
variable {δ : (N : ZFCModel.{0}) → (Nat → N.obj) → N.obj → Prop}

theorem bind {s : Nat → V.obj} (inside : ∀ n, V.mem (s n) H) (u : V.mem x H) :
    ∀ n, V.mem (push x s n) H := by
  rintro (_|n)
  · exact u
  exact inside _

theorem each (i : Nat) (l : Local (fun M s => δ M (fun k => s (k+1)) (s 0))) :
    Local (fun M s => ∀ x, M.mem x (s i) → δ M s x) := by
  obtain ⟨φ,h⟩ := l
  refine ⟨.all (.imp (.mem 0 (i+1)) φ),?_⟩
  intro V H t s k
  exact ⟨fun u x m => (h V H t _ (bind k (t _ (k i) _ m))).mp (u x (t _ (k i) _ m) m),
    fun u x hx m => (h V H t _ (bind k hx)).mpr (u x m)⟩

theorem some_in (i : Nat) (l : Local (fun M s => δ M (fun k => s (k+1)) (s 0))) :
    Local (fun M s => ∃ x, M.mem x (s i) ∧ δ M s x) := by
  refine switch (negate (each (δ := fun M s x => ¬δ M s x) i (negate l))) ?_
  intro M s
  simp only [not_forall,not_not, exists_prop]

def reflects (V : ZFCModel.{0}) (H A : V.obj)
    (δ : (N : ZFCModel.{0}) → (Nat → N.obj) → N.obj → Prop) :=
  ∀ s, (∀ n, V.mem (s n) A) → (∃ x, V.mem x H ∧ δ V s x) → ∃ x, V.mem x A ∧ δ V s x

theorem select_forms (l : Local (fun M s => δ M (fun k => s (k+1)) (s 0))) :
    ∃ p q : Formula, ∀ {V : ZFCModel.{0}} {H A : V.obj} {ls : List Formula},
      V.isTrans H → Hull V H A ls → p ∈ ls → q ∈ ls → reflects V H A δ := by
  obtain ⟨φ,h⟩ := l
  refine ⟨φ,.all (.imp φ .bot),?_⟩
  intro V H A ls tr hu m n s inside w
  obtain ⟨x,t,k⟩ := w
  by_contra none
  have inc := fun i => hu.inside _ (inside i)
  apply (hu.agreement _ n s inside).mp _ x t ((h V H tr _ (bind inc t)).mpr k)
  intro y a yt
  exact none ⟨y,a,(h V H tr _ (bind inc (hu.inside _ a))).mp
    ((hu.agreement _ m _ (bind inside a)).mp yt)⟩

end IU13B1.Gap
