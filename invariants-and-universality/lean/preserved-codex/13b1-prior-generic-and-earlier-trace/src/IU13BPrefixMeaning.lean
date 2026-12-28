import IU13BPrefixClear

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

variable {W' K' : V.obj}


theorem checks (V : ZFCModel.{0}) (Q E W f j d K i v : V.obj) :
    ∃ F o' E' W' f' j' d' K' i' v', Checks V Q V.omega E W f j d K i v F o' E' W' f' j' d' K' i' v' := by
  obtain ⟨F,h⟩ := filterCode V Q
  obtain ⟨o',a0⟩ := labels_total V Q V.omega
  obtain ⟨E',a1⟩ := labels_total V Q E
  obtain ⟨W',a2⟩ := labels_total V Q W
  obtain ⟨f',a3⟩ := labels_total V Q f
  obtain ⟨j',a4⟩ := labels_total V Q j
  obtain ⟨d',a5⟩ := labels_total V Q d
  obtain ⟨K',a6⟩ := labels_total V Q K
  obtain ⟨i',a7⟩ := labels_total V Q i
  obtain ⟨v',a8⟩ := labels_total V Q v
  exact ⟨F,o',E',W',f',j',d',K',i',v',h,a0,a1,a2,a3,a4,a5,a6,a7,a8⟩

def Fits (M : Presentation Ω) (g : Generic Ω G) (E W f j d K i v N w : V.obj) :=
  ∀ I, Desk M g E W f j d K i I →
    let x := interpret (extension M g) I ((checkInclusion M g).j v)
    g.mem x (g.name N) → g.name w = x

theorem assertion (M : Presentation Ω) (g : Generic Ω G)
    (q : Checks V M.carrier V.omega E W f j d K i v F o' E' W' f' j' d' K' i' v') :
    (Formula.imp err .bot).holds g.mem (g.name ∘ arg F o' E' W' f' j' d' K' i' v' N w) ↔
      Fits M g E W f j d K i v N w := by
  let B := extension M g
  let e := checkInclusion M g
  obtain ⟨b,a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := q
  have h := errorF.choose_spec B (g.name ∘ arg F o' E' W' f' j' d' K' i' v' N w)
  change err.holds g.mem _ ↔ ErrorAt B (g.name F) (g.name o') (g.name E') (g.name W') (g.name f') (g.name j') (g.name d') (g.name K') (g.name i') (g.name v') (g.name N) (g.name w) at h
  rw [b.value M g,←check_eq M g a0,
    ←check_eq M g a1,
    ←check_eq M g a2,
    ←check_eq M g a3,
    ←check_eq M g a4,
    ←check_eq M g a5,
    ←check_eq M g a6,
    ←check_eq M g a7,
    ←check_eq M g a8] at h
  have eq : check M g V.omega = B.omega := e.natural
  rw [eq] at h
  refine (not_congr h).trans ⟨?_,?_⟩
  · intro l I y x₀ z
    obtain ⟨Y,r,s⟩ := y
    exact Classical.byContradiction fun n => l ⟨Y,I,x₀,r,s,rfl,z,n⟩
  rintro l ⟨Y,I,_,r,s,rfl,z,n⟩
  exact n (l _ ⟨Y,r,s⟩ z)

end IU13B1.Causal
