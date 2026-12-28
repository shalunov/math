import IU13BPrefixDesk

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


def FilterCode (V : ZFCModel.{0}) (Q F : V.obj) :=
  (∀ p, V.mem p Q → ∃ y, V.atPair F y p) ∧
    ∀ y p, V.atPair F y p → Checked V Q p y

theorem filterCode (V : ZFCModel.{0}) (Q : V.obj) : ∃ F, FilterCode V Q F := by
  obtain ⟨T,l,h⟩ := family (x := Q) (fun i _ => labels_total V Q i)
  obtain ⟨F,u⟩ := V.relate (V.sUnion (V.sUnion T)) Q (V.env T)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel _ _ F (fun v p => V.atPair T p v) at u
  refine ⟨F,?_,?_⟩
  · intro p m
    obtain ⟨x,t⟩ := h _ m
    exact ⟨_,(u.2 _ _ (second_bound t) m).mpr t⟩
  intro y p k
  obtain ⟨_,_,m,n,q⟩ := u.1 _ k
  obtain ⟨rfl,rfl⟩ := ordered_inj q
  exact ⟨T,l,(u.2 _ _ m n).mp k⟩

theorem FilterCode.value (M : Presentation Ω) (h : FilterCode V M.carrier F)
    (g : Generic Ω G) : g.name F = filterObj M g := by
  apply (extension M g).laws.ext
  intro z
  refine (g.members _ _).trans (Iff.trans ?_ (filter_mem M g z).symm)
  constructor
  · rintro ⟨_,_,k,m,rfl⟩
    exact ⟨_,k,check_eq M g (h.2 _ _ m)⟩
  rintro ⟨p,l,rfl⟩
  obtain ⟨y,m⟩ := h.1 _ ((M.valid _).mpr (g.valid _ l))
  exact ⟨_,_,l,m,(check_eq M g (h.2 _ _ m)).symm⟩

def ErrorAt (V : ZFCModel.{0}) (F o E W f j d K i v N w : V.obj) :=
  ∃ B I x, Chart V F o E W f j d K B ∧ History V E W f B i I ∧
    x = interpret V I v ∧ V.mem x N ∧ ¬w = x

theorem errorF : Uniform (fun V s => ErrorAt V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
    (s 6) (s 7) (s 8) (s 9) (s 10) (s 11)) := by
  unfold ErrorAt
  repeat first | apply chartF | apply historyF | apply valueF | apply memF | apply eqF
               | apply con | apply notF | apply exF

end IU13B1.Causal
