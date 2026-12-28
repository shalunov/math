import RelayStockLive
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

theorem Serviced.every_step [Countable V.obj] (h : Serviced V U J B R)
    (n : Count V U) (fr : FirstTrace.Fragment V U)
    (v : deckVotes V U J B R π Z k) (b : V.mem π U) (z : V.mem Z U) (t : V.mem k U)
    (gr : Grid V π) (j : V.mem J V.omegaTwo)
    (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q) (fix : Fixtures V P L k S)
    (w : quickRead V B Z J) (a : quickRead V Q S J) :
    eachStep V Q L U B R Z S J := by
  obtain ⟨f,u,id₀⟩ := trivial_collapse fr n
  obtain ⟨T',it⟩ := truncation sys.iter c
  intro i m A X C Y p x q y b₀ N F post
  obtain ⟨H,l,vote⟩ := h.live_votes v b z t j m p q
  have j₀ := ord_mem V.laws.omegaTwo_spec.1.1 j
  have sub : V.sub (V.succ i) J := fun _ r => ((V.mem_succ _ _).mp r).elim (j₀.1 _ m _)
    (fun eq => eq.symm ▸ m)
  have i₀ := V.laws.omegaTwo_spec.1.1.1 _ j _ m
  have x' := back_cut c x (j₀.1 _ m)
  have y' := back_cut c y sub
  obtain ⟨s,_,_,_,_,_⟩ := mount sys i₀ x' y'
  obtain ⟨d,_,_,_,_,o⟩ := short_mount sys c i₀ m j₀ x' y' it
  obtain ⟨τ,rows⟩ := name_rows u X N
  obtain ⟨K,k₁⟩ := separate_matrix (A := C) u o (fun _ r => ((q _).mp r).1)
    (h.transitive _ h.carrier) R τ
  have freq := h.frequent o j m a p q k₁ rows post (by
    intro G g I vis loc c₀ e r pr r₀ W tab
    apply h.over_section id₀ b gr j m p q l w fix x' y' o a g vis loc e pr r₀ tab
    exact fun L' D e => vote d.site (d.before g) L' D _ e)
  obtain ⟨b',t',p',u'⟩ := freq.patch sys s d o j m a post.2.1 k₁.1 post.2.2.1 post.1
  exact ⟨b',K,t',p',u'⟩

end IU13B2.Dyadic.InternalTree.Loom
