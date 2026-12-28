import RelaySlotExists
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

theorem slot_sound (it : Iteration V P L T D₀)
    (j : V.mem a V.omegaTwo) (c : Cut V P a Q) (e : Rise.Restricted V L Q H)
    (z : slotChoice V T a H φ x p w) (g : Generic (internalOrder (cut_order it.orderOn c)) G)
    (pg : p ∈ G) (h : permitted V T a G v)
    (u : Formula.holds g.mem (g.name ∘ Arg V v x x) φ) :
    Formula.holds g.mem (g.name ∘ Arg V w x x) φ := by
  let M : Presentation (internalOrder (cut_order it.orderOn c)) := ⟨Q,H,fun _ => Iff.rfl,e⟩
  obtain ⟨B,b⟩ := V.cut Q (push H (push x (V.env w)))
    (fun s => offers V φ (s 1) (s 2) (s 0) (s 3)) (dOffer V φ 1 2 0 3)
  obtain ⟨t,i,f|f⟩ := g.ground B
  · exact (satisfaction M g φ (Arg V w x x)).mpr ⟨_,i,((b _).mp f).2⟩
  obtain ⟨r,k,hv⟩ := h
  obtain ⟨d,l,hd⟩ := (satisfaction M g φ (Arg V v x x)).mp u
  obtain ⟨_,is,st,sp⟩ := g.directed _ i _ pg
  obtain ⟨_,im,ms,mr⟩ := g.directed _ is _ k
  obtain ⟨y,_,ym,yd⟩ := g.directed _ im _ l
  have yr := ym.trans mr
  have ys := ym.trans ms
  obtain ⟨q,hq,e₀⟩ := z.2 y v ((M.edge _ _).mpr (ys.trans sp))
    (strengthen_t it j c yr.2.1 yr.1 yr.2.2 hv) (offer_mono (M := M) hd yd)
  have y₀ := (M.edge _ _).mp hq
  exact (f q (y₀.trans (ys.trans st)) ((b _).mpr ⟨y₀.1,e₀⟩)).elim

end IU13B2.Dyadic.InternalTree.Loom
