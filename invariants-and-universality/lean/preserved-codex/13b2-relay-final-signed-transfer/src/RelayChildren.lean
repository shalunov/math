import RelayLocal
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

theorem NameSlice.symmetry (h : NameSlice M H A U f forms G)
    (z : locallySame M G x y) : locallySame M G y x := by
  obtain ⟨_,e,k⟩ := z
  exact ⟨_,e,symmetric M (h.good e) k⟩

theorem NameSlice.follow (h : NameSlice M H A U f forms G) (b : V.mem a A) (n : V.mem y A)
    (z : locallySame M G x y) (r : localChild V G x a) : locallyFound M G a y := by
  obtain ⟨u,l,d|d⟩ := h.visit h.cuts.tests b n (seek_decision M a y)
  · exact ⟨_,l,d⟩
  obtain ⟨p₀,k,e⟩ := z
  obtain ⟨t,m,v⟩ := r
  obtain ⟨_,j,r₁,r₂⟩ := h.refine k m
  obtain ⟨_,_,r₃,r₄⟩ := h.refine l j
  obtain ⟨q,b',w,⟨t',v',u'⟩,e'⟩ := (bisim_step M (h.good k) e).1
    _ _ (r₄.trans r₁) ⟨_,r₄.trans r₂,v⟩
  exact (d q ((M.edge _ _).mpr (w.trans r₃))
    ⟨_,b',t',rfl,(M.edge _ _).mpr v',u',e'⟩).elim

theorem NameSlice.no_miss (h : NameSlice M H A U f forms G)
    (m : V.mem x A) (n : V.mem y A)
    (sub : ∀ a, V.mem a A → localChild V G x a → locallyFound M G a y)
    (k : t ∈ G) (b : Breaks V M.edges t x y) : False := by
  obtain ⟨_,a,u,rfl,e,w,l⟩ := b
  have v := h.sub _ (h.c.hull.inside _ m) _ w
  obtain ⟨_,z,_,_,rfl,i,j,o⟩ := h.cuts.reject h.c.hull.pairs _ _ _
    (h.gen.inside _ k).1 m n ⟨_,v,a,u,rfl,e,w,l⟩
  obtain ⟨r₁,r₂⟩ := h.c.unpack z
  obtain ⟨_,r,d⟩ := sub _ r₁ ⟨_,h.larger k r₂ i,j⟩
  obtain ⟨_,_,t₁,t₂⟩ := h.refine k r
  exact o _ ((M.edge _ _).mpr t₁)
    ((seek_at M t₁.1).mpr (((seek_at M (h.good r)).mp d).mono t₂))

theorem NameSlice.extensional (h : NameSlice M H A U f forms G)
    (m : V.mem x A) (n : V.mem y A)
    (l : ∀ a, V.mem a A → localChild V G x a → locallyFound M G a y)
    (r : ∀ b, V.mem b A → localChild V G y b → locallyFound M G b x) :
    locallySame M G x y := by
  obtain ⟨_,k,e|e|e⟩ := h.visit h.cuts.forks m n (seek_split M x y)
  · exact ⟨_,k,e⟩
  · exact (h.no_miss m n l k e).elim
  exact (h.no_miss n m r k e).elim

end IU13B2.Dyadic.InternalTree.Loom
