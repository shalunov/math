import RelayLimitRows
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

theorem captures_prior (o : OrderOn V Y L)
    (g : Generic (internalOrder o) (segment V G Y))
    (v : p ∈ priorRows V A R Y Z G) :
    ∃ t ∈ segment V G Y, priorTest V R Y L Z p t := by
  obtain ⟨B,b⟩ := V.cut Y (push Z (push p (push Y (V.env L))))
    (fun r => ∃ i N x, V.atPair (r 1) i N ∧ Bank13B2.Prefix V (r 2) i x ∧
      ¬ ∃ s, V.mem s (r 3) ∧ V.atPair (r 4) s (r 0) ∧
        ∃ y, V.mem y (r 3) ∧ V.atPair N x y ∧ V.atPair (r 4) s y)
    (by unfold Bank13B2.Prefix; int16410)
  obtain ⟨t,m,i|i⟩ := g.ground B
  · obtain ⟨_,_,_,_,e,d,j⟩ := (b _).mp i
    obtain ⟨_,y,l⟩ := v.2.2 _ _ e _ d
    obtain ⟨_,s,a,c⟩ := g.directed _ m _ y
    exact (j ⟨_,s.2,a.2.2,_,y.2,l,c.2.2⟩).elim
  refine ⟨_,m,v.2.1,?_⟩
  intro a N h x pr u j l
  by_contra no
  exact i _ ⟨j,m.2,l⟩ ((b _).mpr ⟨j,_,_,_,h,pr,no⟩)

theorem prior_read (o : OrderOn V Y L)
    (g : Generic (internalOrder o) (segment V G Y))
    (r : V.Rel A Y N (priorTest V R Y L Z)) :
    readsRows V Y N G = priorRows V A R Y Z G := by
  ext p
  constructor
  · rintro ⟨_,t,u⟩
    obtain ⟨_,_,i,j,e⟩ := r.1 _ u
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨p₀,b⟩ := (r.2 _ _ i j).mp u
    exact ⟨i,p₀,fun a n h x k => seals_read o g t (b a n h x k)⟩
  intro m
  obtain ⟨_,u,d⟩ := captures_prior o g m
  exact ⟨_,u,(r.2 _ _ m.1 u.2).mpr d⟩

end IU13B2.Dyadic.InternalTree.Loom
