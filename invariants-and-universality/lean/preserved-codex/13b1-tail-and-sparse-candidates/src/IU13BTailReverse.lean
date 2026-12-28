import IU13BTailWeak

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (h : Generic (internalOrder (cut_order o c)) Z)

include pr i h

variable {W : ZFCModel.{0}} (e : Inclusion V W) {U₀ : W.obj} (w : Carrier e P a Z U₀)
    {F₀ : Set W.obj} (b₀ : Generic (internalOrder (tail_order e o w)) F₀)
include b₀ w

/-- Exact converse for every quotient generic. The prescribed initial
filter is recovered by maximality in the ground cut. -/
theorem reverse :
    ∃ G, Generic (internalOrder o) G ∧ Z = segment V G Q ∧ F₀ = projected e G := by
  let G : Set V.obj := {p | e.j p ∈ F₀}
  have m : Meets V P L G := pull_meets o pr i c h e w b₀
  refine ⟨G,(meeting_iff _).mpr m,?_,?_⟩
  · symm
    apply maximal_filter (cut_order o c) (Bank13B2.project pr i c m) ((meeting_iff _).mp h)
    rintro p ⟨l,k⟩
    obtain ⟨q,⟨v,x,hx,t⟩,eq⟩ := (w _).mp (b₀.valid _ (show e.j p ∈ F₀ from l))
    obtain rfl := e.inj _ _ eq
    obtain ⟨p₀,p₁⟩ := (c _).mp k
    exact h.weaker _ hx _ ⟨h.valid _ hx,k,(pr.restrict _ i _ _ v t).2.2.1 _ p₀ p₁ (o.refl _ p₀)⟩
  ext x
  constructor
  · intro l
    obtain ⟨p,_,rfl⟩ := (w _).mp (b₀.valid _ l)
    exact ⟨p,l,rfl⟩
  rintro ⟨p,k,rfl⟩
  exact k

end IU13B1.Tail
