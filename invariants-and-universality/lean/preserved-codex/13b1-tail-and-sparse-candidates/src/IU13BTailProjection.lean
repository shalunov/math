import IU13BTailCarrier
import IU13BTailDecide

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order o c)))
    (h : Generic (internalOrder (cut_order o c)) Z)
    (g : Generic (internalOrder o) G) (seg : Z = segment V G Q)
    {U₀ : (extension N h).obj} (w : Carrier (checkInclusion N h) P a Z U₀)

include pr i seg g c
theorem inside (x : V.obj) (m : x ∈ G) : Viable V P a Z x := by
  obtain ⟨q,k⟩ := prefix_exists V x a
  obtain ⟨u,r,_⟩ := pr.restrict _ i _ _ (g.valid _ m) k
  refine ⟨g.valid _ m,q,?_,k⟩
  rw [seg]
  exact ⟨g.weaker _ m _ ⟨g.valid _ m,u,r⟩,(c _).mpr ⟨u,prefix_early k⟩⟩

omit seg g
include h
theorem amalgamate (x : V.obj) (m : Viable V P a Z x) (q : V.obj) (k : q ∈ Z) :
    ∃ t, V.mem t P ∧ V.atPair L t x ∧ V.atPair L t q := by
  obtain ⟨x₀,b,hb,t⟩ := m
  obtain ⟨y,hy,s,r⟩ := h.directed _ hb _ k
  obtain ⟨y₀,y₁⟩ := (c _).mp (h.valid _ hy)
  obtain ⟨v,v₀,ex,ey⟩ := (pr.restrict _ i _ _ x₀ t).2.2.2 y y₀ y₁ s.2.2
  exact ⟨v,v₀,ex,o.transitive _ _ _ v₀ y₀ ((c _).mp (h.valid _ k)).1 ey r.2.2⟩

end IU13B1.Tail
