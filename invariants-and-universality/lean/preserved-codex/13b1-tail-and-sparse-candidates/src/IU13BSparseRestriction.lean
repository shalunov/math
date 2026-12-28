import IU13BSparseExtract

namespace IU13B1.Sparse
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


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


open InternalTree.Reading

include g in
theorem restriction (m : Mounted s₀ X Y U H)
    (i : V.mem a d) (o : V.Ordinal d) (k : Cut V P d J)
    {Z₀ : Set V.obj} (h : Generic (internalOrder (cut_order s₀.it.orderOn s₀.left)) Z₀)
    (eq : Z₀ = segment V G Q)
    {S₀ T₀ B₀ t₀ F₀ w₀ c₀ ρ b₀ : (extension s₀.site h).obj}
    (l : Lookup (extension s₀.site h) S₀ ((checkInclusion s₀.site h).j R)
      ((checkInclusion s₀.site h).j a) (filterObj s₀.site h) ρ)
    (r : Roster (extension s₀.site h) T₀ B₀ S₀)
    (v : FirstMaster (extension s₀.site h) T₀ B₀ S₀ t₀ F₀ w₀ c₀)
    (j : p ∈ segment V G R) (slot : V.atPair p a u)
    (read : h.name u = (extension s₀.site h).ordered c₀ b₀) :
    let K := extension s₀.site h
    Pull K S₀ ρ (projected (checkInclusion s₀.site h) (segment V G J)) = SetOf K F₀ := by
  subst Z₀
  intro K
  obtain ⟨A⟩ := stock_exists K
  obtain ⟨_,_,_,tab,_,z,_⟩ := m.evaluated g A
  have a := s₀.active_name g A tab j slot
  change h.name u ∈ s₀.active g A at a
  rw [read] at a
  have pr := v.trace (factor_first z) (projects z a)
  rw [extract s₀ g A z tab i o k l (fun _ => r.ok)]
  ext c
  exact ⟨fun ⟨j,h⟩ => (pr c j).mp h,fun b =>
    ⟨v.filter.sub c b,(pr c (v.filter.sub c b)).mpr b⟩⟩

end IU13B1.Sparse
