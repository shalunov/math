import IU13BSparseProjection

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


include g in
theorem rebase (m : Mounted s₀ X Y U H)
    {Z₀ : Set V.obj} (h : Generic (internalOrder (cut_order s₀.it.orderOn s₀.left)) Z₀)
    (eq : Z₀ = segment V G Q)
    {Y₀ ρ : (extension s₀.site h).obj}
    (A : Stock (extension s₀.site h))
    (v₀ : Carrier (checkInclusion s₀.site h) R a Z₀ Y₀)
    (l : ∀ p, (extension s₀.site h).mem ((checkInclusion s₀.site h).j p) Y₀ →
      ∀ c, Triple A c →
      ((extension s₀.site h).atPair ρ ((checkInclusion s₀.site h).j p) c ↔
        ∀ u, V.atPair p a u → Refines (tripleOrder A) c (h.name u))) :
    let K := extension s₀.site h
    let e := checkInclusion s₀.site h
    ∃ F, Generic (tripleOrder A) F ∧
      Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn s₀.right) v₀)) (Pull K Y₀ ρ F) ∧
      Pull K Y₀ ρ F = projected e (segment V G R) ∧
      ∀ p, p ∈ segment V G R → ∀ u, V.atPair p a u → h.name u ∈ F := by
  subst Z₀
  intro K e
  obtain ⟨_,_,_,tab,_,z,_⟩ := m.evaluated g A
  exact ⟨_,z,slot_generic s₀ g A z v₀ m l,slot_pull s₀ g A z v₀ m l,
    fun _ j _ e => s₀.active_name g A tab j e⟩

end IU13B1.Sparse
