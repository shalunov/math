import IU13BSparseInverse
import IU13BSparseCommuting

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


variable {Y₀ ρ : (s₀.world g).obj}
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) Y₀)
  (B₀ : Presentation (tripleOrder A₀))

theorem one_step [Countable V.obj] (m : Mounted s₀ X Y U H) :
    let K := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let L₀ := Cross.graph (tail_order e (cut_order s₀.it.orderOn s₀.right) v₀)
    let i := end_mem V a
    ∃ ρ σ F J, Link s₀ g A₀ Y₀ ρ ∧ Represents B₀ Y₀ ρ F ∧ Represents L₀ B₀.carrier σ J ∧
      (∀ {Z}, Generic (tripleOrder A₀) Z → Pull K B₀.carrier σ (Pull K Y₀ ρ Z) = Z) ∧
      (∀ yes t R₀ f U₀ b x y,
        AtFull s₀ g s₀.right s₀.next i yes t R₀ f U₀ b x y ↔
          Can K yes B₀.carrier B₀.edges (translated B₀ F t) (translated B₀ F R₀)
            (translated B₀ F f) (translated B₀ F U₀) (translated B₀ F b) x y) ∧
      ∀ yes t R₀ f U₀ b x y,
        Can K yes B₀.carrier B₀.edges t R₀ f U₀ b x y ↔
          AtFull s₀ g s₀.right s₀.next i yes (translated L₀ J t) (translated L₀ J R₀)
            (translated L₀ J f) (translated L₀ J U₀) (translated L₀ J b) x y := by
  intro K e L₀ i
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨ρ,l⟩ := link_exists s₀ g A₀ v₀ B₀
  obtain ⟨σ,u⟩ := inverse_link s₀ g A₀ v₀ B₀ m l
  obtain ⟨F,h⟩ := represents B₀ Y₀ ρ
  obtain ⟨J,j⟩ := represents L₀ B₀.carrier σ
  obtain ⟨b,c⟩ := correspondence s₀ g A₀ v₀ B₀ m l
  refine ⟨ρ,σ,F,J,l,h,j,u,?_,?_⟩
  · intro yes t R₀ f U₀ p x y
    exact (at_full s₀ g s₀.right s₀.next i v₀ yes _ _ _ _ _ _ _).symm.trans
      (can_equiv L₀ B₀ h b (fun z => (c z).exists) _ _ _ _ _ _ _ _)
  intro yes t R₀ f U₀ p x y
  refine Iff.trans ?_ (at_full s₀ g s₀.right s₀.next i v₀ yes _ _ _ _ _ _ _)
  refine can_equiv B₀ L₀ j ?_ (fun z => ⟨_,b z,u z⟩) _ _ _ _ _ _ _ _
  intro G g'
  obtain ⟨Z,z,rfl⟩ := (c g').exists
  rw [u z]
  exact z

end IU13B1.Sparse
