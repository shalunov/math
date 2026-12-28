import IU13BSparseFirstLift
import IU13BSparseTwoWay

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
def Channel :=
    let K := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    ∃ B₀ : Presentation (tripleOrder A₀), ∃ Y₀, ∃ v : Carrier e R a (segment V G Q) Y₀,
    let L₀ := Cross.graph (tail_order e (cut_order s₀.it.orderOn s₀.right) v)
    let i := end_mem V a
    ∃ ρ σ F J f₁, Link s₀ g A₀ Y₀ ρ ∧ Represents B₀ Y₀ ρ F ∧ Represents L₀ B₀.carrier σ J ∧
      GraphName L₀ (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) f₁ ∧
      Pull K Y₀ ρ (s₀.active g A₀) = projected e (segment V G R) ∧
      (∀ {Z}, Generic (tripleOrder A₀) Z → Pull K B₀.carrier σ (Pull K Y₀ ρ Z) = Z) ∧
      (∀ yes t R₀ f U₀ b x y,
        Can K yes B₀.carrier B₀.edges t R₀ f U₀ b x y ↔
          AtFull s₀ g s₀.right s₀.next i yes (translated L₀ J t) (translated L₀ J R₀)
            (translated L₀ J f) (translated L₀ J U₀) (translated L₀ J b) x y) ∧
      ∀ yes θ w x y T₀ B C E r K₀ f U b t, Roster K T₀ B C → ByExtension K C E →
        Decoded K yes θ w x y T₀ C E r K₀ f U b t → Assignment K C f → real K x → real K y →
        ∃ η H p h, Lookup K C (e.j R) (e.j a) (filterObj s₀.site (s₀.before g)) η ∧
          Represents L₀ C η H ∧ K.mem p Y₀ ∧ Induced K T₀ C E (SetOf K h) ∧ K.mem t h ∧
          (∀ {Z}, ∀ u : Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn s₀.right) v)) Z,
            p ∈ Z → Pull K C η Z = SetOf K h ∧
              Ask L₀ u yes (translated L₀ H r) (translated L₀ H K₀) f₁
                (translated L₀ H U) (translated L₀ H b) x y) ∧
          Can K yes B₀.carrier B₀.edges (translated B₀ F (translated L₀ H r))
            (translated B₀ F (translated L₀ H K₀)) (translated B₀ F f₁)
            (translated B₀ F (translated L₀ H U)) (translated B₀ F (translated L₀ H b)) x y

include z₀ in
theorem channel [Countable V.obj] (m : Mounted s₀ X Y U H) : Channel s₀ g A₀ := by
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨B₀⟩ := triple_presentation A₀
  obtain ⟨Y₀,v⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ d => (s₀.before g).valid _ d)
  let L₀ := Cross.graph (tail_order e (cut_order s₀.it.orderOn s₀.right) v)
  obtain ⟨f₁,j⟩ := graph_name L₀ (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R)
  obtain ⟨ρ,σ,F,J,l,r,u,t,fr,bk⟩ := one_step s₀ g A₀ v B₀ m
  refine ⟨B₀,Y₀,v,ρ,σ,F,J,f₁,l,r,u,j,slot_pull s₀ g A₀ z₀ v m l,t,bk,?_⟩
  intro yes θ w x y T₀ B C E r K₀ f U b t roster ext decoded nm hx hy
  obtain ⟨η,h⟩ := lookup K C (e.j R) (e.j a) (filterObj s₀.site (s₀.before g))
  obtain ⟨H,i,p,a₀,a₁,a₂,a₃,a₄,a₅⟩ := first_lift s₀ g s₀.right s₀.next (end_mem V a)
    v m roster ext h decoded nm hx hy j
  exact ⟨η,H,p,i,h,a₀,a₁,a₂,a₃,a₄,(fr _ _ _ _ _ _ _ _).mp a₅⟩

end IU13B1.Sparse
