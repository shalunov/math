import IU13BRunResidual

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


/-- One stationary set of cuts works for every final Borel event,
after its real code appears. In particular it works after the first
coordinate has been fixed, with no coding hypothesis on the input set. -/
def Pulls (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (Z S : (extension M g).obj) :=
  let E := extension M g
  let v := checkInclusion M g
  ∀ β, E.mem β S → ∃ a, V.mem a V.omegaTwo ∧ V.Cofinality V.omegaOne a ∧ v.j a = β ∧
    ∃ Q, ∃ c : Cut V P a Q,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q),
        let N := Cross.graph (cut_order sys.iter.orderOn c)
        let K := extension N h
        ∃ j : Inclusion K E, (∀ z, j.j ((checkInclusion N h).j z) = v.j z) ∧
          CH K ∧ RowsAt j Z β

theorem pulls (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {Z U : (extension M g).obj} (r : CutsAt V P R) (t : V.Product V.omega P Y)
    (m : (extension M g).Map Z (extension M g).omegaTwo U) (l : ListAt sys M g Y R Z) :
    ∃ S, Stationary (extension M g) S ∧ Pulls sys M g Z S := by
  let v := checkInclusion M g
  have w := full_omega_two sys hc M g
  obtain ⟨S,s,f⟩ := Bank.stationary v (full_omega_one sys M g) w (whole V)
  refine ⟨_,s,?_⟩
  intro β i
  obtain ⟨a,u,cf,rfl⟩ := f _ i
  obtain ⟨Q,c⟩ := cut_exists V P a
  have h := segment_generic sys.iter u c g
  let N := Cross.graph (cut_order sys.iter.orderOn c)
  obtain ⟨j,k,_⟩ := segment_inclusion M g N h
  exact ⟨a,u,cf,rfl,Q,c,h,j,k,cut_CH sys hc u c N h,all_rows sys M g r t u cf c N h j k m l w⟩

end IU13B1.RealRun
