import IU13BRunCover
import RiseReflecting

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


theorem stage_list (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :
    let E := extension M g
    ∃ Y R, CutsAt V P R ∧ V.Product V.omega P Y ∧
      ∃ Z U, E.Map Z E.omegaTwo U ∧ ListAt sys M g Y R Z ∧
        output E E.omegaTwo E.omegaOne E.omega Z ∧
        (∀ x, real E x → ∃ α, E.mem α E.omegaTwo ∧ Occurs E Z α x) := by
  obtain ⟨R,r⟩ := cuts_at V P
  obtain ⟨Y,t⟩ := V.cartesian V.omega P
  obtain ⟨_,h⟩ := final_lists sys hc M g r t
  obtain ⟨Z,U,m,d⟩ := regular_list h
  exact ⟨Y,R,r,t,Z,U,m,d,entries m d,cover sys hc M g r t m d⟩

theorem columns (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A F : (extension M g).obj} (l : (extension M g).Map F (C (extension M g)) (C (extension M g))) :
    let E := extension M g
    let v := checkInclusion M g
    ∃ S, Stationary E S ∧ ∀ β, E.mem β S →
      ∃ a, V.mem a V.omegaTwo ∧ V.Cofinality V.omegaOne a ∧ v.j a = β ∧ ReflectsAt sys M g A F a := by
  obtain ⟨B,b,_,z⟩ := reflect_club sys hc M g A F l (whole V)
  obtain ⟨S,s,d⟩ := Bank.stationary (checkInclusion M g) (full_omega_one sys M g)
    (full_omega_two sys hc M g) b
  refine ⟨_,s,?_⟩
  intro β h
  obtain ⟨a,i,c,k⟩ := d β h
  exact ⟨a,b.sub _ i,c,k,z _ i c⟩

end IU13B1.RealRun
