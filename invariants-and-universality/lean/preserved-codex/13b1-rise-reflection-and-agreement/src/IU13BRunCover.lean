import IU13BRunRows

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


theorem cover (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (r : CutsAt V P R) (t : V.Product V.omega P Y)
    {Z U : (extension M g).obj} (m : (extension M g).Map Z (extension M g).omegaTwo U)
    (l : ListAt sys M g Y R Z) :
    let E := extension M g
    ∀ x, real E x → ∃ α, E.mem α E.omegaTwo ∧ Occurs E Z α x := by
  intro E x hx
  obtain ⟨R',d⟩ := E.relate E.omegaOne (C E) (E.env x) (fun w => w 1 = w 2) (by int16410)
  change E.Rel _ _ R' (fun _ y => y = x) at d
  obtain ⟨f,k,b⟩ := select d (fun _ _ => ⟨_,hx,rfl⟩)
  obtain ⟨a,Q,a₀,cf,c,h,j,q,_,_,_,y,u,eq⟩ :=
    bounded_stage sys hc M g k (whole V)
  let N := Cross.graph (cut_order sys.iter.orderOn c)
  let K := extension N h
  let e := checkInclusion M g
  have two := full_omega_two sys hc M g
  have v : E.mem (e.j a) E.omegaTwo := two ▸ (e.mem _ _).mpr a₀
  refine ⟨_,v,?_⟩
  apply (all_rows sys M g r t a₀ cf c N h j q m l two _).mpr
  have i := K.laws.omegaOne_spec.2.1
  refine ⟨_,(u.2 _ i).1,?_⟩
  rw [←app_image j u i,eq,j.natural]
  exact b _ E.laws.omegaOne_spec.2.1

end IU13B1.RealRun
